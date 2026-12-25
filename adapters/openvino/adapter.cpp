// OpenVINO adapter: <exe> <operation> --seed S --count N --max-size M <input-file> <output-file>
//
// convert: each input line holds the name of a conversion case and one tensor; each output line
// holds the converted tensor.
//
// Each case is a model of one Convert or ConvertLike node compiled for the GPU device of OpenVINO,
// without any property. A model that would execute anywhere else fails the run, and so does one
// whose runtime graph takes the data or gives a result in an element type other than that of the
// case. The adapter itself computes no output element.
//
// The full name of the GPU device goes to standard error, and so do, for every input line, the
// execution devices of its model and the element types at the boundary of the runtime graph. A
// successful run also writes <output-file>.run.json. A failed run whose arguments have the expected
// shape leaves neither file.

#define CL_TARGET_OPENCL_VERSION 300
#include <CL/cl.h>

#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#include <psapi.h>

#include <openvino/core/model.hpp>
#include <openvino/core/version.hpp>
#include <openvino/op/convert.hpp>
#include <openvino/op/convert_like.hpp>
#include <openvino/op/parameter.hpp>
#include <openvino/runtime/core.hpp>
#include <openvino/runtime/properties.hpp>

#include <algorithm>
#include <array>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <exception>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <variant>
#include <vector>

namespace {

namespace fs = std::filesystem;

struct Failure {
    std::string reason;
};

template <class Value>
using Result = std::variant<Value, Failure>;

// ---- Arguments ------------------------------------------------------------------------------

struct Invocation {
    std::wstring_view operation;
    std::wstring_view seed;
    std::wstring_view count;
    std::wstring_view maxSize;
    fs::path input;
    fs::path output;

    fs::path record() const { return fs::path(output).concat(L".run.json"); }
};

// Without this shape there is no telling which argument is the output file.
std::optional<Invocation> matchInvocation(int argc, const wchar_t* const* argv) {
    if (argc != 10 || std::wstring_view(argv[2]) != L"--seed" ||
        std::wstring_view(argv[4]) != L"--count" || std::wstring_view(argv[6]) != L"--max-size") {
        return std::nullopt;
    }
    return Invocation{argv[1], argv[3], argv[5], argv[7], argv[8], argv[9]};
}

// A non-negative decimal number of any length, without leading zeros.
std::optional<std::string> canonicalDecimal(std::wstring_view text) {
    if (text.empty() || text.find_first_not_of(L"0123456789") != std::wstring_view::npos) {
        return std::nullopt;
    }
    const std::size_t first = text.find_first_not_of(L'0');
    if (first == std::wstring_view::npos) {
        return std::string("0");
    }
    std::string digits;
    for (const wchar_t digit : text.substr(first)) {
        digits.push_back(static_cast<char>(digit));
    }
    return digits;
}

// ---- Tensors --------------------------------------------------------------------------------

// Every element takes `elementBytes` bytes of `bytes`, lowest byte first.
struct Tensor {
    std::vector<std::string> shape;
    std::size_t elementBytes;
    std::vector<std::byte> bytes;

    std::size_t count() const { return bytes.size() / elementBytes; }
};

// "[]" or "[d1,d2,...]", each size a decimal number.
std::optional<std::vector<std::string>> parseShape(std::string_view text) {
    if (text.size() < 2 || text.front() != '[' || text.back() != ']') {
        return std::nullopt;
    }
    std::string_view rest = text.substr(1, text.size() - 2);
    std::vector<std::string> shape;
    if (rest.empty()) {
        return shape;
    }
    while (true) {
        const std::size_t comma = rest.find(',');
        const std::string_view size = rest.substr(0, comma);
        if (size.empty() || size.find_first_not_of("0123456789") != std::string_view::npos) {
            return std::nullopt;
        }
        const std::size_t first = size.find_first_not_of('0');
        shape.emplace_back(first == std::string_view::npos ? "0" : size.substr(first));
        if (comma == std::string_view::npos) {
            return shape;
        }
        rest.remove_prefix(comma + 1);
    }
}

// The number of elements of `shape`, or nothing when it exceeds `limit`.
std::optional<std::size_t> elementCount(const std::vector<std::string>& shape, std::size_t limit) {
    for (const std::string& size : shape) {
        if (size == "0") {
            return std::size_t{0};
        }
    }
    std::size_t count = 1;
    for (const std::string& size : shape) {
        std::size_t value = 0;
        const auto parsed = std::from_chars(size.data(), size.data() + size.size(), value);
        if (parsed.ec != std::errc{} || value > limit / count) {
            return std::nullopt;
        }
        count *= value;
    }
    return count <= limit ? std::optional(count) : std::nullopt;
}

std::optional<unsigned> hexDigit(char digit) {
    if (digit >= '0' && digit <= '9') {
        return static_cast<unsigned>(digit - '0');
    }
    if (digit >= 'a' && digit <= 'f') {
        return static_cast<unsigned>(digit - 'a' + 10);
    }
    return std::nullopt;
}

// `<width><shape>:<digits>`, where every element has the lower-case hexadecimal digits of its
// width, highest first.
std::optional<Tensor> parseTensor(std::string_view text, std::size_t elementBytes) {
    const std::string width = std::to_string(elementBytes * 8);
    const std::size_t colon = text.find(':');
    if (colon == std::string_view::npos || colon < width.size() || !text.starts_with(width)) {
        return std::nullopt;
    }
    auto shape = parseShape(text.substr(width.size(), colon - width.size()));
    if (!shape) {
        return std::nullopt;
    }
    const std::string_view body = text.substr(colon + 1);
    const std::size_t digits = 2 * elementBytes;
    const auto count = elementCount(*shape, body.size() / digits);
    if (!count || body.size() != *count * digits) {
        return std::nullopt;
    }
    std::vector<std::byte> bytes(*count * elementBytes);
    for (std::size_t element = 0; element < *count; ++element) {
        for (std::size_t i = 0; i < elementBytes; ++i) {
            const auto high = hexDigit(body[element * digits + 2 * i]);
            const auto low = hexDigit(body[element * digits + 2 * i + 1]);
            if (!high || !low) {
                return std::nullopt;
            }
            bytes[element * elementBytes + elementBytes - 1 - i] =
                static_cast<std::byte>((*high << 4) | *low);
        }
    }
    return Tensor{std::move(*shape), elementBytes, std::move(bytes)};
}

void appendTensor(std::string& text, const Tensor& tensor) {
    constexpr std::string_view hex = "0123456789abcdef";
    text += std::to_string(tensor.elementBytes * 8);
    text += '[';
    for (std::size_t i = 0; i < tensor.shape.size(); ++i) {
        if (i != 0) {
            text += ',';
        }
        text += tensor.shape[i];
    }
    text += "]:";
    for (std::size_t element = 0; element < tensor.count(); ++element) {
        for (std::size_t i = tensor.elementBytes; i > 0; --i) {
            const auto byte =
                std::to_integer<unsigned>(tensor.bytes[element * tensor.elementBytes + i - 1]);
            text += hex[byte >> 4];
            text += hex[byte & 15];
        }
    }
    text += '\n';
}

// ---- Cases ----------------------------------------------------------------------------------

struct ElementType {
    std::string_view caseName;
    ov::element::Type_t type;
    std::size_t bytes;
};

constexpr std::array<ElementType, 9> ElementTypes{{{"f32", ov::element::Type_t::f32, 4},
                                                    {"f16", ov::element::Type_t::f16, 2},
                                                    {"s8", ov::element::Type_t::i8, 1},
                                                    {"u8", ov::element::Type_t::u8, 1},
                                                    {"s16", ov::element::Type_t::i16, 2},
                                                    {"u16", ov::element::Type_t::u16, 2},
                                                    {"s32", ov::element::Type_t::i32, 4},
                                                    {"u32", ov::element::Type_t::u32, 4},
                                                    {"s64", ov::element::Type_t::i64, 8}}};

// The node of a model that converts. ConvertLike takes the target type from a second input, Convert
// from its attribute.
struct NodeKind {
    std::string_view caseSuffix;
    bool takesLikeInput;
};

constexpr std::array<NodeKind, 2> NodeKinds{{{"", false}, {"-like", true}}};

struct Conversion {
    std::string name;
    ElementType source;
    ElementType target;
    NodeKind node;
};

// Every conversion case that this adapter runs: each ordered pair of different element types, by
// each node kind.
std::vector<Conversion> conversionTable() {
    std::vector<Conversion> table;
    for (const NodeKind& node : NodeKinds) {
        for (const ElementType& source : ElementTypes) {
            for (const ElementType& target : ElementTypes) {
                if (source.type != target.type) {
                    table.push_back({std::string(source.caseName) + "-" +
                                         std::string(target.caseName) +
                                         std::string(node.caseSuffix),
                                     source, target, node});
                }
            }
        }
    }
    return table;
}

// What one input line asks of the device. `conversion` is an index into the table of the plan.
struct Step {
    std::size_t conversion;
    Tensor input;
};

// The work of one run, and what its record says about the settings of the arithmetic.
struct Plan {
    std::vector<Conversion> table;
    std::vector<Step> steps;
    std::string_view roundingMode;
    std::string_view subnormalMode;
};

// Lines end with LF or CRLF; the last one may have no line end.
template <class ParseLine>
Result<std::vector<Step>> parseSteps(std::string_view text, ParseLine parseLine) {
    std::vector<Step> steps;
    while (!text.empty()) {
        const std::size_t end = text.find('\n');
        std::string_view line = text.substr(0, end);
        if (end == std::string_view::npos) {
            text = {};
        } else {
            text.remove_prefix(end + 1);
            if (line.ends_with('\r')) {
                line.remove_suffix(1);
            }
        }
        Result<Step> step = parseLine(line);
        if (const Failure* failure = std::get_if<Failure>(&step)) {
            return Failure{"input line " + std::to_string(steps.size() + 1) + " " +
                           failure->reason};
        }
        steps.push_back(std::move(std::get<Step>(step)));
    }
    return steps;
}

// A case name and one tensor of the case's source width, separated by one space.
Result<Step> parseConversion(const std::vector<Conversion>& table, std::string_view line) {
    const std::size_t space = line.find(' ');
    if (space == std::string_view::npos) {
        return Failure{"cannot be read"};
    }
    const std::string_view name = line.substr(0, space);
    const auto found = std::find_if(table.begin(), table.end(), [name](const Conversion& entry) {
        return entry.name == name;
    });
    if (found == table.end()) {
        return Failure{"names no conversion case of this adapter"};
    }
    auto elements = parseTensor(line.substr(space + 1), found->source.bytes);
    if (!elements) {
        return Failure{"cannot be read"};
    }
    return Step{static_cast<std::size_t>(found - table.begin()), std::move(*elements)};
}

Result<Plan> planConversion(std::string_view text) {
    std::vector<Conversion> table = conversionTable();
    auto steps = parseSteps(
        text, [&table](std::string_view line) { return parseConversion(table, line); });
    if (const Failure* failure = std::get_if<Failure>(&steps)) {
        return *failure;
    }
    // OpenVINO states no rounding direction or subnormal behaviour for Convert and ConvertLike.
    return Plan{std::move(table), std::move(std::get<std::vector<Step>>(steps)), "unspecified",
                "unspecified"};
}

// ---- Device ---------------------------------------------------------------------------------

constexpr std::string_view DeviceNamePart = "A770";
constexpr const char* GpuDevice = "GPU";

Failure openClFailure(std::string_view call, cl_int code) {
    return Failure{std::string(call) + " failed with OpenCL error " + std::to_string(code)};
}

Result<std::string> deviceString(cl_device_id device, cl_device_info info) {
    std::size_t size = 0;
    cl_int code = clGetDeviceInfo(device, info, 0, nullptr, &size);
    if (code != CL_SUCCESS) {
        return openClFailure("clGetDeviceInfo", code);
    }
    std::string value(size, '\0');
    code = clGetDeviceInfo(device, info, size, value.data(), nullptr);
    if (code != CL_SUCCESS) {
        return openClFailure("clGetDeviceInfo", code);
    }
    while (!value.empty() && value.back() == '\0') {
        value.pop_back();
    }
    return value;
}

// The A770 as OpenCL names it. OpenVINO has no property for the driver version.
struct Gpu {
    std::string name;
    std::string driver;

    // The FULL_DEVICE_NAME that the GPU plugin of OpenVINO gives this discrete device.
    std::string openVinoName() const { return name + " (dGPU)"; }
};

Result<Gpu> findGpu() {
    cl_uint platformCount = 0;
    cl_int code = clGetPlatformIDs(0, nullptr, &platformCount);
    if (code != CL_SUCCESS) {
        return openClFailure("clGetPlatformIDs", code);
    }
    std::vector<cl_platform_id> platforms(platformCount);
    code = clGetPlatformIDs(platformCount, platforms.data(), nullptr);
    if (code != CL_SUCCESS) {
        return openClFailure("clGetPlatformIDs", code);
    }
    for (const cl_platform_id platform : platforms) {
        cl_uint deviceCount = 0;
        code = clGetDeviceIDs(platform, CL_DEVICE_TYPE_GPU, 0, nullptr, &deviceCount);
        if (code == CL_DEVICE_NOT_FOUND) {
            continue;
        }
        if (code != CL_SUCCESS) {
            return openClFailure("clGetDeviceIDs", code);
        }
        std::vector<cl_device_id> devices(deviceCount);
        code = clGetDeviceIDs(platform, CL_DEVICE_TYPE_GPU, deviceCount, devices.data(), nullptr);
        if (code != CL_SUCCESS) {
            return openClFailure("clGetDeviceIDs", code);
        }
        for (const cl_device_id device : devices) {
            auto name = deviceString(device, CL_DEVICE_NAME);
            if (const Failure* failure = std::get_if<Failure>(&name)) {
                return *failure;
            }
            if (std::get<std::string>(name).find(DeviceNamePart) == std::string::npos) {
                continue;
            }
            auto driver = deviceString(device, CL_DRIVER_VERSION);
            if (const Failure* failure = std::get_if<Failure>(&driver)) {
                return *failure;
            }
            return Gpu{std::move(std::get<std::string>(name)),
                       std::move(std::get<std::string>(driver))};
        }
    }
    return Failure{"no GPU device whose name contains " + std::string(DeviceNamePart)};
}

// Fails unless the GPU device of OpenVINO is `gpu`.
std::optional<Failure> checkOpenVinoGpu(const ov::Core& core, const Gpu& gpu) {
    const std::string fullName = core.get_property(GpuDevice, ov::device::full_name);
    std::cerr << "FULL_DEVICE_NAME " << fullName << '\n';
    if (fullName != gpu.openVinoName()) {
        return Failure{"the GPU device of OpenVINO is not " + gpu.openVinoName()};
    }
    return std::nullopt;
}

// ---- Conversion -----------------------------------------------------------------------------

std::optional<ov::Shape> dimensionsOf(const std::vector<std::string>& shape) {
    ov::Shape dimensions;
    dimensions.reserve(shape.size());
    for (const std::string& size : shape) {
        std::size_t value = 0;
        const auto parsed = std::from_chars(size.data(), size.data() + size.size(), value);
        if (parsed.ec != std::errc{}) {
            return std::nullopt;
        }
        dimensions.push_back(value);
    }
    return dimensions;
}

// A model whose graph is the one node of the conversion.
std::shared_ptr<ov::Model> conversionModel(const Conversion& conversion, const ov::Shape& shape) {
    const auto source = std::make_shared<ov::op::v0::Parameter>(conversion.source.type, shape);
    ov::ParameterVector parameters{source};
    std::shared_ptr<ov::Node> node;
    if (conversion.node.takesLikeInput) {
        const auto like =
            std::make_shared<ov::op::v0::Parameter>(conversion.target.type, ov::Shape{1});
        parameters.push_back(like);
        node = std::make_shared<ov::op::v1::ConvertLike>(source, like);
    } else {
        node = std::make_shared<ov::op::v0::Convert>(source, conversion.target.type);
    }
    return std::make_shared<ov::Model>(ov::OutputVector{node}, parameters);
}

// The execution devices of `compiled`, which have to be the GPU `gpu` alone.
Result<std::string> executionDevice(const ov::Core& core, const ov::CompiledModel& compiled,
                                    const Gpu& gpu) {
    const std::vector<std::string> devices = compiled.get_property(ov::execution_devices);
    std::string joined;
    for (const std::string& device : devices) {
        joined += joined.empty() ? device : "," + device;
    }
    if (devices.size() != 1 || !devices.front().starts_with(GpuDevice) ||
        core.get_property(devices.front(), ov::device::full_name) != gpu.openVinoName()) {
        return Failure{"the model would execute on [" + joined + "], not on the A770 alone"};
    }
    return joined;
}

// The boundary of the runtime graph of `compiled` as " Input:<type>" and one " Result:<type>" for
// each result, which have to be the source and target types of `conversion`. Only the input of the
// data counts, the first parameter of `model`: ConvertLike takes nothing but a type from its second.
Result<std::string> boundaryTypes(const ov::Model& model, const ov::CompiledModel& compiled,
                                  const Conversion& conversion) {
    const std::string dataInput = model.get_parameters().front()->get_friendly_name();
    const std::string sourceType = ov::element::Type(conversion.source.type).get_type_name();
    const std::string targetType = ov::element::Type(conversion.target.type).get_type_name();
    std::string inputs;
    std::string results;
    bool sameTypes = true;
    for (const auto& node : compiled.get_runtime_model()->get_ordered_ops()) {
        const auto& info = node->get_rt_info();
        const auto layer = info.find("layerType");
        const auto precision = info.find("outputPrecisions");
        if (layer == info.end() || precision == info.end()) {
            continue;
        }
        const std::string kind = layer->second.as<std::string>();
        const std::string type = precision->second.as<std::string>();
        if (kind == "Input" && node->get_friendly_name() == dataInput) {
            inputs += " Input:" + type;
            sameTypes = sameTypes && type == sourceType;
        } else if (kind == "Result") {
            results += " Result:" + type;
            sameTypes = sameTypes && type == targetType;
        }
    }
    if (inputs.empty() || results.empty() || !sameTypes) {
        return Failure{"the runtime graph does not have the element types of the case at its "
                       "boundary:" +
                       inputs + results};
    }
    return inputs + results;
}

// Compiles a model of the one node for the GPU and runs it on `input`. `label` begins the line of
// standard error that names the execution device and the boundary of the runtime graph.
Result<Tensor> runConversion(ov::Core& core, const Gpu& gpu, const Conversion& conversion,
                             Tensor input, std::string_view label) {
    const auto dimensions = dimensionsOf(input.shape);
    if (!dimensions) {
        return Failure{"a size of the tensor does not fit a model dimension"};
    }
    const auto model = conversionModel(conversion, *dimensions);
    ov::CompiledModel compiled = core.compile_model(model, GpuDevice);
    const auto device = executionDevice(core, compiled, gpu);
    if (const Failure* failure = std::get_if<Failure>(&device)) {
        return *failure;
    }
    const auto boundary = boundaryTypes(*model, compiled, conversion);
    if (const Failure* failure = std::get_if<Failure>(&boundary)) {
        return *failure;
    }
    std::cerr << label << ": EXECUTION_DEVICES " << std::get<std::string>(device)
              << std::get<std::string>(boundary) << '\n';

    ov::InferRequest request = compiled.create_infer_request();
    // OpenVINO refuses a tensor without a data pointer, also when it has no element.
    std::byte noElement{};
    void* data = input.bytes.empty() ? &noElement : input.bytes.data();
    request.set_input_tensor(0, ov::Tensor(conversion.source.type, *dimensions, data));
    // ConvertLike reads only the element type of its second input.
    std::array<std::byte, 8> likeElement{};
    if (conversion.node.takesLikeInput) {
        request.set_input_tensor(
            1, ov::Tensor(conversion.target.type, ov::Shape{1}, likeElement.data()));
    }
    request.infer();

    const ov::Tensor output = request.get_output_tensor(0);
    const std::size_t size = input.count() * conversion.target.bytes;
    if (output.get_element_type() != conversion.target.type || output.get_shape() != *dimensions ||
        output.get_byte_size() != size) {
        return Failure{"the output does not have the element type and shape of the case"};
    }
    std::vector<std::byte> elements(size);
    if (size != 0) {
        std::memcpy(elements.data(), output.data(), size);
    }
    return Tensor{std::move(input.shape), conversion.target.bytes, std::move(elements)};
}

// ---- Run record -----------------------------------------------------------------------------

std::optional<std::string> fileVersion(const wchar_t* path) {
    DWORD ignored = 0;
    const DWORD size = GetFileVersionInfoSizeW(path, &ignored);
    if (size == 0) {
        return std::nullopt;
    }
    std::vector<std::byte> data(size);
    if (!GetFileVersionInfoW(path, 0, size, data.data())) {
        return std::nullopt;
    }
    void* block = nullptr;
    UINT length = 0;
    if (!VerQueryValueW(data.data(), L"\\", &block, &length) || length < sizeof(VS_FIXEDFILEINFO)) {
        return std::nullopt;
    }
    const auto& info = *static_cast<const VS_FIXEDFILEINFO*>(block);
    return std::to_string(HIWORD(info.dwFileVersionMS)) + "." +
           std::to_string(LOWORD(info.dwFileVersionMS)) + "." +
           std::to_string(HIWORD(info.dwFileVersionLS)) + "." +
           std::to_string(LOWORD(info.dwFileVersionLS));
}

// File version of the graphics compiler that the driver has loaded into this process.
Result<std::string> loadedKernelCompilerVersion() {
    const Failure unreadable{"cannot read the version of the loaded kernel compiler"};
    const HANDLE process = GetCurrentProcess();
    DWORD needed = 0;
    if (!EnumProcessModules(process, nullptr, 0, &needed)) {
        return unreadable;
    }
    std::vector<HMODULE> modules(needed / sizeof(HMODULE));
    if (!EnumProcessModules(process, modules.data(),
                            static_cast<DWORD>(modules.size() * sizeof(HMODULE)), &needed)) {
        return unreadable;
    }
    std::wstring path(32768, L'\0');
    for (const HMODULE module : modules) {
        const DWORD length =
            GetModuleFileNameW(module, path.data(), static_cast<DWORD>(path.size()));
        if (length == 0 || length >= path.size()) {
            continue;
        }
        const std::wstring_view full(path.data(), length);
        const std::wstring_view name = full.substr(full.find_last_of(L'\\') + 1);
        if (name.size() < 3 || _wcsnicmp(name.data(), L"igc", 3) != 0) {
            continue;
        }
        if (auto version = fileVersion(path.c_str())) {
            return std::move(*version);
        }
        return unreadable;
    }
    return unreadable;
}

std::string hostCompilerVersion() {
    // _MSC_FULL_VER packs major, minor and a five-digit build into one number.
    const std::string digits = std::to_string(_MSC_FULL_VER);
    return digits.substr(0, 2) + "." + digits.substr(2, 2) + "." + digits.substr(4);
}

std::string jsonString(std::string_view text) {
    constexpr std::string_view hex = "0123456789abcdef";
    std::string quoted = "\"";
    for (const char character : text) {
        const auto byte = static_cast<unsigned char>(character);
        if (character == '"' || character == '\\') {
            quoted += '\\';
            quoted += character;
        } else if (byte < 0x20) {
            quoted += "\\u00";
            quoted += hex[byte >> 4];
            quoted += hex[byte & 15];
        } else {
            quoted += character;
        }
    }
    quoted += '"';
    return quoted;
}

std::string libraryJson(std::string_view name, std::string_view version) {
    return "{\"name\": " + jsonString(name) + ", \"version\": " + jsonString(version) + "}";
}

// The OpenVINO runtime and the GPU plugin, with the versions that they report.
std::string librariesJson(const ov::Core& core) {
    std::string libraries = libraryJson("OpenVINO", ov::get_openvino_version().buildNumber);
    for (const auto& [device, version] : core.get_versions(GpuDevice)) {
        libraries += ",\n    " + libraryJson(version.description, version.buildNumber);
    }
    return libraries;
}

struct Settings {
    std::string seed;
    std::string count;
    std::string maxSize;
};

std::string recordJson(const Gpu& gpu, std::string_view kernelCompiler, std::string_view libraries,
                       const Settings& settings, std::string_view roundingMode,
                       std::string_view subnormalMode) {
    // The adapter hands no options to the kernel compiler.
    return "{\n  \"device\": " + jsonString(gpu.name) + ",\n  \"driver\": " +
           jsonString(gpu.driver) +
           ",\n  \"compilers\": [\n    {\"role\": \"host\", \"name\": \"MSVC\", \"version\": " +
           jsonString(hostCompilerVersion()) +
           "},\n    {\"role\": \"kernel\", \"name\": \"IGC\", \"version\": " +
           jsonString(kernelCompiler) + "}\n  ],\n  \"libraries\": [\n    " +
           std::string(libraries) + "\n  ],\n  \"buildOptions\": \"\"" +
           ",\n  \"roundingMode\": " + jsonString(roundingMode) +
           ",\n  \"subnormalMode\": " + jsonString(subnormalMode) + ",\n  \"seed\": " +
           settings.seed + ",\n  \"count\": " + settings.count +
           ",\n  \"maxSize\": " + settings.maxSize + "\n}\n";
}

// ---- Files ----------------------------------------------------------------------------------

Result<std::string> readFile(const fs::path& path) {
    std::ifstream stream(path, std::ios::binary);
    if (!stream) {
        return Failure{"cannot open the input file"};
    }
    std::string text;
    std::vector<char> block(std::size_t{1} << 20);
    while (stream.read(block.data(), static_cast<std::streamsize>(block.size())) ||
           stream.gcount() > 0) {
        text.append(block.data(), static_cast<std::size_t>(stream.gcount()));
    }
    if (!stream.eof() || stream.bad()) {
        return Failure{"cannot read the input file"};
    }
    return text;
}

// Removes a file left at `path`. A folder there is kept and reported.
std::optional<Failure> removeFile(const fs::path& path) {
    std::error_code error;
    if (fs::is_directory(path, error)) {
        return Failure{"the output file or run record path is a folder"};
    }
    fs::remove(path, error);
    if (error) {
        return Failure{"cannot remove the output file or run record, error " +
                       std::to_string(error.value())};
    }
    return std::nullopt;
}

Failure unwritable() { return Failure{"cannot write the output file or run record"}; }

std::optional<Failure> writeFile(const fs::path& path, std::string_view text) {
    std::ofstream stream(path, std::ios::binary | std::ios::trunc);
    stream.write(text.data(), static_cast<std::streamsize>(text.size()));
    stream.close();
    if (!stream) {
        return unwritable();
    }
    return std::nullopt;
}

std::optional<Failure> renameFile(const fs::path& from, const fs::path& to) {
    std::error_code error;
    fs::rename(from, to, error);
    if (error) {
        return Failure{"cannot put the output file or run record in place, error " +
                       std::to_string(error.value())};
    }
    return std::nullopt;
}

fs::path temporaryFor(const fs::path& path) {
    return fs::path(path).concat(L"." + std::to_wstring(GetCurrentProcessId()) + L".tmp");
}

// Runs every step and writes its result as one line, one line at a time: the whole output of a
// large run does not fit comfortably in memory. Each input is given up once its step has run.
std::optional<Failure> writeResults(const fs::path& path, ov::Core& core, const Gpu& gpu,
                                    const std::vector<Conversion>& table,
                                    std::vector<Step> steps) {
    std::ofstream stream(path, std::ios::binary | std::ios::trunc);
    std::string line;
    for (std::size_t i = 0; i < steps.size(); ++i) {
        const Conversion& conversion = table[steps[i].conversion];
        const std::string label =
            "input line " + std::to_string(i + 1) + " (" + conversion.name + ")";
        Result<Tensor> result = Failure{};
        try {
            result = runConversion(core, gpu, conversion, std::move(steps[i].input), label);
        } catch (const std::exception& error) {
            result = Failure{error.what()};
        }
        if (const Failure* failure = std::get_if<Failure>(&result)) {
            return Failure{label + " failed: " + failure->reason};
        }
        line.clear();
        appendTensor(line, std::get<Tensor>(result));
        stream.write(line.data(), static_cast<std::streamsize>(line.size()));
    }
    stream.close();
    if (!stream) {
        return unwritable();
    }
    return std::nullopt;
}

// ---- Run ------------------------------------------------------------------------------------

using Planner = Result<Plan> (*)(std::string_view text);

struct Operation {
    std::wstring_view name;
    Planner plan;
};

constexpr std::array<Operation, 1> Operations{{{L"convert", planConversion}}};

Result<Plan> readPlan(const fs::path& path, Planner plan) {
    const auto text = readFile(path);
    if (const Failure* failure = std::get_if<Failure>(&text)) {
        return *failure;
    }
    return plan(std::get<std::string>(text));
}

std::optional<Failure> run(const Invocation& call) {
    const auto operation =
        std::find_if(Operations.begin(), Operations.end(), [&call](const Operation& entry) {
            return entry.name == call.operation;
        });
    if (operation == Operations.end()) {
        return Failure{"unknown operation; only convert is supported"};
    }
    const auto seed = canonicalDecimal(call.seed);
    const auto count = canonicalDecimal(call.count);
    const auto maxSize = canonicalDecimal(call.maxSize);
    if (!seed || !count || !maxSize) {
        return Failure{"--seed, --count and --max-size take non-negative decimal numbers"};
    }

    auto read = readPlan(call.input, operation->plan);
    if (const Failure* failure = std::get_if<Failure>(&read)) {
        return *failure;
    }
    auto& plan = std::get<Plan>(read);
    if (std::to_string(plan.steps.size()) != *count) {
        return Failure{"the input has " + std::to_string(plan.steps.size()) +
                       " lines, --count is " + *count};
    }

    // Removed before the device is used, so that a crash leaves no result of an earlier run.
    if (auto failure = removeFile(call.output)) {
        return failure;
    }
    if (auto failure = removeFile(call.record())) {
        return failure;
    }

    const auto found = findGpu();
    if (const Failure* failure = std::get_if<Failure>(&found)) {
        return *failure;
    }
    const Gpu& gpu = std::get<Gpu>(found);
    ov::Core core;
    if (auto failure = checkOpenVinoGpu(core, gpu)) {
        return failure;
    }

    const fs::path newOutput = temporaryFor(call.output);
    const fs::path newRecord = temporaryFor(call.record());
    if (auto failure = writeResults(newOutput, core, gpu, plan.table, std::move(plan.steps))) {
        return failure;
    }
    // Read after the kernels are built, when the compiler is loaded.
    const auto compiler = loadedKernelCompilerVersion();
    if (const Failure* failure = std::get_if<Failure>(&compiler)) {
        return *failure;
    }
    const std::string record =
        recordJson(gpu, std::get<std::string>(compiler), librariesJson(core),
                   Settings{*seed, *count, *maxSize}, plan.roundingMode, plan.subnormalMode);
    if (auto failure = writeFile(newRecord, record)) {
        return failure;
    }
    // The output goes last: an output file in place always has its record.
    if (auto failure = renameFile(newRecord, call.record())) {
        return failure;
    }
    return renameFile(newOutput, call.output);
}

void discardResults(const Invocation& call) {
    for (const fs::path& path : {call.output, call.record(), temporaryFor(call.output),
                                 temporaryFor(call.record())}) {
        // A folder is not a result file.
        std::error_code ignored;
        if (fs::is_directory(path, ignored)) {
            continue;
        }
        if (const auto failure = removeFile(path)) {
            std::cerr << failure->reason << '\n';
        }
    }
}

}  // namespace

int wmain(int argc, wchar_t** argv) {
    const auto call = matchInvocation(argc, argv);
    if (!call) {
        std::cerr << "usage: openvino-adapter <operation> --seed <seed> --count <count> "
                     "--max-size <max-size> <input-file> <output-file>\n";
        return 2;
    }
    std::optional<Failure> failure;
    try {
        failure = run(*call);
    } catch (const std::exception& error) {
        failure = Failure{error.what()};
    } catch (...) {
        failure = Failure{"unexpected error"};
    }
    if (!failure) {
        return 0;
    }
    std::cerr << failure->reason << '\n';
    discardResults(*call);
    return 1;
}
