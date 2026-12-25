// ONNX Runtime adapter: <exe> <operation> --seed S --count N --max-size M <input-file> <output-file>
//
// convert: each input line holds the name of a conversion case and one tensor; each output line
// holds the converted tensor.
//
// Every output element is computed by the A770: the onnxruntime.dll of Windows runs a model of one
// Cast or CastLike node on its DirectML execution provider, and the session fails rather than give a
// node to the CPU provider. The lines of the session log that say where the nodes were placed go to
// standard error. A successful run also writes <output-file>.run.json. A failed run whose arguments
// have the expected shape leaves neither file.

#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#include <psapi.h>

#include <d3d12.h>
#include <dxgi1_6.h>
#include <wrl/client.h>

#include <DirectML.h>

#include <dml_provider_factory.h>
#include <onnxruntime_c_api.h>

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
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <system_error>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace {

namespace fs = std::filesystem;
using Microsoft::WRL::ComPtr;

struct Failure {
    std::string reason;
};

template <class Value>
using Result = std::variant<Value, Failure>;

Failure callFailure(std::string_view call, HRESULT code) {
    constexpr std::string_view hex = "0123456789abcdef";
    const auto bits = static_cast<std::uint32_t>(code);
    std::string text = std::string(call) + " failed with HRESULT 0x";
    for (int shift = 28; shift >= 0; shift -= 4) {
        text += hex[(bits >> shift) & 15];
    }
    return Failure{std::move(text)};
}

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
    ONNXTensorElementDataType dataType;
    std::size_t bytes;
};

constexpr std::array<ElementType, 11> ElementTypes{
    {{"f32", ONNX_TENSOR_ELEMENT_DATA_TYPE_FLOAT, 4},
     {"f16", ONNX_TENSOR_ELEMENT_DATA_TYPE_FLOAT16, 2},
     {"s8", ONNX_TENSOR_ELEMENT_DATA_TYPE_INT8, 1},
     {"u8", ONNX_TENSOR_ELEMENT_DATA_TYPE_UINT8, 1},
     {"s16", ONNX_TENSOR_ELEMENT_DATA_TYPE_INT16, 2},
     {"u16", ONNX_TENSOR_ELEMENT_DATA_TYPE_UINT16, 2},
     {"s32", ONNX_TENSOR_ELEMENT_DATA_TYPE_INT32, 4},
     {"u32", ONNX_TENSOR_ELEMENT_DATA_TYPE_UINT32, 4},
     {"s64", ONNX_TENSOR_ELEMENT_DATA_TYPE_INT64, 8},
     {"u64", ONNX_TENSOR_ELEMENT_DATA_TYPE_UINT64, 8},
     {"bool", ONNX_TENSOR_ELEMENT_DATA_TYPE_BOOL, 1}}};

// The node of a model that converts. CastLike takes the target type from a second input, Cast from
// its attribute `to`.
struct NodeKind {
    std::string_view caseSuffix;
    std::string_view operatorType;
    std::uint64_t opset;
    bool takesLikeInput;
};

constexpr std::array<NodeKind, 2> NodeKinds{
    {{"", "Cast", 13, false}, {"-like", "CastLike", 15, true}}};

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
                if (source.dataType != target.dataType) {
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
    // ONNX states no rounding direction or subnormal behaviour for Cast and CastLike.
    return Plan{std::move(table), std::move(std::get<std::vector<Step>>(steps)), "unspecified",
                "unspecified"};
}

// ---- Model ----------------------------------------------------------------------------------

constexpr const char* InputName = "x";
constexpr const char* LikeName = "like";
constexpr const char* OutputName = "y";

// The protocol buffer wire format, as far as a model of one node needs it.
void appendVarint(std::string& message, std::uint64_t value) {
    while (value >= 0x80) {
        message += static_cast<char>((value & 0x7f) | 0x80);
        value >>= 7;
    }
    message += static_cast<char>(value);
}

void appendNumber(std::string& message, unsigned field, std::uint64_t value) {
    constexpr unsigned varintType = 0;
    appendVarint(message, (field << 3) | varintType);
    appendVarint(message, value);
}

void appendBytes(std::string& message, unsigned field, std::string_view value) {
    constexpr unsigned lengthDelimitedType = 2;
    appendVarint(message, (field << 3) | lengthDelimitedType);
    appendVarint(message, value.size());
    message += value;
}

// A ValueInfoProto of a tensor.
std::string tensorInfo(std::string_view name, ONNXTensorElementDataType dataType,
                       const std::vector<std::int64_t>& shape) {
    std::string dimensions;
    for (const std::int64_t size : shape) {
        std::string dimension;
        appendNumber(dimension, 1, static_cast<std::uint64_t>(size));
        appendBytes(dimensions, 1, dimension);
    }
    std::string tensorType;
    appendNumber(tensorType, 1, static_cast<std::uint64_t>(dataType));
    appendBytes(tensorType, 2, dimensions);
    std::string type;
    appendBytes(type, 1, tensorType);
    std::string info;
    appendBytes(info, 1, name);
    appendBytes(info, 2, type);
    return info;
}

// A ModelProto whose graph is the one node of the conversion.
std::string modelBytes(const Conversion& conversion, const std::vector<std::int64_t>& shape) {
    constexpr std::uint64_t irVersion = 8;
    constexpr std::uint64_t integerAttribute = 2;

    std::string node;
    appendBytes(node, 1, InputName);
    if (conversion.node.takesLikeInput) {
        appendBytes(node, 1, LikeName);
    }
    appendBytes(node, 2, OutputName);
    appendBytes(node, 4, conversion.node.operatorType);
    if (!conversion.node.takesLikeInput) {
        std::string to;
        appendBytes(to, 1, "to");
        appendNumber(to, 3, static_cast<std::uint64_t>(conversion.target.dataType));
        appendNumber(to, 20, integerAttribute);
        appendBytes(node, 5, to);
    }

    std::string graph;
    appendBytes(graph, 1, node);
    appendBytes(graph, 2, "conversion");
    appendBytes(graph, 11, tensorInfo(InputName, conversion.source.dataType, shape));
    if (conversion.node.takesLikeInput) {
        appendBytes(graph, 11, tensorInfo(LikeName, conversion.target.dataType, {1}));
    }
    appendBytes(graph, 12, tensorInfo(OutputName, conversion.target.dataType, shape));

    // The default domain.
    std::string opset;
    appendNumber(opset, 2, conversion.node.opset);

    std::string model;
    appendNumber(model, 1, irVersion);
    appendBytes(model, 7, graph);
    appendBytes(model, 8, opset);
    return model;
}

// ---- Device ---------------------------------------------------------------------------------

constexpr std::wstring_view DeviceNamePart = L"A770";

Result<ComPtr<IDXGIAdapter1>> findAdapter(IDXGIFactory4& factory) {
    for (UINT index = 0;; ++index) {
        ComPtr<IDXGIAdapter1> adapter;
        const HRESULT found = factory.EnumAdapters1(index, &adapter);
        if (found == DXGI_ERROR_NOT_FOUND) {
            break;
        }
        if (FAILED(found)) {
            return callFailure("IDXGIFactory1::EnumAdapters1", found);
        }
        DXGI_ADAPTER_DESC1 description{};
        const HRESULT read = adapter->GetDesc1(&description);
        if (FAILED(read)) {
            return callFailure("IDXGIAdapter1::GetDesc1", read);
        }
        if ((description.Flags & DXGI_ADAPTER_FLAG_SOFTWARE) == 0 &&
            std::wstring_view(description.Description).find(DeviceNamePart) !=
                std::wstring_view::npos) {
            return adapter;
        }
    }
    return Failure{"no DXGI hardware adapter whose description contains A770"};
}

// One D3D12 device with its DirectML device and the queue that the execution provider uses.
struct Device {
    ComPtr<ID3D12Device> d3d12;
    ComPtr<IDMLDevice> dml;
    ComPtr<ID3D12CommandQueue> queue;
};

Result<Device> openDevice(IDXGIAdapter1& adapter) {
    Device device;
    HRESULT code =
        D3D12CreateDevice(&adapter, D3D_FEATURE_LEVEL_11_0, IID_PPV_ARGS(&device.d3d12));
    if (FAILED(code)) {
        return callFailure("D3D12CreateDevice", code);
    }
    code = DMLCreateDevice(device.d3d12.Get(), DML_CREATE_DEVICE_FLAG_NONE,
                           IID_PPV_ARGS(&device.dml));
    if (FAILED(code)) {
        return callFailure("DMLCreateDevice", code);
    }
    D3D12_COMMAND_QUEUE_DESC queueDescription{};
    queueDescription.Type = D3D12_COMMAND_LIST_TYPE_COMPUTE;
    code = device.d3d12->CreateCommandQueue(&queueDescription, IID_PPV_ARGS(&device.queue));
    if (FAILED(code)) {
        return callFailure("ID3D12Device::CreateCommandQueue", code);
    }
    return device;
}

// ---- ONNX Runtime ---------------------------------------------------------------------------

struct ModuleFreer {
    void operator()(HMODULE module) const noexcept { FreeLibrary(module); }
};

using Module = std::unique_ptr<std::remove_pointer_t<HMODULE>, ModuleFreer>;

template <class Object>
struct Releaser {
    void(ORT_API_CALL* release)(Object*);
    void operator()(Object* object) const noexcept { release(object); }
};

template <class Object>
using Owned = std::unique_ptr<Object, Releaser<Object>>;

// Nothing for a successful call. Releases the status of a failed one.
std::optional<Failure> statusFailure(const OrtApi& api, std::string_view call, OrtStatus* status) {
    if (status == nullptr) {
        return std::nullopt;
    }
    Failure failure{std::string(call) + " failed: " + api.GetErrorMessage(status)};
    api.ReleaseStatus(status);
    return failure;
}

// Takes ownership of the object that `create` puts out.
template <class Object, class Create>
Result<Owned<Object>> own(const OrtApi& api, std::string_view call,
                          void(ORT_API_CALL* release)(Object*), Create create) {
    Object* created = nullptr;
    OrtStatus* status = create(&created);
    Owned<Object> object(created, {release});
    if (auto failure = statusFailure(api, call, status)) {
        return std::move(*failure);
    }
    return object;
}

void ORT_API_CALL writeLog(void*, OrtLoggingLevel severity, const char*, const char*, const char*,
                           const char* message) {
    const std::string_view text = message;
    if (severity >= ORT_LOGGING_LEVEL_ERROR || text.find("placed on") != std::string_view::npos) {
        std::cerr << text << '\n';
    }
}

// The members are destroyed in reverse order: the library is unloaded after its objects.
struct Runtime {
    Module library;
    const OrtApi* api = nullptr;
    Owned<OrtEnv> environment;
    Owned<OrtSessionOptions> options;
    Owned<OrtMemoryInfo> hostMemory;
};

// Session options that run a model on the DirectML execution provider of `device` or not at all.
Result<Owned<OrtSessionOptions>> createSessionOptions(const OrtApi& api, const Device& device) {
    auto created =
        own<OrtSessionOptions>(api, "CreateSessionOptions", api.ReleaseSessionOptions,
                               [&](OrtSessionOptions** out) {
                                   return api.CreateSessionOptions(out);
                               });
    if (const Failure* failure = std::get_if<Failure>(&created)) {
        return *failure;
    }
    OrtSessionOptions* options = std::get<Owned<OrtSessionOptions>>(created).get();
    // The DirectML execution provider takes neither parallel execution nor memory patterns.
    if (auto failure = statusFailure(api, "SetSessionExecutionMode",
                                     api.SetSessionExecutionMode(options, ORT_SEQUENTIAL))) {
        return std::move(*failure);
    }
    if (auto failure =
            statusFailure(api, "DisableMemPattern", api.DisableMemPattern(options))) {
        return std::move(*failure);
    }
    if (auto failure = statusFailure(
            api, "AddSessionConfigEntry",
            api.AddSessionConfigEntry(options, "session.disable_cpu_ep_fallback", "1"))) {
        return std::move(*failure);
    }
    const void* providerApi = nullptr;
    if (auto failure = statusFailure(
            api, "GetExecutionProviderApi",
            api.GetExecutionProviderApi("DML", ORT_API_VERSION, &providerApi))) {
        return std::move(*failure);
    }
    const auto& dml = *static_cast<const OrtDmlApi*>(providerApi);
    if (auto failure = statusFailure(api, "SessionOptionsAppendExecutionProvider_DML1",
                                     dml.SessionOptionsAppendExecutionProvider_DML1(
                                         options, device.dml.Get(), device.queue.Get()))) {
        return std::move(*failure);
    }
    return std::move(std::get<Owned<OrtSessionOptions>>(created));
}

Result<Runtime> openRuntime(const Device& device) {
    Runtime runtime;
    runtime.library.reset(
        LoadLibraryExW(L"onnxruntime.dll", nullptr, LOAD_LIBRARY_SEARCH_SYSTEM32));
    if (!runtime.library) {
        return callFailure("LoadLibraryExW(onnxruntime.dll)",
                           HRESULT_FROM_WIN32(GetLastError()));
    }
    const auto getApiBase = reinterpret_cast<decltype(&OrtGetApiBase)>(
        GetProcAddress(runtime.library.get(), "OrtGetApiBase"));
    if (getApiBase == nullptr) {
        return callFailure("GetProcAddress(OrtGetApiBase)", HRESULT_FROM_WIN32(GetLastError()));
    }
    runtime.api = getApiBase()->GetApi(ORT_API_VERSION);
    if (runtime.api == nullptr) {
        return Failure{"onnxruntime.dll does not have API version " +
                       std::to_string(ORT_API_VERSION)};
    }
    const OrtApi& api = *runtime.api;

    // The node placements are verbose messages, and the level of the environment decides whether
    // they reach the logger: a verbose level set on the session alone does not.
    auto environment =
        own<OrtEnv>(api, "CreateEnvWithCustomLogger", api.ReleaseEnv, [&](OrtEnv** out) {
            return api.CreateEnvWithCustomLogger(writeLog, nullptr, ORT_LOGGING_LEVEL_VERBOSE,
                                                 "onnxruntime-adapter", out);
        });
    if (const Failure* failure = std::get_if<Failure>(&environment)) {
        return *failure;
    }
    runtime.environment = std::move(std::get<Owned<OrtEnv>>(environment));

    auto options = createSessionOptions(api, device);
    if (const Failure* failure = std::get_if<Failure>(&options)) {
        return *failure;
    }
    runtime.options = std::move(std::get<Owned<OrtSessionOptions>>(options));

    auto hostMemory = own<OrtMemoryInfo>(
        api, "CreateCpuMemoryInfo", api.ReleaseMemoryInfo, [&](OrtMemoryInfo** out) {
            return api.CreateCpuMemoryInfo(OrtArenaAllocator, OrtMemTypeDefault, out);
        });
    if (const Failure* failure = std::get_if<Failure>(&hostMemory)) {
        return *failure;
    }
    runtime.hostMemory = std::move(std::get<Owned<OrtMemoryInfo>>(hostMemory));
    return runtime;
}

// ---- Conversion -----------------------------------------------------------------------------

std::optional<std::vector<std::int64_t>> dimensionsOf(const std::vector<std::string>& shape) {
    std::vector<std::int64_t> dimensions;
    dimensions.reserve(shape.size());
    for (const std::string& size : shape) {
        std::int64_t value = 0;
        const auto parsed = std::from_chars(size.data(), size.data() + size.size(), value);
        if (parsed.ec != std::errc{}) {
            return std::nullopt;
        }
        dimensions.push_back(value);
    }
    return dimensions;
}

// A tensor value over `size` bytes at `data`, which has to stay as long as the value.
Result<Owned<OrtValue>> createTensor(const Runtime& runtime, void* data, std::size_t size,
                                     const std::vector<std::int64_t>& dimensions,
                                     ONNXTensorElementDataType dataType) {
    const OrtApi& api = *runtime.api;
    return own<OrtValue>(
        api, "CreateTensorWithDataAsOrtValue", api.ReleaseValue, [&](OrtValue** out) {
            return api.CreateTensorWithDataAsOrtValue(runtime.hostMemory.get(), data, size,
                                                      dimensions.data(), dimensions.size(),
                                                      dataType, out);
        });
}

// The elements of `value`, which has to be a tensor of the data type and the dimensions.
Result<std::vector<std::byte>> readElements(const OrtApi& api, OrtValue& value,
                                            ONNXTensorElementDataType dataType,
                                            const std::vector<std::int64_t>& dimensions,
                                            std::size_t size) {
    const auto info = own<OrtTensorTypeAndShapeInfo>(
        api, "GetTensorTypeAndShape", api.ReleaseTensorTypeAndShapeInfo,
        [&](OrtTensorTypeAndShapeInfo** out) { return api.GetTensorTypeAndShape(&value, out); });
    if (const Failure* failure = std::get_if<Failure>(&info)) {
        return *failure;
    }
    const OrtTensorTypeAndShapeInfo* shapeInfo =
        std::get<Owned<OrtTensorTypeAndShapeInfo>>(info).get();
    ONNXTensorElementDataType actualType = ONNX_TENSOR_ELEMENT_DATA_TYPE_UNDEFINED;
    if (auto failure = statusFailure(api, "GetTensorElementType",
                                     api.GetTensorElementType(shapeInfo, &actualType))) {
        return std::move(*failure);
    }
    std::size_t rank = 0;
    if (auto failure = statusFailure(api, "GetDimensionsCount",
                                     api.GetDimensionsCount(shapeInfo, &rank))) {
        return std::move(*failure);
    }
    std::vector<std::int64_t> actualDimensions(rank);
    if (auto failure = statusFailure(
            api, "GetDimensions",
            api.GetDimensions(shapeInfo, actualDimensions.data(), actualDimensions.size()))) {
        return std::move(*failure);
    }
    if (actualType != dataType || actualDimensions != dimensions) {
        return Failure{"the output does not have the data type and shape of the case"};
    }
    void* data = nullptr;
    if (auto failure = statusFailure(api, "GetTensorMutableData",
                                     api.GetTensorMutableData(&value, &data))) {
        return std::move(*failure);
    }
    std::vector<std::byte> elements(size);
    if (size != 0) {
        std::memcpy(elements.data(), data, size);
    }
    return elements;
}

// Makes a session for a model of the one node and runs it on `input`.
Result<Tensor> runConversion(const Runtime& runtime, const Conversion& conversion, Tensor input) {
    const OrtApi& api = *runtime.api;
    const auto dimensions = dimensionsOf(input.shape);
    if (!dimensions) {
        return Failure{"a size of the tensor does not fit a model dimension"};
    }
    const std::string model = modelBytes(conversion, *dimensions);
    const auto session = own<OrtSession>(
        api, "CreateSessionFromArray", api.ReleaseSession, [&](OrtSession** out) {
            return api.CreateSessionFromArray(runtime.environment.get(), model.data(),
                                              model.size(), runtime.options.get(), out);
        });
    if (const Failure* failure = std::get_if<Failure>(&session)) {
        return *failure;
    }

    const auto source = createTensor(runtime, input.bytes.data(), input.bytes.size(),
                                     *dimensions, conversion.source.dataType);
    if (const Failure* failure = std::get_if<Failure>(&source)) {
        return *failure;
    }
    // CastLike reads only the data type of its second input.
    std::array<std::byte, 8> likeElement{};
    Owned<OrtValue> like;
    if (conversion.node.takesLikeInput) {
        auto created = createTensor(runtime, likeElement.data(), conversion.target.bytes, {1},
                                    conversion.target.dataType);
        if (const Failure* failure = std::get_if<Failure>(&created)) {
            return *failure;
        }
        like = std::move(std::get<Owned<OrtValue>>(created));
    }

    const std::array<const char*, 2> inputNames{InputName, LikeName};
    const std::array<const OrtValue*, 2> inputs{std::get<Owned<OrtValue>>(source).get(),
                                                like.get()};
    const std::size_t inputCount = conversion.node.takesLikeInput ? 2 : 1;
    const std::array<const char*, 1> outputNames{OutputName};
    const auto output =
        own<OrtValue>(api, "Run", api.ReleaseValue, [&](OrtValue** out) {
            return api.Run(std::get<Owned<OrtSession>>(session).get(), nullptr, inputNames.data(),
                           inputs.data(), inputCount, outputNames.data(), outputNames.size(), out);
        });
    if (const Failure* failure = std::get_if<Failure>(&output)) {
        return *failure;
    }

    auto elements = readElements(api, *std::get<Owned<OrtValue>>(output).get(),
                                 conversion.target.dataType, *dimensions,
                                 input.count() * conversion.target.bytes);
    if (const Failure* failure = std::get_if<Failure>(&elements)) {
        return *failure;
    }
    return Tensor{std::move(input.shape), conversion.target.bytes,
                  std::move(std::get<std::vector<std::byte>>(elements))};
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

// File version of the first module loaded into this process whose file name `matches`.
template <class Matches>
std::optional<std::string> loadedModuleVersion(Matches matches) {
    const HANDLE process = GetCurrentProcess();
    DWORD needed = 0;
    if (!EnumProcessModules(process, nullptr, 0, &needed)) {
        return std::nullopt;
    }
    std::vector<HMODULE> modules(needed / sizeof(HMODULE));
    if (!EnumProcessModules(process, modules.data(),
                            static_cast<DWORD>(modules.size() * sizeof(HMODULE)), &needed)) {
        return std::nullopt;
    }
    std::wstring path(32768, L'\0');
    for (const HMODULE module : modules) {
        const DWORD length =
            GetModuleFileNameW(module, path.data(), static_cast<DWORD>(path.size()));
        if (length == 0 || length >= path.size()) {
            continue;
        }
        const std::wstring_view full(path.data(), length);
        if (matches(full.substr(full.find_last_of(L'\\') + 1))) {
            return fileVersion(path.c_str());
        }
    }
    return std::nullopt;
}

// The graphics compiler that the driver has loaded to build the shaders of DirectML.
bool isKernelCompiler(std::wstring_view module) {
    return module.size() >= 3 && _wcsnicmp(module.data(), L"igc", 3) == 0;
}

bool isNamed(std::wstring_view module, std::wstring_view name) {
    return module.size() == name.size() &&
           _wcsnicmp(module.data(), name.data(), name.size()) == 0;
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

std::optional<std::string> toUtf8(std::wstring_view text) {
    const int length = static_cast<int>(text.size());
    const int size =
        WideCharToMultiByte(CP_UTF8, 0, text.data(), length, nullptr, 0, nullptr, nullptr);
    if (size == 0) {
        return std::nullopt;
    }
    std::string converted(static_cast<std::size_t>(size), '\0');
    if (WideCharToMultiByte(CP_UTF8, 0, text.data(), length, converted.data(), size, nullptr,
                            nullptr) != size) {
        return std::nullopt;
    }
    return converted;
}

struct Environment {
    std::string device;
    std::string driver;
    std::string kernelCompiler;
    std::string onnxRuntime;
    std::string directMl;
};

// To be called after the device has done its work, when the compiler is loaded. The device name and
// driver version are those of the adapter on which the D3D12 device was created.
Result<Environment> readEnvironment(IDXGIFactory4& factory, ID3D12Device& device) {
    ComPtr<IDXGIAdapter> adapter;
    HRESULT code = factory.EnumAdapterByLuid(device.GetAdapterLuid(), IID_PPV_ARGS(&adapter));
    if (FAILED(code)) {
        return callFailure("IDXGIFactory4::EnumAdapterByLuid", code);
    }
    DXGI_ADAPTER_DESC description{};
    code = adapter->GetDesc(&description);
    if (FAILED(code)) {
        return callFailure("IDXGIAdapter::GetDesc", code);
    }
    auto name = toUtf8(description.Description);
    if (!name) {
        return Failure{"cannot read the name of the adapter"};
    }
    LARGE_INTEGER driver{};
    code = adapter->CheckInterfaceSupport(__uuidof(IDXGIDevice), &driver);
    if (FAILED(code)) {
        return callFailure("IDXGIAdapter::CheckInterfaceSupport", code);
    }
    const auto high = static_cast<DWORD>(driver.HighPart);
    const DWORD low = driver.LowPart;
    auto compiler = loadedModuleVersion(isKernelCompiler);
    if (!compiler) {
        return Failure{"cannot read the version of the loaded kernel compiler"};
    }
    auto onnxRuntime = loadedModuleVersion(
        [](std::wstring_view module) { return isNamed(module, L"onnxruntime.dll"); });
    if (!onnxRuntime) {
        return Failure{"cannot read the version of the loaded onnxruntime.dll"};
    }
    auto directMl = loadedModuleVersion(
        [](std::wstring_view module) { return isNamed(module, L"DirectML.dll"); });
    if (!directMl) {
        return Failure{"cannot read the version of the loaded DirectML.dll"};
    }
    return Environment{std::move(*name),
                       std::to_string(HIWORD(high)) + "." + std::to_string(LOWORD(high)) + "." +
                           std::to_string(HIWORD(low)) + "." + std::to_string(LOWORD(low)),
                       std::move(*compiler), std::move(*onnxRuntime), std::move(*directMl)};
}

struct Settings {
    std::string seed;
    std::string count;
    std::string maxSize;
};

std::string libraryJson(std::string_view name, std::string_view version) {
    return "{\"name\": " + jsonString(name) + ", \"version\": " + jsonString(version) + "}";
}

std::string recordJson(const Environment& environment, const Settings& settings,
                       std::string_view roundingMode, std::string_view subnormalMode) {
    // The adapter hands no options to the kernel compiler.
    return "{\n  \"device\": " + jsonString(environment.device) +
           ",\n  \"driver\": " + jsonString(environment.driver) +
           ",\n  \"compilers\": [\n    {\"role\": \"host\", \"name\": \"MSVC\", \"version\": " +
           jsonString(hostCompilerVersion()) +
           "},\n    {\"role\": \"kernel\", \"name\": \"IGC\", \"version\": " +
           jsonString(environment.kernelCompiler) + "}\n  ],\n  \"libraries\": [\n    " +
           libraryJson("onnxruntime.dll", environment.onnxRuntime) + ",\n    " +
           libraryJson("DirectML.dll", environment.directMl) +
           "\n  ],\n  \"buildOptions\": \"\"" + ",\n  \"roundingMode\": " +
           jsonString(roundingMode) + ",\n  \"subnormalMode\": " + jsonString(subnormalMode) +
           ",\n  \"seed\": " + settings.seed + ",\n  \"count\": " + settings.count +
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
std::optional<Failure> writeResults(const fs::path& path, const Runtime& runtime,
                                    const std::vector<Conversion>& table,
                                    std::vector<Step> steps) {
    std::ofstream stream(path, std::ios::binary | std::ios::trunc);
    std::string line;
    for (std::size_t i = 0; i < steps.size(); ++i) {
        const Conversion& conversion = table[steps[i].conversion];
        const auto result = runConversion(runtime, conversion, std::move(steps[i].input));
        if (const Failure* failure = std::get_if<Failure>(&result)) {
            return Failure{"input line " + std::to_string(i + 1) + " (" + conversion.name +
                           ") failed: " + failure->reason};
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

    ComPtr<IDXGIFactory4> factory;
    const HRESULT code = CreateDXGIFactory1(IID_PPV_ARGS(&factory));
    if (FAILED(code)) {
        return callFailure("CreateDXGIFactory1", code);
    }
    const auto adapter = findAdapter(*factory.Get());
    if (const Failure* failure = std::get_if<Failure>(&adapter)) {
        return *failure;
    }
    const auto opened = openDevice(*std::get<ComPtr<IDXGIAdapter1>>(adapter).Get());
    if (const Failure* failure = std::get_if<Failure>(&opened)) {
        return *failure;
    }
    const Device& device = std::get<Device>(opened);
    const auto loaded = openRuntime(device);
    if (const Failure* failure = std::get_if<Failure>(&loaded)) {
        return *failure;
    }
    const Runtime& runtime = std::get<Runtime>(loaded);

    const fs::path newOutput = temporaryFor(call.output);
    const fs::path newRecord = temporaryFor(call.record());
    if (auto failure = writeResults(newOutput, runtime, plan.table, std::move(plan.steps))) {
        return failure;
    }
    const auto environment = readEnvironment(*factory.Get(), *device.d3d12.Get());
    if (const Failure* failure = std::get_if<Failure>(&environment)) {
        return *failure;
    }
    const std::string record =
        recordJson(std::get<Environment>(environment), Settings{*seed, *count, *maxSize},
                   plan.roundingMode, plan.subnormalMode);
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
        std::cerr << "usage: onnxruntime-adapter <operation> --seed <seed> --count <count> "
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
