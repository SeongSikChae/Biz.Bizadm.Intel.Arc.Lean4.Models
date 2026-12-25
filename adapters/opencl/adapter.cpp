// OpenCL adapter: <exe> <operation> --seed S --count N --max-size M <input-file> <output-file>
//
// f32-add: each input line holds two f32 tensors of one shape; each output line holds their sum.
// convert: each input line holds the name of a conversion case and one tensor; each output line
// holds the converted tensor.
//
// Every output element is computed by the A770. A successful run also writes <output-file>.run.json.
// A failed run whose arguments have the expected shape leaves neither file.

#define CL_TARGET_OPENCL_VERSION 300
#include <CL/cl.h>

#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#include <psapi.h>

#include <algorithm>
#include <array>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <system_error>
#include <type_traits>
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

Failure openClFailure(std::string_view call, cl_int code) {
    return Failure{std::string(call) + " failed with OpenCL error " + std::to_string(code)};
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

// ---- Kernels --------------------------------------------------------------------------------

constexpr const char* NoBuildOptions = "";
constexpr const char* DenormsAreZero = "-cl-denorms-are-zero";

// One kernel of one program. Programs differ in the options they are built with.
struct KernelName {
    std::string_view buildOptions;
    std::string function;
};

// What one input line asks of the device.
struct Step {
    KernelName kernel;
    std::vector<Tensor> inputs;
    std::size_t outputBytes;
};

struct ProgramSource {
    const char* buildOptions;
    std::string source;
};

// The work of one run, and what its record says about the settings of the arithmetic.
struct Plan {
    std::vector<ProgramSource> programs;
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

// ---- f32-add --------------------------------------------------------------------------------

constexpr const char* AddSource = R"(
__kernel void f32_add(__global const uint* a, __global const uint* b, __global uint* out) {
    const size_t i = get_global_id(0);
    out[i] = as_uint(as_float(a[i]) + as_float(b[i]));
}
)";

// Two tensors of the same shape, separated by one space.
Result<Step> parseAddition(std::string_view line) {
    const std::size_t space = line.find(' ');
    if (space == std::string_view::npos) {
        return Failure{"cannot be read"};
    }
    auto left = parseTensor(line.substr(0, space), sizeof(cl_uint));
    auto right = parseTensor(line.substr(space + 1), sizeof(cl_uint));
    if (!left || !right || left->shape != right->shape) {
        return Failure{"cannot be read"};
    }
    Step step{{NoBuildOptions, "f32_add"}, {}, sizeof(cl_uint)};
    step.inputs.push_back(std::move(*left));
    step.inputs.push_back(std::move(*right));
    return step;
}

Result<Plan> planAddition(std::string_view text) {
    auto steps = parseSteps(text, parseAddition);
    if (const Failure* failure = std::get_if<Failure>(&steps)) {
        return *failure;
    }
    return Plan{{{NoBuildOptions, AddSource}},
                std::move(std::get<std::vector<Step>>(steps)),
                "nearest-even",
                "preserve"};
}

// ---- convert --------------------------------------------------------------------------------

struct ElementType {
    std::string_view caseName;
    // The OpenCL type of the buffer that holds the bits. For an integer type it is also the type
    // in the name of its `convert_` function.
    std::string_view clType;
    std::size_t bytes;
};

constexpr ElementType F32{"f32", "uint", 4};
constexpr ElementType F16{"f16", "ushort", 2};
constexpr ElementType Bf16{"bf16", "ushort", 2};
constexpr ElementType Bool{"bool", "uchar", 1};
constexpr std::array<ElementType, 8> Integers{{{"s8", "char", 1},
                                               {"u8", "uchar", 1},
                                               {"s16", "short", 2},
                                               {"u16", "ushort", 2},
                                               {"s32", "int", 4},
                                               {"u32", "uint", 4},
                                               {"s64", "long", 8},
                                               {"u64", "ulong", 8}}};
constexpr ElementType S32 = Integers[4];

struct Conversion {
    std::string name;
    ElementType source;
    ElementType target;
    // The body of the kernel: converts `in[i]` into `out[i]`.
    std::string statement;
    const char* buildOptions;

    std::string function() const {
        std::string identifier = "case_" + name;
        std::replace(identifier.begin(), identifier.end(), '-', '_');
        return identifier;
    }
};

struct Named {
    std::string_view suffix;
    std::string_view function;
};

// Every conversion case that this adapter runs: its name, the built-in function it calls and the
// options its kernel is built with.
std::vector<Conversion> conversionTable() {
    std::vector<Conversion> table;
    const auto add = [&table](std::string name, ElementType source, ElementType target,
                              std::string statement, const char* buildOptions = NoBuildOptions) {
        table.push_back({std::move(name), source, target, std::move(statement), buildOptions});
    };
    // The same kernel under both build settings; the second case name ends with "-daz".
    const auto addBoth = [&add](const std::string& name, ElementType source, ElementType target,
                                const std::string& statement) {
        add(name, source, target, statement);
        add(name + "-daz", source, target, statement, DenormsAreZero);
    };

    for (const auto& [suffix, function] : {Named{"", "convert_half"},
                                           Named{"-rte", "convert_half_rte"},
                                           Named{"-rtz", "convert_half_rtz"},
                                           Named{"-rtp", "convert_half_rtp"},
                                           Named{"-rtn", "convert_half_rtn"}}) {
        addBoth("f32-f16" + std::string(suffix), F32, F16,
                "out[i] = as_ushort(" + std::string(function) + "(as_float(in[i])));");
    }
    for (const auto& [suffix, function] :
         {Named{"-store", "vstore_half"}, Named{"-store-rtz", "vstore_half_rtz"}}) {
        addBoth("f32-f16" + std::string(suffix), F32, F16,
                std::string(function) + "(as_float(in[i]), i, (__global half*)out);");
    }
    addBoth("f32-bf16", F32, Bf16,
            "out[i] = intel_convert_bfloat16_as_ushort(as_float(in[i]));");

    addBoth("f16-f32", F16, F32, "out[i] = as_uint(convert_float(as_half(in[i])));");
    addBoth("f16-f32-load", F16, F32,
            "out[i] = as_uint(vload_half(i, (__global const half*)in));");
    addBoth("bf16-f32", Bf16, F32, "out[i] = as_uint(intel_convert_as_bfloat16_float(in[i]));");

    addBoth("f32-add-zero", F32, F32, "out[i] = as_uint(as_float(in[i]) + 0.0f);");
    addBoth("f16-add-zero", F16, F16, "out[i] = as_ushort(as_half(in[i]) + (half)0);");

    for (const auto& [suffix, function] : {Named{"", ""},
                                           Named{"-sat", "_sat"},
                                           Named{"-sat-rte", "_sat_rte"}}) {
        for (const ElementType& target : Integers) {
            add("f32-" + std::string(target.caseName) + std::string(suffix), F32, target,
                "out[i] = convert_" + std::string(target.clType) + std::string(function) +
                    "(as_float(in[i]));");
        }
    }
    for (const ElementType& source : Integers) {
        add(std::string(source.caseName) + "-f32", source, F32,
            "out[i] = as_uint(convert_float(in[i]));");
        add(std::string(source.caseName) + "-f16", source, F16,
            "out[i] = as_ushort(convert_half(in[i]));");
    }
    for (const auto& [suffix, function] : {Named{"", ""}, Named{"-sat", "_sat"}}) {
        for (const ElementType& source : Integers) {
            for (const ElementType& target : Integers) {
                if (source.caseName == target.caseName) {
                    continue;
                }
                add(std::string(source.caseName) + "-" + std::string(target.caseName) +
                        std::string(suffix),
                    source, target,
                    "out[i] = convert_" + std::string(target.clType) + std::string(function) +
                        "(in[i]);");
            }
        }
    }

    add("f32-bool", F32, Bool, "out[i] = (uchar)(bool)as_float(in[i]);");
    add("f16-bool", F16, Bool, "out[i] = (uchar)(bool)as_half(in[i]);");
    add("s32-bool", S32, Bool, "out[i] = (uchar)(bool)in[i];");
    return table;
}

// The kernels of every case that is built with `buildOptions`.
std::string conversionSource(const std::vector<Conversion>& table, std::string_view buildOptions) {
    std::string source =
        "#pragma OPENCL EXTENSION cl_khr_fp16 : enable\n"
        "#pragma OPENCL EXTENSION cl_intel_bfloat16_conversions : enable\n";
    for (const Conversion& conversion : table) {
        if (conversion.buildOptions != buildOptions) {
            continue;
        }
        source += "__kernel void " + conversion.function() + "(__global const " +
                  std::string(conversion.source.clType) + "* in, __global " +
                  std::string(conversion.target.clType) +
                  "* out) {\n    const size_t i = get_global_id(0);\n    " +
                  conversion.statement + "\n}\n";
    }
    return source;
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
    Step step{{found->buildOptions, found->function()}, {}, found->target.bytes};
    step.inputs.push_back(std::move(*elements));
    return step;
}

Result<Plan> planConversion(std::string_view text) {
    const std::vector<Conversion> table = conversionTable();
    auto parsed = parseSteps(
        text, [&table](std::string_view line) { return parseConversion(table, line); });
    if (const Failure* failure = std::get_if<Failure>(&parsed)) {
        return *failure;
    }
    // The cases of one run differ in rounding and subnormal settings.
    Plan plan{{}, std::move(std::get<std::vector<Step>>(parsed)), "unspecified", "unspecified"};
    for (const char* options : {NoBuildOptions, DenormsAreZero}) {
        const bool used =
            std::any_of(plan.steps.begin(), plan.steps.end(), [options](const Step& step) {
                return step.kernel.buildOptions == options;
            });
        // The record names the kernel compiler, which is loaded by building a program.
        if (used || (plan.steps.empty() && options == NoBuildOptions)) {
            plan.programs.push_back({options, conversionSource(table, options)});
        }
    }
    return plan;
}

// ---- Device ---------------------------------------------------------------------------------

constexpr std::string_view DeviceNamePart = "A770";

template <class Handle, cl_int(CL_API_CALL* Release)(Handle)>
struct Releaser {
    void operator()(Handle handle) const noexcept { Release(handle); }
};

template <class Handle, cl_int(CL_API_CALL* Release)(Handle)>
using Owned = std::unique_ptr<std::remove_pointer_t<Handle>, Releaser<Handle, Release>>;

using Context = Owned<cl_context, clReleaseContext>;
using Queue = Owned<cl_command_queue, clReleaseCommandQueue>;
using Program = Owned<cl_program, clReleaseProgram>;
using Kernel = Owned<cl_kernel, clReleaseKernel>;
using Buffer = Owned<cl_mem, clReleaseMemObject>;

struct Device {
    cl_platform_id platform;
    cl_device_id id;
};

template <class Object, class Info>
Result<std::string> infoString(cl_int(CL_API_CALL* query)(Object, Info, std::size_t, void*,
                                                           std::size_t*),
                               Object object, Info info) {
    std::size_t size = 0;
    cl_int code = query(object, info, 0, nullptr, &size);
    if (code != CL_SUCCESS) {
        return openClFailure("reading a platform or device property", code);
    }
    std::string value(size, '\0');
    code = query(object, info, size, value.data(), nullptr);
    if (code != CL_SUCCESS) {
        return openClFailure("reading a platform or device property", code);
    }
    while (!value.empty() && value.back() == '\0') {
        value.pop_back();
    }
    return value;
}

Result<Device> findDevice() {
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
            const auto name = infoString(clGetDeviceInfo, device, cl_device_info{CL_DEVICE_NAME});
            if (const Failure* failure = std::get_if<Failure>(&name)) {
                return *failure;
            }
            if (std::get<std::string>(name).find(DeviceNamePart) != std::string::npos) {
                return Device{platform, device};
            }
        }
    }
    return Failure{"no GPU device whose name contains " + std::string(DeviceNamePart)};
}

struct Session {
    Context context;
    Queue queue;
};

Result<Session> openSession(const Device& device) {
    cl_int code = CL_SUCCESS;
    const cl_context_properties properties[] = {
        CL_CONTEXT_PLATFORM, reinterpret_cast<cl_context_properties>(device.platform), 0};
    Context context(clCreateContext(properties, 1, &device.id, nullptr, nullptr, &code));
    if (code != CL_SUCCESS) {
        return openClFailure("clCreateContext", code);
    }
    Queue queue(clCreateCommandQueueWithProperties(context.get(), device.id, nullptr, &code));
    if (code != CL_SUCCESS) {
        return openClFailure("clCreateCommandQueueWithProperties", code);
    }
    return Session{std::move(context), std::move(queue)};
}

struct BuiltProgram {
    Program program;
    // The options text that was handed to the kernel compiler.
    std::string_view buildOptions;
};

Result<BuiltProgram> buildProgram(const Session& session, const Device& device,
                                  const ProgramSource& source) {
    cl_int code = CL_SUCCESS;
    const char* text = source.source.c_str();
    Program program(clCreateProgramWithSource(session.context.get(), 1, &text, nullptr, &code));
    if (code != CL_SUCCESS) {
        return openClFailure("clCreateProgramWithSource", code);
    }
    code = clBuildProgram(program.get(), 1, &device.id, source.buildOptions, nullptr, nullptr);
    if (code != CL_SUCCESS) {
        Failure failure = openClFailure("clBuildProgram", code);
        std::size_t size = 0;
        if (clGetProgramBuildInfo(program.get(), device.id, CL_PROGRAM_BUILD_LOG, 0, nullptr,
                                  &size) == CL_SUCCESS) {
            std::string log(size, '\0');
            if (clGetProgramBuildInfo(program.get(), device.id, CL_PROGRAM_BUILD_LOG, size,
                                      log.data(), nullptr) == CL_SUCCESS) {
                failure.reason += "\n" + log;
            }
        }
        return failure;
    }
    return BuiltProgram{std::move(program), source.buildOptions};
}

// Runs one work item per element. The kernel takes the input buffers and then the output buffer.
Result<std::vector<std::byte>> runKernel(const Session& session, cl_kernel kernel,
                                         std::span<const Tensor> inputs, std::size_t outputBytes) {
    const std::size_t count = inputs.front().count();
    std::vector<std::byte> result(count * outputBytes);
    // OpenCL has no empty buffers.
    if (count == 0) {
        return result;
    }
    cl_int code = CL_SUCCESS;
    std::vector<Buffer> buffers;
    for (const Tensor& input : inputs) {
        buffers.emplace_back(clCreateBuffer(session.context.get(), CL_MEM_READ_ONLY,
                                            input.bytes.size(), nullptr, &code));
        if (code != CL_SUCCESS) {
            return openClFailure("clCreateBuffer", code);
        }
        code = clEnqueueWriteBuffer(session.queue.get(), buffers.back().get(), CL_TRUE, 0,
                                    input.bytes.size(), input.bytes.data(), 0, nullptr, nullptr);
        if (code != CL_SUCCESS) {
            return openClFailure("clEnqueueWriteBuffer", code);
        }
    }
    buffers.emplace_back(clCreateBuffer(session.context.get(), CL_MEM_WRITE_ONLY, result.size(),
                                        nullptr, &code));
    if (code != CL_SUCCESS) {
        return openClFailure("clCreateBuffer", code);
    }
    for (std::size_t i = 0; i < buffers.size(); ++i) {
        const cl_mem argument = buffers[i].get();
        code = clSetKernelArg(kernel, static_cast<cl_uint>(i), sizeof(cl_mem), &argument);
        if (code != CL_SUCCESS) {
            return openClFailure("clSetKernelArg", code);
        }
    }
    code = clEnqueueNDRangeKernel(session.queue.get(), kernel, 1, nullptr, &count, nullptr, 0,
                                  nullptr, nullptr);
    if (code != CL_SUCCESS) {
        return openClFailure("clEnqueueNDRangeKernel", code);
    }
    code = clEnqueueReadBuffer(session.queue.get(), buffers.back().get(), CL_TRUE, 0,
                               result.size(), result.data(), 0, nullptr, nullptr);
    if (code != CL_SUCCESS) {
        return openClFailure("clEnqueueReadBuffer", code);
    }
    code = clFinish(session.queue.get());
    if (code != CL_SUCCESS) {
        return openClFailure("clFinish", code);
    }
    return result;
}

Result<Tensor> runStep(const Session& session, const std::vector<BuiltProgram>& programs,
                       const Step& step) {
    const auto built =
        std::find_if(programs.begin(), programs.end(), [&step](const BuiltProgram& program) {
            return program.buildOptions == step.kernel.buildOptions;
        });
    if (built == programs.end()) {
        return Failure{"no program was built for a kernel"};
    }
    cl_int code = CL_SUCCESS;
    const Kernel kernel(
        clCreateKernel(built->program.get(), step.kernel.function.c_str(), &code));
    if (code != CL_SUCCESS) {
        return openClFailure("clCreateKernel", code);
    }
    auto bytes = runKernel(session, kernel.get(), step.inputs, step.outputBytes);
    if (const Failure* failure = std::get_if<Failure>(&bytes)) {
        return *failure;
    }
    return Tensor{step.inputs.front().shape, step.outputBytes,
                  std::move(std::get<std::vector<std::byte>>(bytes))};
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

struct Environment {
    std::string device;
    std::string driver;
    std::string kernelCompiler;
    std::string platformName;
    std::string platformVersion;
};

Result<Environment> readEnvironment(const Device& device) {
    auto name = infoString(clGetDeviceInfo, device.id, cl_device_info{CL_DEVICE_NAME});
    auto driver = infoString(clGetDeviceInfo, device.id, cl_device_info{CL_DRIVER_VERSION});
    auto platformName =
        infoString(clGetPlatformInfo, device.platform, cl_platform_info{CL_PLATFORM_NAME});
    auto platformVersion =
        infoString(clGetPlatformInfo, device.platform, cl_platform_info{CL_PLATFORM_VERSION});
    auto compiler = loadedKernelCompilerVersion();
    for (const auto* value : {&name, &driver, &platformName, &platformVersion, &compiler}) {
        if (const Failure* failure = std::get_if<Failure>(value)) {
            return *failure;
        }
    }
    return Environment{std::move(std::get<std::string>(name)),
                       std::move(std::get<std::string>(driver)),
                       std::move(std::get<std::string>(compiler)),
                       std::move(std::get<std::string>(platformName)),
                       std::move(std::get<std::string>(platformVersion))};
}

struct Settings {
    std::string seed;
    std::string count;
    std::string maxSize;
};

// The options of every program that was built, separated by spaces.
std::string joinedBuildOptions(const std::vector<BuiltProgram>& programs) {
    std::string joined;
    for (const BuiltProgram& built : programs) {
        if (built.buildOptions.empty()) {
            continue;
        }
        if (!joined.empty()) {
            joined += ' ';
        }
        joined += built.buildOptions;
    }
    return joined;
}

std::string recordJson(const Environment& environment, const Settings& settings,
                       std::string_view buildOptions, std::string_view roundingMode,
                       std::string_view subnormalMode) {
    return "{\n  \"device\": " + jsonString(environment.device) +
           ",\n  \"driver\": " + jsonString(environment.driver) +
           ",\n  \"compilers\": [\n    {\"role\": \"host\", \"name\": \"MSVC\", \"version\": " +
           jsonString(hostCompilerVersion()) +
           "},\n    {\"role\": \"kernel\", \"name\": \"IGC\", \"version\": " +
           jsonString(environment.kernelCompiler) +
           "}\n  ],\n  \"libraries\": [\n    {\"name\": " + jsonString(environment.platformName) +
           ", \"version\": " + jsonString(environment.platformVersion) +
           "}\n  ],\n  \"buildOptions\": " + jsonString(buildOptions) +
           ",\n  \"roundingMode\": " + jsonString(roundingMode) +
           ",\n  \"subnormalMode\": " + jsonString(subnormalMode) +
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
// large run does not fit comfortably in memory.
std::optional<Failure> writeResults(const fs::path& path, const Session& session,
                                    const std::vector<BuiltProgram>& programs,
                                    const std::vector<Step>& steps) {
    std::ofstream stream(path, std::ios::binary | std::ios::trunc);
    std::string line;
    for (const Step& step : steps) {
        const auto result = runStep(session, programs, step);
        if (const Failure* failure = std::get_if<Failure>(&result)) {
            return *failure;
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

constexpr std::array<Operation, 2> Operations{{{L"f32-add", planAddition},
                                               {L"convert", planConversion}}};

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
        return Failure{"unknown operation; only f32-add and convert are supported"};
    }
    const auto seed = canonicalDecimal(call.seed);
    const auto count = canonicalDecimal(call.count);
    const auto maxSize = canonicalDecimal(call.maxSize);
    if (!seed || !count || !maxSize) {
        return Failure{"--seed, --count and --max-size take non-negative decimal numbers"};
    }

    const auto read = readPlan(call.input, operation->plan);
    if (const Failure* failure = std::get_if<Failure>(&read)) {
        return *failure;
    }
    const auto& plan = std::get<Plan>(read);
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

    const auto found = findDevice();
    if (const Failure* failure = std::get_if<Failure>(&found)) {
        return *failure;
    }
    const Device& device = std::get<Device>(found);
    const auto opened = openSession(device);
    if (const Failure* failure = std::get_if<Failure>(&opened)) {
        return *failure;
    }
    const Session& session = std::get<Session>(opened);
    std::vector<BuiltProgram> programs;
    for (const ProgramSource& source : plan.programs) {
        auto built = buildProgram(session, device, source);
        if (const Failure* failure = std::get_if<Failure>(&built)) {
            return *failure;
        }
        programs.push_back(std::move(std::get<BuiltProgram>(built)));
    }
    // Read after the kernels are built, when the compiler is loaded.
    const auto environment = readEnvironment(device);
    if (const Failure* failure = std::get_if<Failure>(&environment)) {
        return *failure;
    }

    const fs::path newOutput = temporaryFor(call.output);
    const fs::path newRecord = temporaryFor(call.record());
    if (auto failure = writeResults(newOutput, session, programs, plan.steps)) {
        return failure;
    }
    const std::string record =
        recordJson(std::get<Environment>(environment), Settings{*seed, *count, *maxSize},
                   joinedBuildOptions(programs), plan.roundingMode, plan.subnormalMode);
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
        std::cerr << "usage: opencl-adapter <operation> --seed <seed> --count <count> "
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
