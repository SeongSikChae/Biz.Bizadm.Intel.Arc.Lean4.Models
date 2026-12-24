// OpenCL adapter: <exe> f32-add --seed S --count N --max-size M <input-file> <output-file>
//
// Each input line holds two f32 tensors of one shape; each output line holds their sum as computed
// by the A770. A successful run also writes <output-file>.run.json. A failed run whose arguments
// have the expected shape leaves neither file.

#define CL_TARGET_OPENCL_VERSION 300
#include <CL/cl.h>

#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#include <psapi.h>

#include <charconv>
#include <cstddef>
#include <cstdint>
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

// ---- Input ----------------------------------------------------------------------------------

struct Operand {
    std::vector<std::string> shape;
    std::vector<cl_uint> words;
};

struct Case {
    std::vector<std::string> shape;
    std::vector<cl_uint> left;
    std::vector<cl_uint> right;
};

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

std::optional<cl_uint> hexDigit(char digit) {
    if (digit >= '0' && digit <= '9') {
        return static_cast<cl_uint>(digit - '0');
    }
    if (digit >= 'a' && digit <= 'f') {
        return static_cast<cl_uint>(digit - 'a' + 10);
    }
    return std::nullopt;
}

constexpr std::size_t DigitsPerWord = 8;

// `32<shape>:<words>`, eight lower-case hexadecimal digits for every element.
std::optional<Operand> parseOperand(std::string_view text) {
    const std::size_t colon = text.find(':');
    if (colon == std::string_view::npos || !text.starts_with("32")) {
        return std::nullopt;
    }
    auto shape = parseShape(text.substr(2, colon - 2));
    if (!shape) {
        return std::nullopt;
    }
    const std::string_view body = text.substr(colon + 1);
    const auto count = elementCount(*shape, body.size() / DigitsPerWord);
    if (!count || body.size() != *count * DigitsPerWord) {
        return std::nullopt;
    }
    std::vector<cl_uint> words(*count);
    for (std::size_t i = 0; i < *count; ++i) {
        cl_uint word = 0;
        for (std::size_t j = 0; j < DigitsPerWord; ++j) {
            const auto digit = hexDigit(body[i * DigitsPerWord + j]);
            if (!digit) {
                return std::nullopt;
            }
            word = (word << 4) | *digit;
        }
        words[i] = word;
    }
    return Operand{std::move(*shape), std::move(words)};
}

// Two operands of the same shape, separated by one space.
std::optional<Case> parseCase(std::string_view line) {
    const std::size_t space = line.find(' ');
    if (space == std::string_view::npos) {
        return std::nullopt;
    }
    auto left = parseOperand(line.substr(0, space));
    auto right = parseOperand(line.substr(space + 1));
    if (!left || !right || left->shape != right->shape) {
        return std::nullopt;
    }
    return Case{std::move(left->shape), std::move(left->words), std::move(right->words)};
}

// Lines end with LF or CRLF; the last one may have no line end.
Result<std::vector<Case>> parseCases(std::string_view text) {
    std::vector<Case> cases;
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
        auto parsed = parseCase(line);
        if (!parsed) {
            return Failure{"input line " + std::to_string(cases.size() + 1) + " cannot be read"};
        }
        cases.push_back(std::move(*parsed));
    }
    return cases;
}

// ---- Device ---------------------------------------------------------------------------------

constexpr std::string_view DeviceNamePart = "A770";
constexpr const char* BuildOptions = "";
constexpr const char* KernelSource = R"(
__kernel void f32_add(__global const uint* a, __global const uint* b, __global uint* out) {
    const size_t i = get_global_id(0);
    out[i] = as_uint(as_float(a[i]) + as_float(b[i]));
}
)";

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

// The built addition kernel together with the objects it lives in.
struct Adder {
    Context context;
    Queue queue;
    Program program;
    Kernel kernel;
};

Result<Adder> buildAdder(const Device& device) {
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
    const char* source = KernelSource;
    Program program(clCreateProgramWithSource(context.get(), 1, &source, nullptr, &code));
    if (code != CL_SUCCESS) {
        return openClFailure("clCreateProgramWithSource", code);
    }
    code = clBuildProgram(program.get(), 1, &device.id, BuildOptions, nullptr, nullptr);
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
    Kernel kernel(clCreateKernel(program.get(), "f32_add", &code));
    if (code != CL_SUCCESS) {
        return openClFailure("clCreateKernel", code);
    }
    return Adder{std::move(context), std::move(queue), std::move(program), std::move(kernel)};
}

Result<std::vector<cl_uint>> addOnDevice(const Adder& adder, const Case& operands) {
    const std::size_t count = operands.left.size();
    std::vector<cl_uint> sum(count);
    // OpenCL has no empty buffers.
    if (count == 0) {
        return sum;
    }
    const std::size_t bytes = count * sizeof(cl_uint);
    cl_int code = CL_SUCCESS;
    const Buffer left(
        clCreateBuffer(adder.context.get(), CL_MEM_READ_ONLY, bytes, nullptr, &code));
    if (code != CL_SUCCESS) {
        return openClFailure("clCreateBuffer", code);
    }
    const Buffer right(
        clCreateBuffer(adder.context.get(), CL_MEM_READ_ONLY, bytes, nullptr, &code));
    if (code != CL_SUCCESS) {
        return openClFailure("clCreateBuffer", code);
    }
    const Buffer out(
        clCreateBuffer(adder.context.get(), CL_MEM_WRITE_ONLY, bytes, nullptr, &code));
    if (code != CL_SUCCESS) {
        return openClFailure("clCreateBuffer", code);
    }
    code = clEnqueueWriteBuffer(adder.queue.get(), left.get(), CL_TRUE, 0, bytes,
                                operands.left.data(), 0, nullptr, nullptr);
    if (code != CL_SUCCESS) {
        return openClFailure("clEnqueueWriteBuffer", code);
    }
    code = clEnqueueWriteBuffer(adder.queue.get(), right.get(), CL_TRUE, 0, bytes,
                                operands.right.data(), 0, nullptr, nullptr);
    if (code != CL_SUCCESS) {
        return openClFailure("clEnqueueWriteBuffer", code);
    }
    const cl_mem arguments[] = {left.get(), right.get(), out.get()};
    for (cl_uint i = 0; i < 3; ++i) {
        code = clSetKernelArg(adder.kernel.get(), i, sizeof(cl_mem), &arguments[i]);
        if (code != CL_SUCCESS) {
            return openClFailure("clSetKernelArg", code);
        }
    }
    code = clEnqueueNDRangeKernel(adder.queue.get(), adder.kernel.get(), 1, nullptr, &count,
                                  nullptr, 0, nullptr, nullptr);
    if (code != CL_SUCCESS) {
        return openClFailure("clEnqueueNDRangeKernel", code);
    }
    code = clEnqueueReadBuffer(adder.queue.get(), out.get(), CL_TRUE, 0, bytes, sum.data(), 0,
                               nullptr, nullptr);
    if (code != CL_SUCCESS) {
        return openClFailure("clEnqueueReadBuffer", code);
    }
    code = clFinish(adder.queue.get());
    if (code != CL_SUCCESS) {
        return openClFailure("clFinish", code);
    }
    return sum;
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

std::string recordJson(const Environment& environment, const Settings& settings) {
    return "{\n  \"device\": " + jsonString(environment.device) +
           ",\n  \"driver\": " + jsonString(environment.driver) +
           ",\n  \"compilers\": [\n    {\"role\": \"host\", \"name\": \"MSVC\", \"version\": " +
           jsonString(hostCompilerVersion()) +
           "},\n    {\"role\": \"kernel\", \"name\": \"IGC\", \"version\": " +
           jsonString(environment.kernelCompiler) +
           "}\n  ],\n  \"libraries\": [\n    {\"name\": " + jsonString(environment.platformName) +
           ", \"version\": " + jsonString(environment.platformVersion) +
           "}\n  ],\n  \"buildOptions\": " + jsonString(BuildOptions) +
           ",\n  \"roundingMode\": \"nearest-even\",\n  \"subnormalMode\": \"preserve\"" +
           ",\n  \"seed\": " + settings.seed + ",\n  \"count\": " + settings.count +
           ",\n  \"maxSize\": " + settings.maxSize + "\n}\n";
}

// ---- Output ---------------------------------------------------------------------------------

void appendTensor(std::string& text, const std::vector<std::string>& shape,
                  const std::vector<cl_uint>& words) {
    constexpr std::string_view hex = "0123456789abcdef";
    text += "32[";
    for (std::size_t i = 0; i < shape.size(); ++i) {
        if (i != 0) {
            text += ',';
        }
        text += shape[i];
    }
    text += "]:";
    for (const cl_uint word : words) {
        for (int shift = 28; shift >= 0; shift -= 4) {
            text += hex[(word >> shift) & 15];
        }
    }
    text += '\n';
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

std::optional<Failure> writeFile(const fs::path& path, std::string_view text) {
    std::ofstream stream(path, std::ios::binary | std::ios::trunc);
    stream.write(text.data(), static_cast<std::streamsize>(text.size()));
    stream.close();
    if (!stream) {
        return Failure{"cannot write the output file or run record"};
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

// ---- Run ------------------------------------------------------------------------------------

Result<std::vector<Case>> readCases(const fs::path& path) {
    const auto text = readFile(path);
    if (const Failure* failure = std::get_if<Failure>(&text)) {
        return *failure;
    }
    return parseCases(std::get<std::string>(text));
}

std::optional<Failure> run(const Invocation& call) {
    if (call.operation != L"f32-add") {
        return Failure{"unknown operation; only f32-add is supported"};
    }
    const auto seed = canonicalDecimal(call.seed);
    const auto count = canonicalDecimal(call.count);
    const auto maxSize = canonicalDecimal(call.maxSize);
    if (!seed || !count || !maxSize) {
        return Failure{"--seed, --count and --max-size take non-negative decimal numbers"};
    }

    const auto read = readCases(call.input);
    if (const Failure* failure = std::get_if<Failure>(&read)) {
        return *failure;
    }
    const auto& cases = std::get<std::vector<Case>>(read);
    if (std::to_string(cases.size()) != *count) {
        return Failure{"the input has " + std::to_string(cases.size()) + " lines, --count is " +
                       *count};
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
    const auto built = buildAdder(device);
    if (const Failure* failure = std::get_if<Failure>(&built)) {
        return *failure;
    }
    const Adder& adder = std::get<Adder>(built);
    // Read after the kernel is built, when the compiler is loaded.
    const auto environment = readEnvironment(device);
    if (const Failure* failure = std::get_if<Failure>(&environment)) {
        return *failure;
    }

    std::string output;
    for (const Case& operands : cases) {
        const auto sum = addOnDevice(adder, operands);
        if (const Failure* failure = std::get_if<Failure>(&sum)) {
            return *failure;
        }
        appendTensor(output, operands.shape, std::get<std::vector<cl_uint>>(sum));
    }

    const std::string record = recordJson(std::get<Environment>(environment),
                                          Settings{*seed, *count, *maxSize});
    const fs::path newOutput = temporaryFor(call.output);
    const fs::path newRecord = temporaryFor(call.record());
    if (auto failure = writeFile(newOutput, output)) {
        return failure;
    }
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
