// Vulkan adapter: <exe> <operation> --seed S --count N --max-size M <input-file> <output-file>
//
// convert: each input line holds the name of a conversion case and one tensor; each output line
// holds the converted tensor.
//
// Every output element is computed by the A770 in a SPIR-V compute shader. A successful run also
// writes <output-file>.run.json. A failed run whose arguments have the expected shape leaves
// neither file.

#define VK_NO_PROTOTYPES
#include <vulkan/vulkan.h>

#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>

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

#include "shader.h"

namespace {

namespace fs = std::filesystem;

struct Failure {
    std::string reason;
};

template <class Value>
using Result = std::variant<Value, Failure>;

Failure callFailure(std::string_view call, VkResult code) {
    return Failure{std::string(call) + " failed with VkResult " +
                   std::to_string(static_cast<int>(code))};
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

struct Conversion {
    std::string_view name;
    spirv::ShaderSpec shader;
};

using enum spirv::NumberType;
using enum spirv::Operation;
using enum spirv::RoundingMode;
using enum spirv::DenormMode;

// Every conversion case that this adapter runs: the instruction of its shader, the source and
// target types, the rounding execution mode, the denormal execution mode with its width and whether
// the sum has an empty FPFastMathMode.
constexpr std::array<Conversion, 22> Cases{{
    {"f32-f16", {FConvert, F32, F16}},
    {"f32-f16-rte", {FConvert, F32, F16, RoundingModeRTE}},
    {"f32-f16-rtz", {FConvert, F32, F16, RoundingModeRTZ}},
    {"f32-f16-preserve", {FConvert, F32, F16, {}, {{DenormPreserve, 16}}}},
    {"f32-f16-flush", {FConvert, F32, F16, {}, {{DenormFlushToZero, 16}}}},
    {"f16-f32", {FConvert, F16, F32}},
    {"f16-f32-preserve", {FConvert, F16, F32, {}, {{DenormPreserve, 16}}}},
    {"f16-f32-flush", {FConvert, F16, F32, {}, {{DenormFlushToZero, 16}}}},
    {"f32-bf16", {FConvert, F32, Bf16}},
    {"f32-bf16-rtz", {FConvert, F32, Bf16, RoundingModeRTZ}},
    {"f32-bf16-flush", {FConvert, F32, Bf16, {}, {{DenormFlushToZero, 16}}}},
    {"bf16-f32", {FConvert, Bf16, F32}},
    {"f32-quantize", {QuantizeToF16, F32, F32}},
    {"f32-quantize-rtz", {QuantizeToF16, F32, F32, RoundingModeRTZ}},
    {"f32-add-zero", {AddZero, F32, F32}},
    {"f32-add-zero-preserve", {AddZero, F32, F32, {}, {{DenormPreserve, 32}}}},
    {"f32-add-zero-flush", {AddZero, F32, F32, {}, {{DenormFlushToZero, 32}}}},
    {"f32-add-zero-exact", {AddZero, F32, F32, {}, {}, true}},
    {"f16-add-zero", {AddZero, F16, F16}},
    {"f16-add-zero-preserve", {AddZero, F16, F16, {}, {{DenormPreserve, 16}}}},
    {"f16-add-zero-flush", {AddZero, F16, F16, {}, {{DenormFlushToZero, 16}}}},
    {"f16-add-zero-exact", {AddZero, F16, F16, {}, {}, true}},
}};

constexpr std::size_t bytesOf(spirv::NumberType type) { return type == F32 ? 4 : 2; }

// What one input line asks of the device. `conversion` is an index into Cases.
struct Step {
    std::size_t conversion;
    Tensor input;
};

// The work of one run, and what its record says about the settings of the arithmetic.
struct Plan {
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
Result<Step> parseConversion(std::string_view line) {
    const std::size_t space = line.find(' ');
    if (space == std::string_view::npos) {
        return Failure{"cannot be read"};
    }
    const std::string_view name = line.substr(0, space);
    const auto found = std::find_if(Cases.begin(), Cases.end(), [name](const Conversion& entry) {
        return entry.name == name;
    });
    if (found == Cases.end()) {
        return Failure{"names no conversion case of this adapter"};
    }
    auto elements = parseTensor(line.substr(space + 1), bytesOf(found->shader.source));
    if (!elements) {
        return Failure{"cannot be read"};
    }
    return Step{static_cast<std::size_t>(found - Cases.begin()), std::move(*elements)};
}

Result<Plan> planConversion(std::string_view text) {
    auto steps = parseSteps(text, parseConversion);
    if (const Failure* failure = std::get_if<Failure>(&steps)) {
        return *failure;
    }
    // One run holds cases with different execution modes.
    return Plan{std::move(std::get<std::vector<Step>>(steps)), "unspecified", "unspecified"};
}

// ---- Vulkan objects -------------------------------------------------------------------------

#define INSTANCE_FUNCTIONS(apply)               \
    apply(vkDestroyInstance)                    \
    apply(vkEnumeratePhysicalDevices)           \
    apply(vkGetPhysicalDeviceProperties2)       \
    apply(vkGetPhysicalDeviceFeatures2)         \
    apply(vkGetPhysicalDeviceQueueFamilyProperties) \
    apply(vkGetPhysicalDeviceMemoryProperties)  \
    apply(vkCreateDevice)                       \
    apply(vkGetDeviceProcAddr)

#define DEVICE_FUNCTIONS(apply)        \
    apply(vkDestroyDevice)             \
    apply(vkGetDeviceQueue)            \
    apply(vkCreateBuffer)              \
    apply(vkDestroyBuffer)             \
    apply(vkGetBufferMemoryRequirements) \
    apply(vkAllocateMemory)            \
    apply(vkFreeMemory)                \
    apply(vkBindBufferMemory)          \
    apply(vkMapMemory)                 \
    apply(vkUnmapMemory)               \
    apply(vkCreateShaderModule)        \
    apply(vkDestroyShaderModule)       \
    apply(vkCreateDescriptorSetLayout) \
    apply(vkDestroyDescriptorSetLayout) \
    apply(vkCreatePipelineLayout)      \
    apply(vkDestroyPipelineLayout)     \
    apply(vkCreateComputePipelines)    \
    apply(vkDestroyPipeline)           \
    apply(vkCreateDescriptorPool)      \
    apply(vkDestroyDescriptorPool)     \
    apply(vkAllocateDescriptorSets)    \
    apply(vkUpdateDescriptorSets)      \
    apply(vkCreateCommandPool)         \
    apply(vkDestroyCommandPool)        \
    apply(vkResetCommandPool)          \
    apply(vkAllocateCommandBuffers)    \
    apply(vkBeginCommandBuffer)        \
    apply(vkCmdBindPipeline)           \
    apply(vkCmdBindDescriptorSets)     \
    apply(vkCmdDispatch)               \
    apply(vkCmdPipelineBarrier)        \
    apply(vkEndCommandBuffer)          \
    apply(vkCreateFence)               \
    apply(vkDestroyFence)              \
    apply(vkResetFences)               \
    apply(vkWaitForFences)             \
    apply(vkQueueSubmit)

#define DECLARE_FUNCTION(name) PFN_##name name = nullptr;

struct InstanceFunctions {
    INSTANCE_FUNCTIONS(DECLARE_FUNCTION)
};

struct DeviceFunctions {
    DEVICE_FUNCTIONS(DECLARE_FUNCTION)
};

struct LibraryCloser {
    void operator()(HMODULE library) const noexcept { FreeLibrary(library); }
};

using Library = std::unique_ptr<std::remove_pointer_t<HMODULE>, LibraryCloser>;

struct InstanceCloser {
    PFN_vkDestroyInstance destroy = nullptr;
    void operator()(VkInstance instance) const noexcept { destroy(instance, nullptr); }
};

using Instance = std::unique_ptr<std::remove_pointer_t<VkInstance>, InstanceCloser>;

struct DeviceCloser {
    PFN_vkDestroyDevice destroy = nullptr;
    void operator()(VkDevice device) const noexcept { destroy(device, nullptr); }
};

using Device = std::unique_ptr<std::remove_pointer_t<VkDevice>, DeviceCloser>;

// An object of a device, destroyed with the function that belongs to it.
template <class Handle>
class Owned {
public:
    using Destroy = void(VKAPI_PTR*)(VkDevice, Handle, const VkAllocationCallbacks*);

    Owned() = default;
    Owned(VkDevice device, Handle handle, Destroy destroy)
        : device_(device), handle_(handle), destroy_(destroy) {}
    Owned(Owned&& other) noexcept
        : device_(other.device_),
          handle_(std::exchange(other.handle_, Handle{})),
          destroy_(other.destroy_) {}
    Owned& operator=(Owned&& other) noexcept {
        std::swap(device_, other.device_);
        std::swap(handle_, other.handle_);
        std::swap(destroy_, other.destroy_);
        return *this;
    }
    Owned(const Owned&) = delete;
    Owned& operator=(const Owned&) = delete;
    ~Owned() {
        if (handle_ != Handle{}) {
            destroy_(device_, handle_, nullptr);
        }
    }

    Handle get() const { return handle_; }

private:
    VkDevice device_ = VK_NULL_HANDLE;
    Handle handle_{};
    Destroy destroy_ = nullptr;
};

// ---- Device ---------------------------------------------------------------------------------

constexpr std::string_view DeviceNamePart = "A770";
constexpr std::uint32_t IntelVendorId = 0x8086;

// What the run record says about the device, its driver and the Vulkan loader.
struct Environment {
    std::string device;
    std::string driver;
    std::string driverName;
    std::string loader;
};

// One logical device of the A770 with one compute queue, and the objects that every line shares.
// The members are destroyed in the reverse of their order.
struct Session {
    Library library;
    Instance instance;
    InstanceFunctions instanceFunctions;
    VkPhysicalDevice physicalDevice = VK_NULL_HANDLE;
    VkPhysicalDeviceMemoryProperties memory{};
    VkPhysicalDeviceLimits limits{};
    Environment environment;
    Device device;
    DeviceFunctions vk;
    VkQueue queue = VK_NULL_HANDLE;
    Owned<VkDescriptorSetLayout> setLayout;
    Owned<VkPipelineLayout> pipelineLayout;
    Owned<VkDescriptorPool> descriptorPool;
    VkDescriptorSet descriptorSet = VK_NULL_HANDLE;
    Owned<VkCommandPool> commandPool;
    VkCommandBuffer commands = VK_NULL_HANDLE;
    Owned<VkFence> fence;
    // Built when a case is first used; the index is that of Cases.
    std::array<std::optional<Owned<VkPipeline>>, Cases.size()> pipelines;
};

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

std::optional<std::string> moduleVersion(HMODULE module) {
    std::wstring path(32768, L'\0');
    const DWORD length = GetModuleFileNameW(module, path.data(), static_cast<DWORD>(path.size()));
    if (length == 0 || length >= path.size()) {
        return std::nullopt;
    }
    return fileVersion(path.c_str());
}

// Loads the Vulkan loader of the system and creates a Vulkan 1.4 instance.
std::optional<Failure> createInstance(Session& session) {
    // No implicit layer, such as a game overlay, stands between the adapter and the driver.
    if (!SetEnvironmentVariableW(L"VK_LOADER_LAYERS_DISABLE", L"~implicit~")) {
        return Failure{"cannot set VK_LOADER_LAYERS_DISABLE"};
    }
    session.library.reset(
        LoadLibraryExW(L"vulkan-1.dll", nullptr, LOAD_LIBRARY_SEARCH_SYSTEM32));
    if (!session.library) {
        return Failure{"cannot load vulkan-1.dll"};
    }
    auto version = moduleVersion(session.library.get());
    if (!version) {
        return Failure{"cannot read the version of the loaded vulkan-1.dll"};
    }
    session.environment.loader = std::move(*version);
    const auto procedure = reinterpret_cast<PFN_vkGetInstanceProcAddr>(
        reinterpret_cast<void*>(GetProcAddress(session.library.get(), "vkGetInstanceProcAddr")));
    if (!procedure) {
        return Failure{"vulkan-1.dll has no vkGetInstanceProcAddr"};
    }
    const auto create = reinterpret_cast<PFN_vkCreateInstance>(
        procedure(VK_NULL_HANDLE, "vkCreateInstance"));
    if (!create) {
        return Failure{"cannot find vkCreateInstance"};
    }
    VkApplicationInfo application{VK_STRUCTURE_TYPE_APPLICATION_INFO};
    application.apiVersion = VK_API_VERSION_1_4;
    VkInstanceCreateInfo info{VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO};
    info.pApplicationInfo = &application;
    VkInstance instance = VK_NULL_HANDLE;
    const VkResult code = create(&info, nullptr, &instance);
    if (code != VK_SUCCESS) {
        return callFailure("vkCreateInstance", code);
    }
    const auto destroy = reinterpret_cast<PFN_vkDestroyInstance>(
        procedure(instance, "vkDestroyInstance"));
    if (!destroy) {
        return Failure{"cannot find vkDestroyInstance"};
    }
    session.instance = Instance(instance, InstanceCloser{destroy});
#define LOAD_FUNCTION(name)                                                                \
    session.instanceFunctions.name = reinterpret_cast<PFN_##name>(procedure(instance, #name)); \
    if (!session.instanceFunctions.name) {                                                 \
        return Failure{"cannot find " #name};                                              \
    }
    INSTANCE_FUNCTIONS(LOAD_FUNCTION)
#undef LOAD_FUNCTION
    return std::nullopt;
}

// Picks the A770 and reads its name, driver and limits.
std::optional<Failure> findDevice(Session& session) {
    const InstanceFunctions& vk = session.instanceFunctions;
    std::uint32_t count = 0;
    VkResult code = vk.vkEnumeratePhysicalDevices(session.instance.get(), &count, nullptr);
    if (code != VK_SUCCESS) {
        return callFailure("vkEnumeratePhysicalDevices", code);
    }
    std::vector<VkPhysicalDevice> devices(count);
    code = vk.vkEnumeratePhysicalDevices(session.instance.get(), &count, devices.data());
    if (code != VK_SUCCESS) {
        return callFailure("vkEnumeratePhysicalDevices", code);
    }
    for (const VkPhysicalDevice device : devices) {
        VkPhysicalDeviceVulkan12Properties vulkan12{
            VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_2_PROPERTIES};
        VkPhysicalDeviceProperties2 properties{VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2,
                                               &vulkan12};
        vk.vkGetPhysicalDeviceProperties2(device, &properties);
        const VkPhysicalDeviceProperties& basic = properties.properties;
        if (basic.vendorID != IntelVendorId ||
            basic.deviceType != VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU ||
            std::string_view(basic.deviceName).find(DeviceNamePart) == std::string_view::npos) {
            continue;
        }
        if (basic.apiVersion < VK_API_VERSION_1_4) {
            return Failure{"the A770 does not support Vulkan 1.4"};
        }
        session.physicalDevice = device;
        session.limits = basic.limits;
        session.environment.device = basic.deviceName;
        session.environment.driver = vulkan12.driverInfo;
        session.environment.driverName = vulkan12.driverName;
        vk.vkGetPhysicalDeviceMemoryProperties(device, &session.memory);
        return std::nullopt;
    }
    return Failure{"no Intel discrete Vulkan device whose name contains A770"};
}

// A rounding mode is declared for every width of spirv::FloatWidths, here 16 and 32.
bool supportsRounding(const VkPhysicalDeviceVulkan12Properties& properties,
                      spirv::RoundingMode mode) {
    switch (mode) {
        case RoundingModeRTE:
            return properties.shaderRoundingModeRTEFloat16 &&
                   properties.shaderRoundingModeRTEFloat32;
        case RoundingModeRTZ:
            return properties.shaderRoundingModeRTZFloat16 &&
                   properties.shaderRoundingModeRTZFloat32;
    }
    return false;
}

bool supportsDenorm(const VkPhysicalDeviceVulkan12Properties& properties,
                    const spirv::DenormControl& control) {
    const bool narrow = control.width == 16;
    switch (control.mode) {
        case DenormPreserve:
            return narrow ? properties.shaderDenormPreserveFloat16
                          : properties.shaderDenormPreserveFloat32;
        case DenormFlushToZero:
            return narrow ? properties.shaderDenormFlushToZeroFloat16
                          : properties.shaderDenormFlushToZeroFloat32;
    }
    return false;
}

// The float control properties that the shaders of Cases need.
std::optional<Failure> checkFloatControls(const Session& session) {
    VkPhysicalDeviceVulkan12Properties supported{
        VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_2_PROPERTIES};
    VkPhysicalDeviceProperties2 properties{VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2,
                                           &supported};
    session.instanceFunctions.vkGetPhysicalDeviceProperties2(session.physicalDevice, &properties);

    if (!supported.shaderSignedZeroInfNanPreserveFloat16 ||
        !supported.shaderSignedZeroInfNanPreserveFloat32) {
        return Failure{"the A770 does not support SignedZeroInfNanPreserve for 16 and 32 bits"};
    }
    // A denormal mode is declared for one width and leaves the other one unset.
    if (supported.denormBehaviorIndependence != VK_SHADER_FLOAT_CONTROLS_INDEPENDENCE_ALL) {
        return Failure{"the A770 does not set the denormal behavior of each width independently"};
    }
    for (const Conversion& entry : Cases) {
        const spirv::ShaderSpec& shader = entry.shader;
        if ((shader.rounding && !supportsRounding(supported, *shader.rounding)) ||
            (shader.denorm && !supportsDenorm(supported, *shader.denorm))) {
            return Failure{"the A770 does not support the float control mode of case " +
                           std::string(entry.name)};
        }
    }
    return std::nullopt;
}

struct FeatureChain {
    VkPhysicalDeviceShaderFloatControls2Features floatControls2{
        VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SHADER_FLOAT_CONTROLS_2_FEATURES};
    VkPhysicalDeviceShaderBfloat16FeaturesKHR bfloat16{
        VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SHADER_BFLOAT16_FEATURES_KHR, &floatControls2};
    VkPhysicalDeviceVulkan12Features vulkan12{
        VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_2_FEATURES, &bfloat16};
    VkPhysicalDeviceVulkan11Features vulkan11{
        VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_1_FEATURES, &vulkan12};
    VkPhysicalDeviceFeatures2 features{VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2, &vulkan11};

    FeatureChain() = default;
    // The chain points into itself.
    FeatureChain(const FeatureChain&) = delete;
    FeatureChain& operator=(const FeatureChain&) = delete;
};

// Creates the logical device with the features that the shaders use and no others.
std::optional<Failure> createDevice(Session& session) {
    const InstanceFunctions& vk = session.instanceFunctions;

    FeatureChain supported;
    vk.vkGetPhysicalDeviceFeatures2(session.physicalDevice, &supported.features);
    FeatureChain enabled;
    struct Feature {
        const char* name;
        VkBool32 supported;
        VkBool32& enabled;
    };
    for (const Feature& feature : {
             Feature{"storageBuffer16BitAccess", supported.vulkan11.storageBuffer16BitAccess,
                     enabled.vulkan11.storageBuffer16BitAccess},
             Feature{"shaderFloat16", supported.vulkan12.shaderFloat16,
                     enabled.vulkan12.shaderFloat16},
             Feature{"shaderBFloat16Type", supported.bfloat16.shaderBFloat16Type,
                     enabled.bfloat16.shaderBFloat16Type},
             Feature{"shaderFloatControls2", supported.floatControls2.shaderFloatControls2,
                     enabled.floatControls2.shaderFloatControls2}}) {
        if (!feature.supported) {
            return Failure{std::string("the A770 does not support the feature ") + feature.name};
        }
        feature.enabled = VK_TRUE;
    }

    std::uint32_t count = 0;
    vk.vkGetPhysicalDeviceQueueFamilyProperties(session.physicalDevice, &count, nullptr);
    std::vector<VkQueueFamilyProperties> families(count);
    vk.vkGetPhysicalDeviceQueueFamilyProperties(session.physicalDevice, &count, families.data());
    const auto family = std::find_if(families.begin(), families.end(), [](const auto& entry) {
        return (entry.queueFlags & VK_QUEUE_COMPUTE_BIT) != 0;
    });
    if (family == families.end()) {
        return Failure{"the A770 has no compute queue"};
    }
    const auto familyIndex = static_cast<std::uint32_t>(family - families.begin());

    const float priority = 1.0f;
    VkDeviceQueueCreateInfo queueInfo{VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO};
    queueInfo.queueFamilyIndex = familyIndex;
    queueInfo.queueCount = 1;
    queueInfo.pQueuePriorities = &priority;
    const char* extensions[] = {VK_KHR_SHADER_BFLOAT16_EXTENSION_NAME};
    VkDeviceCreateInfo info{VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO};
    info.pNext = &enabled.features;
    info.queueCreateInfoCount = 1;
    info.pQueueCreateInfos = &queueInfo;
    info.enabledExtensionCount = 1;
    info.ppEnabledExtensionNames = extensions;
    VkDevice device = VK_NULL_HANDLE;
    const VkResult code = vk.vkCreateDevice(session.physicalDevice, &info, nullptr, &device);
    if (code != VK_SUCCESS) {
        return callFailure("vkCreateDevice", code);
    }
    const auto destroy = reinterpret_cast<PFN_vkDestroyDevice>(
        vk.vkGetDeviceProcAddr(device, "vkDestroyDevice"));
    if (!destroy) {
        return Failure{"cannot find vkDestroyDevice"};
    }
    session.device = Device(device, DeviceCloser{destroy});
#define LOAD_FUNCTION(name)                                                               \
    session.vk.name = reinterpret_cast<PFN_##name>(vk.vkGetDeviceProcAddr(device, #name)); \
    if (!session.vk.name) {                                                               \
        return Failure{"cannot find " #name};                                             \
    }
    DEVICE_FUNCTIONS(LOAD_FUNCTION)
#undef LOAD_FUNCTION
    session.vk.vkGetDeviceQueue(device, familyIndex, 0, &session.queue);

    // The command pool, one command buffer and one fence serve every line in turn.
    VkCommandPoolCreateInfo poolInfo{VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO};
    poolInfo.queueFamilyIndex = familyIndex;
    VkCommandPool commandPool = VK_NULL_HANDLE;
    VkResult result = session.vk.vkCreateCommandPool(device, &poolInfo, nullptr, &commandPool);
    if (result != VK_SUCCESS) {
        return callFailure("vkCreateCommandPool", result);
    }
    session.commandPool = {device, commandPool, session.vk.vkDestroyCommandPool};
    VkCommandBufferAllocateInfo allocation{VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO};
    allocation.commandPool = commandPool;
    allocation.level = VK_COMMAND_BUFFER_LEVEL_PRIMARY;
    allocation.commandBufferCount = 1;
    result = session.vk.vkAllocateCommandBuffers(device, &allocation, &session.commands);
    if (result != VK_SUCCESS) {
        return callFailure("vkAllocateCommandBuffers", result);
    }
    VkFenceCreateInfo fenceInfo{VK_STRUCTURE_TYPE_FENCE_CREATE_INFO};
    VkFence fence = VK_NULL_HANDLE;
    result = session.vk.vkCreateFence(device, &fenceInfo, nullptr, &fence);
    if (result != VK_SUCCESS) {
        return callFailure("vkCreateFence", result);
    }
    session.fence = {device, fence, session.vk.vkDestroyFence};
    return std::nullopt;
}

// Every shader has the same bindings: the source buffer and the result buffer.
std::optional<Failure> createLayouts(Session& session) {
    const VkDevice device = session.device.get();
    std::array<VkDescriptorSetLayoutBinding, 2> bindings{};
    for (std::uint32_t i = 0; i < bindings.size(); ++i) {
        bindings[i].binding = i;
        bindings[i].descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
        bindings[i].descriptorCount = 1;
        bindings[i].stageFlags = VK_SHADER_STAGE_COMPUTE_BIT;
    }
    VkDescriptorSetLayoutCreateInfo setInfo{VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO};
    setInfo.bindingCount = static_cast<std::uint32_t>(bindings.size());
    setInfo.pBindings = bindings.data();
    VkDescriptorSetLayout setLayout = VK_NULL_HANDLE;
    VkResult code = session.vk.vkCreateDescriptorSetLayout(device, &setInfo, nullptr, &setLayout);
    if (code != VK_SUCCESS) {
        return callFailure("vkCreateDescriptorSetLayout", code);
    }
    session.setLayout = {device, setLayout, session.vk.vkDestroyDescriptorSetLayout};

    VkPipelineLayoutCreateInfo layoutInfo{VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO};
    layoutInfo.setLayoutCount = 1;
    layoutInfo.pSetLayouts = &setLayout;
    VkPipelineLayout pipelineLayout = VK_NULL_HANDLE;
    code = session.vk.vkCreatePipelineLayout(device, &layoutInfo, nullptr, &pipelineLayout);
    if (code != VK_SUCCESS) {
        return callFailure("vkCreatePipelineLayout", code);
    }
    session.pipelineLayout = {device, pipelineLayout, session.vk.vkDestroyPipelineLayout};

    const VkDescriptorPoolSize size{VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 2};
    VkDescriptorPoolCreateInfo poolInfo{VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO};
    poolInfo.maxSets = 1;
    poolInfo.poolSizeCount = 1;
    poolInfo.pPoolSizes = &size;
    VkDescriptorPool pool = VK_NULL_HANDLE;
    code = session.vk.vkCreateDescriptorPool(device, &poolInfo, nullptr, &pool);
    if (code != VK_SUCCESS) {
        return callFailure("vkCreateDescriptorPool", code);
    }
    session.descriptorPool = {device, pool, session.vk.vkDestroyDescriptorPool};
    VkDescriptorSetAllocateInfo allocation{VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO};
    allocation.descriptorPool = pool;
    allocation.descriptorSetCount = 1;
    allocation.pSetLayouts = &setLayout;
    code = session.vk.vkAllocateDescriptorSets(device, &allocation, &session.descriptorSet);
    if (code != VK_SUCCESS) {
        return callFailure("vkAllocateDescriptorSets", code);
    }
    return std::nullopt;
}

std::optional<Failure> openSession(Session& session) {
    if (auto failure = createInstance(session)) {
        return failure;
    }
    if (auto failure = findDevice(session)) {
        return failure;
    }
    if (auto failure = checkFloatControls(session)) {
        return failure;
    }
    if (auto failure = createDevice(session)) {
        return failure;
    }
    return createLayouts(session);
}

// ---- Conversion -----------------------------------------------------------------------------

Result<VkPipeline> pipelineFor(Session& session, std::size_t index) {
    if (session.pipelines[index]) {
        return session.pipelines[index]->get();
    }
    const VkDevice device = session.device.get();
    const std::vector<std::uint32_t> code = spirv::assembleShader(Cases[index].shader);
    VkShaderModuleCreateInfo moduleInfo{VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO};
    moduleInfo.codeSize = code.size() * sizeof(std::uint32_t);
    moduleInfo.pCode = code.data();
    VkShaderModule module = VK_NULL_HANDLE;
    VkResult result = session.vk.vkCreateShaderModule(device, &moduleInfo, nullptr, &module);
    if (result != VK_SUCCESS) {
        return callFailure("vkCreateShaderModule", result);
    }
    const Owned<VkShaderModule> owner(device, module, session.vk.vkDestroyShaderModule);

    VkComputePipelineCreateInfo info{VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO};
    info.stage.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO;
    info.stage.stage = VK_SHADER_STAGE_COMPUTE_BIT;
    info.stage.module = module;
    info.stage.pName = "main";
    info.layout = session.pipelineLayout.get();
    VkPipeline pipeline = VK_NULL_HANDLE;
    result = session.vk.vkCreateComputePipelines(device, VK_NULL_HANDLE, 1, &info, nullptr,
                                                 &pipeline);
    if (result != VK_SUCCESS) {
        return callFailure("vkCreateComputePipelines", result);
    }
    session.pipelines[index].emplace(device, pipeline, session.vk.vkDestroyPipeline);
    return pipeline;
}

// A storage buffer in memory that the host can map.
struct Buffer {
    // The buffer is destroyed before its memory is freed.
    Owned<VkDeviceMemory> memory;
    Owned<VkBuffer> buffer;
};

std::optional<std::uint32_t> memoryType(const VkPhysicalDeviceMemoryProperties& memory,
                                        std::uint32_t allowed, VkMemoryPropertyFlags wanted) {
    for (std::uint32_t i = 0; i < memory.memoryTypeCount; ++i) {
        if ((allowed & (1u << i)) != 0 && (memory.memoryTypes[i].propertyFlags & wanted) == wanted) {
            return i;
        }
    }
    return std::nullopt;
}

Result<Buffer> createBuffer(const Session& session, VkDeviceSize size,
                            VkMemoryPropertyFlags preferred) {
    const VkDevice device = session.device.get();
    VkBufferCreateInfo info{VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO};
    info.size = size;
    info.usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;
    info.sharingMode = VK_SHARING_MODE_EXCLUSIVE;
    VkBuffer buffer = VK_NULL_HANDLE;
    VkResult code = session.vk.vkCreateBuffer(device, &info, nullptr, &buffer);
    if (code != VK_SUCCESS) {
        return callFailure("vkCreateBuffer", code);
    }
    Buffer result;
    result.buffer = {device, buffer, session.vk.vkDestroyBuffer};

    VkMemoryRequirements requirements{};
    session.vk.vkGetBufferMemoryRequirements(device, buffer, &requirements);
    constexpr VkMemoryPropertyFlags mappable =
        VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
    auto type = memoryType(session.memory, requirements.memoryTypeBits, mappable | preferred);
    if (!type) {
        type = memoryType(session.memory, requirements.memoryTypeBits, mappable);
    }
    if (!type) {
        return Failure{"the A770 has no host-visible coherent memory for a storage buffer"};
    }
    VkMemoryAllocateInfo allocation{VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO};
    allocation.allocationSize = requirements.size;
    allocation.memoryTypeIndex = *type;
    VkDeviceMemory memory = VK_NULL_HANDLE;
    code = session.vk.vkAllocateMemory(device, &allocation, nullptr, &memory);
    if (code != VK_SUCCESS) {
        return callFailure("vkAllocateMemory", code);
    }
    result.memory = {device, memory, session.vk.vkFreeMemory};
    code = session.vk.vkBindBufferMemory(device, buffer, memory, 0);
    if (code != VK_SUCCESS) {
        return callFailure("vkBindBufferMemory", code);
    }
    return result;
}

// Records the dispatch, submits it and returns when the device has finished it.
std::optional<Failure> dispatch(Session& session, VkPipeline pipeline, std::uint32_t groups) {
    const DeviceFunctions& vk = session.vk;
    const VkDevice device = session.device.get();
    VkResult code = vk.vkResetCommandPool(device, session.commandPool.get(), 0);
    if (code != VK_SUCCESS) {
        return callFailure("vkResetCommandPool", code);
    }
    VkCommandBufferBeginInfo begin{VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
    begin.flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT;
    code = vk.vkBeginCommandBuffer(session.commands, &begin);
    if (code != VK_SUCCESS) {
        return callFailure("vkBeginCommandBuffer", code);
    }
    vk.vkCmdBindPipeline(session.commands, VK_PIPELINE_BIND_POINT_COMPUTE, pipeline);
    vk.vkCmdBindDescriptorSets(session.commands, VK_PIPELINE_BIND_POINT_COMPUTE,
                               session.pipelineLayout.get(), 0, 1, &session.descriptorSet, 0,
                               nullptr);
    vk.vkCmdDispatch(session.commands, groups, 1, 1);
    VkMemoryBarrier barrier{VK_STRUCTURE_TYPE_MEMORY_BARRIER};
    barrier.srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT;
    barrier.dstAccessMask = VK_ACCESS_HOST_READ_BIT;
    vk.vkCmdPipelineBarrier(session.commands, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                            VK_PIPELINE_STAGE_HOST_BIT, 0, 1, &barrier, 0, nullptr, 0, nullptr);
    code = vk.vkEndCommandBuffer(session.commands);
    if (code != VK_SUCCESS) {
        return callFailure("vkEndCommandBuffer", code);
    }

    const VkFence fence = session.fence.get();
    code = vk.vkResetFences(device, 1, &fence);
    if (code != VK_SUCCESS) {
        return callFailure("vkResetFences", code);
    }
    VkSubmitInfo submit{VK_STRUCTURE_TYPE_SUBMIT_INFO};
    submit.commandBufferCount = 1;
    submit.pCommandBuffers = &session.commands;
    code = vk.vkQueueSubmit(session.queue, 1, &submit, fence);
    if (code != VK_SUCCESS) {
        return callFailure("vkQueueSubmit", code);
    }
    code = vk.vkWaitForFences(device, 1, &fence, VK_TRUE, UINT64_MAX);
    if (code != VK_SUCCESS) {
        return callFailure("vkWaitForFences", code);
    }
    return std::nullopt;
}

Result<Tensor> runConversion(Session& session, std::size_t index, const Tensor& input) {
    const std::size_t count = input.count();
    const std::size_t targetBytes = bytesOf(Cases[index].shader.target);
    // Built even for an empty tensor, so that every case of the input is compiled.
    const auto pipeline = pipelineFor(session, index);
    if (const Failure* failure = std::get_if<Failure>(&pipeline)) {
        return *failure;
    }
    std::vector<std::byte> result(count * targetBytes);
    if (count == 0) {
        return Tensor{input.shape, targetBytes, std::move(result)};
    }

    // The shader handles whole workgroups; the elements beyond `count` are zero and not read back.
    const std::size_t groups = (count - 1) / spirv::InvocationsPerGroup + 1;
    const std::size_t padded = groups * spirv::InvocationsPerGroup;
    const VkDeviceSize sourceSize = padded * input.elementBytes;
    const VkDeviceSize targetSize = padded * targetBytes;
    if (groups > session.limits.maxComputeWorkGroupCount[0] ||
        sourceSize > session.limits.maxStorageBufferRange ||
        targetSize > session.limits.maxStorageBufferRange) {
        return Failure{"the tensor has more elements than one dispatch handles"};
    }

    const auto source = createBuffer(session, sourceSize, 0);
    const auto target = createBuffer(session, targetSize, VK_MEMORY_PROPERTY_HOST_CACHED_BIT);
    for (const auto* buffer : {&source, &target}) {
        if (const Failure* failure = std::get_if<Failure>(buffer)) {
            return *failure;
        }
    }
    const Buffer& sourceBuffer = std::get<Buffer>(source);
    const Buffer& targetBuffer = std::get<Buffer>(target);

    const VkDevice device = session.device.get();
    void* mapped = nullptr;
    VkResult code = session.vk.vkMapMemory(device, sourceBuffer.memory.get(), 0, VK_WHOLE_SIZE, 0,
                                           &mapped);
    if (code != VK_SUCCESS) {
        return callFailure("vkMapMemory", code);
    }
    std::memset(mapped, 0, static_cast<std::size_t>(sourceSize));
    std::memcpy(mapped, input.bytes.data(), input.bytes.size());
    session.vk.vkUnmapMemory(device, sourceBuffer.memory.get());

    const std::array<VkDescriptorBufferInfo, 2> buffers{
        {{sourceBuffer.buffer.get(), 0, sourceSize}, {targetBuffer.buffer.get(), 0, targetSize}}};
    std::array<VkWriteDescriptorSet, 2> writes{};
    for (std::uint32_t i = 0; i < writes.size(); ++i) {
        writes[i].sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET;
        writes[i].dstSet = session.descriptorSet;
        writes[i].dstBinding = i;
        writes[i].descriptorCount = 1;
        writes[i].descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
        writes[i].pBufferInfo = &buffers[i];
    }
    session.vk.vkUpdateDescriptorSets(device, static_cast<std::uint32_t>(writes.size()),
                                      writes.data(), 0, nullptr);

    if (auto failure = dispatch(session, std::get<VkPipeline>(pipeline),
                                static_cast<std::uint32_t>(groups))) {
        return std::move(*failure);
    }

    code = session.vk.vkMapMemory(device, targetBuffer.memory.get(), 0, VK_WHOLE_SIZE, 0, &mapped);
    if (code != VK_SUCCESS) {
        return callFailure("vkMapMemory", code);
    }
    std::memcpy(result.data(), mapped, result.size());
    session.vk.vkUnmapMemory(device, targetBuffer.memory.get());
    return Tensor{input.shape, targetBytes, std::move(result)};
}

// ---- Run record -----------------------------------------------------------------------------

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

struct Settings {
    std::string seed;
    std::string count;
    std::string maxSize;
};

std::string recordJson(const Environment& environment, const Settings& settings,
                       std::string_view roundingMode, std::string_view subnormalMode) {
    // The driver compiles the SPIR-V; the adapter hands it no options.
    return "{\n  \"device\": " + jsonString(environment.device) +
           ",\n  \"driver\": " + jsonString(environment.driver) +
           ",\n  \"compilers\": [\n    {\"role\": \"host\", \"name\": \"MSVC\", \"version\": " +
           jsonString(hostCompilerVersion()) +
           "},\n    {\"role\": \"kernel\", \"name\": " + jsonString(environment.driverName) +
           ", \"version\": " + jsonString(environment.driver) +
           "}\n  ],\n  \"libraries\": [\n    {\"name\": \"vulkan-1.dll\", \"version\": " +
           jsonString(environment.loader) + "}\n  ],\n  \"buildOptions\": \"\"" +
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
std::optional<Failure> writeResults(const fs::path& path, Session& session, const Plan& plan) {
    std::ofstream stream(path, std::ios::binary | std::ios::trunc);
    std::string line;
    for (std::size_t i = 0; i < plan.steps.size(); ++i) {
        const Step& step = plan.steps[i];
        const auto result = runConversion(session, step.conversion, step.input);
        if (const Failure* failure = std::get_if<Failure>(&result)) {
            return Failure{"input line " + std::to_string(i + 1) + " (" +
                           std::string(Cases[step.conversion].name) +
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

struct NamedOperation {
    std::wstring_view name;
    Planner plan;
};

constexpr std::array<NamedOperation, 1> Operations{{{L"convert", planConversion}}};

Result<Plan> readPlan(const fs::path& path, Planner plan) {
    const auto text = readFile(path);
    if (const Failure* failure = std::get_if<Failure>(&text)) {
        return *failure;
    }
    return plan(std::get<std::string>(text));
}

std::optional<Failure> run(const Invocation& call) {
    const auto operation =
        std::find_if(Operations.begin(), Operations.end(), [&call](const NamedOperation& entry) {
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

    Session session;
    if (auto failure = openSession(session)) {
        return failure;
    }

    const fs::path newOutput = temporaryFor(call.output);
    const fs::path newRecord = temporaryFor(call.record());
    if (auto failure = writeResults(newOutput, session, plan)) {
        return failure;
    }
    const std::string record =
        recordJson(session.environment, Settings{*seed, *count, *maxSize}, plan.roundingMode,
                   plan.subnormalMode);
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
        std::cerr << "usage: vulkan-adapter <operation> --seed <seed> --count <count> "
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
