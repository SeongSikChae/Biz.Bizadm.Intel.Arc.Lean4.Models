// oneDNN adapter: <exe> <operation> --seed S --count N --max-size M <input-file> <output-file>
//
// convert, convert-stochastic, fpmath: each input line holds the name of a conversion case and one
// tensor; each output line holds the converted tensor. convert-stochastic rounds with random numbers
// whose seed differs from line to line. fpmath multiplies a matrix by the identity matrix under the
// floating-point math mode of the case.
//
// Every output element is computed by the A770 through oneDNN. A successful run also writes
// <output-file>.run.json. A failed run whose arguments have the expected shape leaves neither file.

#include <sycl/sycl.hpp>

#include <oneapi/dnnl/dnnl.hpp>
#include <oneapi/dnnl/dnnl_graph.hpp>
#include <oneapi/dnnl/dnnl_graph_sycl.hpp>
#include <oneapi/dnnl/dnnl_sycl.hpp>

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
#include <string>
#include <string_view>
#include <system_error>
#include <unordered_map>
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

using DataType = dnnl::memory::data_type;

struct ElementType {
    std::string_view caseName;
    DataType dataType;
    std::size_t bytes;
};

// The types between which `reorder` converts.
constexpr std::array<ElementType, 8> ConvertedTypes{{{"f32", DataType::f32, 4},
                                                     {"f16", DataType::f16, 2},
                                                     {"bf16", DataType::bf16, 2},
                                                     {"e5m2", DataType::f8_e5m2, 1},
                                                     {"e4m3", DataType::f8_e4m3, 1},
                                                     {"s32", DataType::s32, 4},
                                                     {"s8", DataType::s8, 1},
                                                     {"u8", DataType::u8, 1}}};
constexpr ElementType F32 = ConvertedTypes[0];
constexpr ElementType F16 = ConvertedTypes[1];
constexpr ElementType Bf16 = ConvertedTypes[2];
constexpr ElementType E5m2 = ConvertedTypes[3];
constexpr ElementType E4m3 = ConvertedTypes[4];
// `reorder` only copies this one. The C++ enumeration does not name it.
constexpr ElementType S64{"s64", static_cast<DataType>(dnnl_s64), 8};

// The matrix methods multiply a matrix of rows and columns by the identity matrix of the columns.
enum class Method { Reorder, GraphTypeCast, StochasticReorder, StochasticMatmul, FpmathMatmul };

bool takesMatrix(Method method) {
    return method == Method::StochasticMatmul || method == Method::FpmathMatmul;
}

struct Conversion {
    std::string name;
    ElementType source;
    ElementType target;
    Method method;
    // Read by `FpmathMatmul` alone.
    dnnl::fpmath_mode fpmathMode = dnnl::fpmath_mode::strict;
};

std::string caseName(ElementType source, ElementType target) {
    return std::string(source.caseName) + "-" + std::string(target.caseName);
}

// The cases of each operation: their names, their data types and the oneDNN operation that converts.
// The cases of `convert` are given no attributes.
std::vector<Conversion> conversionTable() {
    std::vector<Conversion> table;
    for (const ElementType& source : ConvertedTypes) {
        for (const ElementType& target : ConvertedTypes) {
            if (source.dataType != target.dataType) {
                table.push_back({caseName(source, target), source, target, Method::Reorder});
            }
        }
    }
    for (const auto& [source, target] : {std::pair{F32, F16}, std::pair{F32, Bf16},
                                         std::pair{F16, F32}, std::pair{Bf16, F32}}) {
        table.push_back(
            {caseName(source, target) + "-graph", source, target, Method::GraphTypeCast});
    }
    table.push_back({caseName(S64, S64), S64, S64, Method::Reorder});
    return table;
}

// The destination of these cases has the stochastic rounding mode.
std::vector<Conversion> stochasticTable() {
    std::vector<Conversion> table;
    for (const ElementType& target : {F16, Bf16, E5m2, E4m3}) {
        const std::string name = caseName(F32, target);
        table.push_back({name + "-reorder", F32, target, Method::StochasticReorder});
        table.push_back({name + "-matmul", F32, target, Method::StochasticMatmul});
    }
    return table;
}

std::vector<Conversion> fpmathTable() {
    std::vector<Conversion> table;
    for (const auto& [mode, fpmathMode] :
         {std::pair{"strict", dnnl::fpmath_mode::strict},
          std::pair{"bf16", dnnl::fpmath_mode::bf16}, std::pair{"f16", dnnl::fpmath_mode::f16},
          std::pair{"tf32", dnnl::fpmath_mode::tf32}, std::pair{"any", dnnl::fpmath_mode::any}}) {
        table.push_back(
            {std::string("fpmath-") + mode, F32, F32, Method::FpmathMatmul, fpmathMode});
    }
    return table;
}

// What one input line asks of the device. `conversion` is an index into the table of the plan.
struct Step {
    std::size_t conversion;
    Tensor input;
    // Read by the stochastic methods alone.
    std::int32_t roundingSeed = 0;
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
    if (takesMatrix(found->method) && elements->shape.size() != 2) {
        return Failure{"does not hold a matrix"};
    }
    return Step{static_cast<std::size_t>(found - table.begin()), std::move(*elements)};
}

Result<Plan> planCases(std::vector<Conversion> table, std::string_view text,
                       std::string_view roundingMode, std::string_view subnormalMode) {
    auto steps = parseSteps(
        text, [&table](std::string_view line) { return parseConversion(table, line); });
    if (const Failure* failure = std::get_if<Failure>(&steps)) {
        return *failure;
    }
    return Plan{std::move(table), std::move(std::get<std::vector<Step>>(steps)), roundingMode,
                subnormalMode};
}

Result<Plan> planConversion(std::string_view text, std::string_view) {
    // The cases of one run differ in rounding and subnormal settings.
    return planCases(conversionTable(), text, "unspecified", "unspecified");
}

// The seed of the random numbers of one input line: the lowest 32 bits of `--seed` plus the line
// number. `seed` is a decimal number.
std::int32_t roundingSeed(std::string_view seed, std::size_t line) {
    std::uint32_t value = 0;
    for (const char digit : seed) {
        value = value * 10 + static_cast<std::uint32_t>(digit - '0');
    }
    return static_cast<std::int32_t>(value + static_cast<std::uint32_t>(line));
}

Result<Plan> planStochastic(std::string_view text, std::string_view seed) {
    Result<Plan> plan = planCases(stochasticTable(), text, "stochastic", "unspecified");
    if (Plan* read = std::get_if<Plan>(&plan)) {
        for (std::size_t i = 0; i < read->steps.size(); ++i) {
            read->steps[i].roundingSeed = roundingSeed(seed, i + 1);
        }
    }
    return plan;
}

Result<Plan> planFpmath(std::string_view text, std::string_view) {
    return planCases(fpmathTable(), text, "unspecified", "unspecified");
}

// ---- Device ---------------------------------------------------------------------------------

constexpr std::string_view DeviceNamePart = "A770";

// The device is taken from the OpenCL backend, whose driver version is the one that Windows reports
// for the graphics driver.
Result<sycl::device> findDevice() {
    for (const sycl::platform& platform : sycl::platform::get_platforms()) {
        if (platform.get_backend() != sycl::backend::opencl) {
            continue;
        }
        for (const sycl::device& device : platform.get_devices(sycl::info::device_type::gpu)) {
            if (device.get_info<sycl::info::device::name>().find(DeviceNamePart) !=
                std::string::npos) {
                return device;
            }
        }
    }
    return Failure{"no OpenCL GPU device whose name contains " + std::string(DeviceNamePart)};
}

void* allocateUsm(std::size_t size, std::size_t alignment, const void* device,
                  const void* context) {
    return sycl::aligned_alloc_device(alignment, size, *static_cast<const sycl::device*>(device),
                                      *static_cast<const sycl::context*>(context));
}

void freeUsm(void* buffer, const void*, const void* context, void* event) {
    if (event != nullptr) {
        static_cast<sycl::event*>(event)->wait();
    }
    sycl::free(buffer, *static_cast<const sycl::context*>(context));
}

// One engine on the device runs both the primitives and the graph partitions.
struct Session {
    sycl::queue queue;
    dnnl::engine engine;
    dnnl::stream stream;
};

Session openSession(const sycl::device& device) {
    const sycl::context context(device);
    const auto rethrow = [](sycl::exception_list errors) {
        for (const std::exception_ptr& error : errors) {
            std::rethrow_exception(error);
        }
    };
    sycl::queue queue(context, device, rethrow, sycl::property::queue::in_order());
    dnnl::engine engine = dnnl::graph::sycl_interop::make_engine_with_allocator(
        device, context, dnnl::graph::sycl_interop::make_allocator(allocateUsm, freeUsm));
    dnnl::stream stream = dnnl::sycl_interop::make_stream(engine, queue);
    return Session{std::move(queue), std::move(engine), std::move(stream)};
}

struct UsmRelease {
    sycl::context context;

    void operator()(void* buffer) const { sycl::free(buffer, context); }
};

using DeviceBuffer = std::unique_ptr<void, UsmRelease>;

DeviceBuffer deviceBuffer(const Session& session, std::size_t size) {
    return DeviceBuffer(sycl::malloc_device(size, session.queue),
                        UsmRelease{session.queue.get_context()});
}

// ---- Conversion -----------------------------------------------------------------------------

// A oneDNN view of a device buffer that holds a dense tensor in row-major order.
dnnl::memory memoryOf(const Session& session, const dnnl::memory::dims& sizes, DataType type,
                      void* buffer) {
    const dnnl::memory::desc description(
        sizes, type,
        sizes.size() == 1 ? dnnl::memory::format_tag::a : dnnl::memory::format_tag::ab);
    return dnnl::sycl_interop::make_memory(description, session.engine,
                                           dnnl::sycl_interop::memory_kind::usm, buffer);
}

void reorder(Session& session, const Conversion& conversion, dnnl::memory::dim count, void* source,
             void* target) {
    dnnl::memory sourceMemory = memoryOf(session, {count}, conversion.source.dataType, source);
    dnnl::memory targetMemory = memoryOf(session, {count}, conversion.target.dataType, target);
    dnnl::reorder(sourceMemory, targetMemory).execute(session.stream, sourceMemory, targetMemory);
    session.stream.wait();
}

dnnl::primitive_attr stochasticDestination() {
    dnnl::primitive_attr attributes;
    attributes.set_rounding_mode(DNNL_ARG_DST, dnnl::rounding_mode::stochastic);
    return attributes;
}

// The single `s32` value that seeds the random numbers of one execution.
std::optional<Failure> addRoundingSeed(Session& session, std::int32_t seed,
                                       const DeviceBuffer& buffer,
                                       std::unordered_map<int, dnnl::memory>& arguments) {
    if (!buffer) {
        return Failure{"cannot allocate device memory"};
    }
    session.queue.memcpy(buffer.get(), &seed, sizeof(seed)).wait_and_throw();
    arguments.emplace(DNNL_ARG_ATTR_ROUNDING_SEED,
                      memoryOf(session, {1}, DataType::s32, buffer.get()));
    return std::nullopt;
}

std::optional<Failure> stochasticReorder(Session& session, const Conversion& conversion,
                                         dnnl::memory::dim count, std::int32_t seed, void* source,
                                         void* target) {
    dnnl::memory sourceMemory = memoryOf(session, {count}, conversion.source.dataType, source);
    dnnl::memory targetMemory = memoryOf(session, {count}, conversion.target.dataType, target);
    const dnnl::reorder::primitive_desc description(session.engine, sourceMemory.get_desc(),
                                                    session.engine, targetMemory.get_desc(),
                                                    stochasticDestination());
    std::unordered_map<int, dnnl::memory> arguments{{DNNL_ARG_FROM, sourceMemory},
                                                    {DNNL_ARG_TO, targetMemory}};
    const DeviceBuffer seedBuffer = deviceBuffer(session, sizeof(seed));
    if (auto failure = addRoundingSeed(session, seed, seedBuffer, arguments)) {
        return failure;
    }
    dnnl::reorder(description).execute(session.stream, arguments);
    session.stream.wait();
    return std::nullopt;
}

// The product of the `rows` by `columns` matrix at `source` and the identity matrix, so that each
// element of the product is one element of the source converted as `attributes` say.
std::optional<Failure> identityMatmul(Session& session, const Conversion& conversion,
                                      dnnl::memory::dim rows, dnnl::memory::dim columns,
                                      const dnnl::primitive_attr& attributes,
                                      std::optional<std::int32_t> seed, void* source,
                                      void* target) {
    const auto side = static_cast<std::size_t>(columns);
    std::vector<float> identity(side * side, 0.0F);
    for (std::size_t i = 0; i < side; ++i) {
        identity[i * side + i] = 1.0F;
    }
    const DeviceBuffer weights = deviceBuffer(session, identity.size() * sizeof(float));
    if (!weights) {
        return Failure{"cannot allocate device memory"};
    }
    session.queue.memcpy(weights.get(), identity.data(), identity.size() * sizeof(float))
        .wait_and_throw();

    dnnl::memory sourceMemory =
        memoryOf(session, {rows, columns}, conversion.source.dataType, source);
    dnnl::memory weightsMemory =
        memoryOf(session, {columns, columns}, DataType::f32, weights.get());
    dnnl::memory targetMemory =
        memoryOf(session, {rows, columns}, conversion.target.dataType, target);
    const dnnl::matmul::primitive_desc description(session.engine, sourceMemory.get_desc(),
                                                   weightsMemory.get_desc(),
                                                   targetMemory.get_desc(), attributes);
    std::unordered_map<int, dnnl::memory> arguments{{DNNL_ARG_SRC, sourceMemory},
                                                    {DNNL_ARG_WEIGHTS, weightsMemory},
                                                    {DNNL_ARG_DST, targetMemory}};
    std::optional<DeviceBuffer> seedBuffer;
    if (seed) {
        seedBuffer.emplace(deviceBuffer(session, sizeof(*seed)));
        if (auto failure = addRoundingSeed(session, *seed, *seedBuffer, arguments)) {
            return failure;
        }
    }
    dnnl::matmul(description).execute(session.stream, arguments);
    session.stream.wait();
    return std::nullopt;
}

std::optional<Failure> graphTypeCast(Session& session, const Conversion& conversion,
                                     dnnl::memory::dim count, void* source, void* target) {
    using LogicalTensor = dnnl::graph::logical_tensor;
    // Both enumerations number the data types as the C API does.
    const auto graphType = [](ElementType type) {
        return static_cast<LogicalTensor::data_type>(type.dataType);
    };
    const LogicalTensor::dims sizes{count};
    const LogicalTensor::dims strides{1};
    const LogicalTensor input(0, graphType(conversion.source), sizes, strides);
    const LogicalTensor output(1, graphType(conversion.target), sizes, strides);

    dnnl::graph::graph graph(session.engine.get_kind());
    graph.add_op(
        dnnl::graph::op(0, dnnl::graph::op::kind::TypeCast, {input}, {output}, "type_cast"));
    graph.finalize();
    const auto partitions = graph.get_partitions();
    if (partitions.size() != 1 || !partitions.front().is_supported()) {
        return Failure{"oneDNN does not support the TypeCast partition"};
    }
    auto compiled = partitions.front().compile({input}, {output}, session.engine);
    std::vector<dnnl::graph::tensor> outputs{{output, session.engine, target}};
    dnnl::graph::sycl_interop::execute(compiled, session.stream,
                                       {{input, session.engine, source}}, outputs)
        .wait();
    return std::nullopt;
}

Result<Tensor> runConversion(Session& session, const Conversion& conversion, const Step& step) {
    const Tensor& input = step.input;
    const std::size_t count = input.count();
    std::vector<std::byte> result(count * conversion.target.bytes);
    // There is nothing to allocate or to run for an empty tensor.
    if (count != 0) {
        const DeviceBuffer source = deviceBuffer(session, input.bytes.size());
        const DeviceBuffer target = deviceBuffer(session, result.size());
        if (!source || !target) {
            return Failure{"cannot allocate device memory"};
        }
        session.queue.memcpy(source.get(), input.bytes.data(), input.bytes.size())
            .wait_and_throw();
        const auto size = static_cast<dnnl::memory::dim>(count);
        // A matrix is not empty here, so both of its sizes are at most `count`.
        const auto columns = [&input] {
            return static_cast<dnnl::memory::dim>(std::stoull(input.shape[1]));
        };
        std::optional<Failure> failure;
        switch (conversion.method) {
            case Method::Reorder:
                reorder(session, conversion, size, source.get(), target.get());
                break;
            case Method::GraphTypeCast:
                failure = graphTypeCast(session, conversion, size, source.get(), target.get());
                break;
            case Method::StochasticReorder:
                failure = stochasticReorder(session, conversion, size, step.roundingSeed,
                                            source.get(), target.get());
                break;
            case Method::StochasticMatmul:
                failure = identityMatmul(session, conversion, size / columns(), columns(),
                                         stochasticDestination(), step.roundingSeed, source.get(),
                                         target.get());
                break;
            case Method::FpmathMatmul: {
                // The mode is set even when it is the default.
                dnnl::primitive_attr attributes;
                attributes.set_fpmath_mode(conversion.fpmathMode);
                failure = identityMatmul(session, conversion, size / columns(), columns(),
                                         attributes, std::nullopt, source.get(), target.get());
                break;
            }
        }
        if (failure) {
            return std::move(*failure);
        }
        session.queue.memcpy(result.data(), target.get(), result.size()).wait_and_throw();
    }
    return Tensor{input.shape, conversion.target.bytes, std::move(result)};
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

bool startsWithIgnoringCase(std::wstring_view name, std::wstring_view prefix) {
    return name.size() >= prefix.size() &&
           _wcsnicmp(name.data(), prefix.data(), prefix.size()) == 0;
}

// The graphics compiler that the driver has loaded to build the kernels of oneDNN.
bool isKernelCompiler(std::wstring_view module) { return startsWithIgnoringCase(module, L"igc"); }

// The SYCL runtime, whose file name carries its major version.
bool isSyclRuntime(std::wstring_view module) {
    return startsWithIgnoringCase(module, L"sycl") && module.size() > 4 && module[4] >= L'0' &&
           module[4] <= L'9';
}

std::string hostCompilerVersion() {
    // __INTEL_LLVM_COMPILER is year * 10000 + minor * 100 + patch.
    return std::to_string(__INTEL_LLVM_COMPILER / 10000) + "." +
           std::to_string(__INTEL_LLVM_COMPILER / 100 % 100) + "." +
           std::to_string(__INTEL_LLVM_COMPILER % 100);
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

struct Component {
    std::string name;
    std::string version;
};

struct Environment {
    std::string device;
    std::string driver;
    std::string kernelCompiler;
    std::vector<Component> libraries;
};

// To be called after the device has done its work, when the compiler and the runtime are loaded.
Result<Environment> readEnvironment(const sycl::device& device) {
    auto compiler = loadedModuleVersion(isKernelCompiler);
    if (!compiler) {
        return Failure{"cannot read the version of the loaded kernel compiler"};
    }
    auto runtime = loadedModuleVersion(isSyclRuntime);
    if (!runtime) {
        return Failure{"cannot read the version of the loaded SYCL runtime"};
    }
    const dnnl_version_t& library = *dnnl_version();
    const sycl::platform platform = device.get_platform();
    return Environment{
        device.get_info<sycl::info::device::name>(),
        device.get_info<sycl::info::device::driver_version>(),
        std::move(*compiler),
        {{"oneDNN", std::to_string(library.major) + "." + std::to_string(library.minor) + "." +
                        std::to_string(library.patch)},
         {"DPC++ SYCL runtime", std::move(*runtime)},
         {platform.get_info<sycl::info::platform::name>(),
          platform.get_info<sycl::info::platform::version>()}}};
}

struct Settings {
    std::string seed;
    std::string count;
    std::string maxSize;
};

std::string recordJson(const Environment& environment, const Settings& settings,
                       std::string_view roundingMode, std::string_view subnormalMode) {
    std::string libraries;
    for (const Component& library : environment.libraries) {
        if (!libraries.empty()) {
            libraries += ",\n";
        }
        libraries += "    {\"name\": " + jsonString(library.name) +
                     ", \"version\": " + jsonString(library.version) + "}";
    }
    // The adapter hands no options to the kernel compiler.
    return "{\n  \"device\": " + jsonString(environment.device) +
           ",\n  \"driver\": " + jsonString(environment.driver) +
           ",\n  \"compilers\": [\n    {\"role\": \"host\", \"name\": \"Intel oneAPI DPC++/C++\", "
           "\"version\": " +
           jsonString(hostCompilerVersion()) +
           "},\n    {\"role\": \"kernel\", \"name\": \"IGC\", \"version\": " +
           jsonString(environment.kernelCompiler) + "}\n  ],\n  \"libraries\": [\n" + libraries +
           "\n  ],\n  \"buildOptions\": \"\"" +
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
        const Conversion& conversion = plan.table[plan.steps[i].conversion];
        const auto failed = [i, &conversion](const std::string& reason) {
            return Failure{"input line " + std::to_string(i + 1) + " (" + conversion.name +
                           ") failed: " + reason};
        };
        try {
            const auto result = runConversion(session, conversion, plan.steps[i]);
            if (const Failure* failure = std::get_if<Failure>(&result)) {
                return failed(failure->reason);
            }
            line.clear();
            appendTensor(line, std::get<Tensor>(result));
        } catch (const std::exception& error) {
            return failed(error.what());
        }
        stream.write(line.data(), static_cast<std::streamsize>(line.size()));
    }
    stream.close();
    if (!stream) {
        return unwritable();
    }
    return std::nullopt;
}

// ---- Run ------------------------------------------------------------------------------------

// `seed` is the decimal text of `--seed`.
using Planner = Result<Plan> (*)(std::string_view text, std::string_view seed);

struct Operation {
    std::wstring_view name;
    Planner plan;
};

constexpr std::array<Operation, 3> Operations{{{L"convert", planConversion},
                                               {L"convert-stochastic", planStochastic},
                                               {L"fpmath", planFpmath}}};

Result<Plan> readPlan(const fs::path& path, Planner plan, std::string_view seed) {
    const auto text = readFile(path);
    if (const Failure* failure = std::get_if<Failure>(&text)) {
        return *failure;
    }
    return plan(std::get<std::string>(text), seed);
}

std::optional<Failure> run(const Invocation& call) {
    const auto operation =
        std::find_if(Operations.begin(), Operations.end(), [&call](const Operation& entry) {
            return entry.name == call.operation;
        });
    if (operation == Operations.end()) {
        return Failure{"unknown operation; only convert, convert-stochastic and fpmath are "
                       "supported"};
    }
    const auto seed = canonicalDecimal(call.seed);
    const auto count = canonicalDecimal(call.count);
    const auto maxSize = canonicalDecimal(call.maxSize);
    if (!seed || !count || !maxSize) {
        return Failure{"--seed, --count and --max-size take non-negative decimal numbers"};
    }

    const auto read = readPlan(call.input, operation->plan, *seed);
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
    const sycl::device& device = std::get<sycl::device>(found);
    Session session = openSession(device);

    const fs::path newOutput = temporaryFor(call.output);
    const fs::path newRecord = temporaryFor(call.record());
    if (auto failure = writeResults(newOutput, session, plan)) {
        return failure;
    }
    const auto environment = readEnvironment(device);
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
        std::cerr << "usage: onednn-adapter <operation> --seed <seed> --count <count> "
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
