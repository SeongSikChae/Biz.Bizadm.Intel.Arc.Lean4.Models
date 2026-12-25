// DirectML adapter: <exe> <operation> --seed S --count N --max-size M <input-file> <output-file>
//
// convert: each input line holds the name of a conversion case and one tensor; each output line
// holds the converted tensor.
//
// Every output element is computed by the A770 through a DirectML CAST operator. A successful run
// also writes <output-file>.run.json. A failed run whose arguments have the expected shape leaves
// neither file.

#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#include <psapi.h>

#include <d3d12.h>
#include <dxgi1_6.h>
#include <wrl/client.h>

#include <DirectML.h>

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
#include <limits>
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
    DML_TENSOR_DATA_TYPE dataType;
    std::size_t bytes;
};

constexpr std::array<ElementType, 10> ElementTypes{{{"f32", DML_TENSOR_DATA_TYPE_FLOAT32, 4},
                                                    {"f16", DML_TENSOR_DATA_TYPE_FLOAT16, 2},
                                                    {"s8", DML_TENSOR_DATA_TYPE_INT8, 1},
                                                    {"u8", DML_TENSOR_DATA_TYPE_UINT8, 1},
                                                    {"s16", DML_TENSOR_DATA_TYPE_INT16, 2},
                                                    {"u16", DML_TENSOR_DATA_TYPE_UINT16, 2},
                                                    {"s32", DML_TENSOR_DATA_TYPE_INT32, 4},
                                                    {"u32", DML_TENSOR_DATA_TYPE_UINT32, 4},
                                                    {"s64", DML_TENSOR_DATA_TYPE_INT64, 8},
                                                    {"u64", DML_TENSOR_DATA_TYPE_UINT64, 8}}};

// Run by one CAST operator from the source data type to the target data type.
struct Conversion {
    std::string name;
    ElementType source;
    ElementType target;
};

// Every conversion case that this adapter runs: each ordered pair of different element types.
std::vector<Conversion> conversionTable() {
    std::vector<Conversion> table;
    for (const ElementType& source : ElementTypes) {
        for (const ElementType& target : ElementTypes) {
            if (source.dataType != target.dataType) {
                table.push_back({std::string(source.caseName) + "-" + std::string(target.caseName),
                                 source, target});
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
    // DirectML states no rounding or subnormal behaviour for CAST.
    return Plan{std::move(table), std::move(std::get<std::vector<Step>>(steps)), "unspecified",
                "unspecified"};
}

// ---- Device ---------------------------------------------------------------------------------

constexpr std::wstring_view DeviceNamePart = L"A770";

// The first feature level whose CAST takes tensors of one dimension and of 64-bit integers.
constexpr DML_FEATURE_LEVEL RequiredFeatureLevel = DML_FEATURE_LEVEL_3_1;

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

struct HandleCloser {
    void operator()(HANDLE handle) const noexcept { CloseHandle(handle); }
};

using Event = std::unique_ptr<std::remove_pointer_t<HANDLE>, HandleCloser>;

// One D3D12 device with its DirectML device and one queue. The command list is closed between the
// executions, and each execution is waited for before the next one is recorded.
struct Session {
    ComPtr<ID3D12Device> device;
    ComPtr<IDMLDevice> dml;
    ComPtr<ID3D12CommandQueue> queue;
    ComPtr<ID3D12CommandAllocator> allocator;
    ComPtr<ID3D12GraphicsCommandList> commands;
    ComPtr<IDMLCommandRecorder> recorder;
    ComPtr<ID3D12Fence> fence;
    Event completed;
    UINT64 executions = 0;
};

Result<Session> openSession(IDXGIAdapter1& adapter) {
    Session session;
    HRESULT code =
        D3D12CreateDevice(&adapter, D3D_FEATURE_LEVEL_11_0, IID_PPV_ARGS(&session.device));
    if (FAILED(code)) {
        return callFailure("D3D12CreateDevice", code);
    }
    code = DMLCreateDevice1(session.device.Get(), DML_CREATE_DEVICE_FLAG_NONE,
                            RequiredFeatureLevel, IID_PPV_ARGS(&session.dml));
    if (FAILED(code)) {
        return callFailure("DMLCreateDevice1", code);
    }
    D3D12_COMMAND_QUEUE_DESC queueDescription{};
    queueDescription.Type = D3D12_COMMAND_LIST_TYPE_COMPUTE;
    code = session.device->CreateCommandQueue(&queueDescription, IID_PPV_ARGS(&session.queue));
    if (FAILED(code)) {
        return callFailure("ID3D12Device::CreateCommandQueue", code);
    }
    code = session.device->CreateCommandAllocator(D3D12_COMMAND_LIST_TYPE_COMPUTE,
                                                  IID_PPV_ARGS(&session.allocator));
    if (FAILED(code)) {
        return callFailure("ID3D12Device::CreateCommandAllocator", code);
    }
    code = session.device->CreateCommandList(0, D3D12_COMMAND_LIST_TYPE_COMPUTE,
                                             session.allocator.Get(), nullptr,
                                             IID_PPV_ARGS(&session.commands));
    if (FAILED(code)) {
        return callFailure("ID3D12Device::CreateCommandList", code);
    }
    code = session.commands->Close();
    if (FAILED(code)) {
        return callFailure("ID3D12GraphicsCommandList::Close", code);
    }
    code = session.dml->CreateCommandRecorder(IID_PPV_ARGS(&session.recorder));
    if (FAILED(code)) {
        return callFailure("IDMLDevice::CreateCommandRecorder", code);
    }
    code = session.device->CreateFence(0, D3D12_FENCE_FLAG_NONE, IID_PPV_ARGS(&session.fence));
    if (FAILED(code)) {
        return callFailure("ID3D12Device::CreateFence", code);
    }
    session.completed.reset(CreateEventW(nullptr, FALSE, FALSE, nullptr));
    if (!session.completed) {
        return callFailure("CreateEventW", HRESULT_FROM_WIN32(GetLastError()));
    }
    return session;
}

// ---- Conversion -----------------------------------------------------------------------------

Result<ComPtr<ID3D12Resource>> createBuffer(const Session& session, D3D12_HEAP_TYPE heapType,
                                            UINT64 size, D3D12_RESOURCE_STATES state,
                                            D3D12_RESOURCE_FLAGS flags) {
    D3D12_HEAP_PROPERTIES heap{};
    heap.Type = heapType;
    D3D12_RESOURCE_DESC description{};
    description.Dimension = D3D12_RESOURCE_DIMENSION_BUFFER;
    description.Width = size;
    description.Height = 1;
    description.DepthOrArraySize = 1;
    description.MipLevels = 1;
    description.SampleDesc.Count = 1;
    description.Layout = D3D12_TEXTURE_LAYOUT_ROW_MAJOR;
    description.Flags = flags;
    ComPtr<ID3D12Resource> buffer;
    const HRESULT code = session.device->CreateCommittedResource(
        &heap, D3D12_HEAP_FLAG_NONE, &description, state, nullptr, IID_PPV_ARGS(&buffer));
    if (FAILED(code)) {
        return callFailure("ID3D12Device::CreateCommittedResource", code);
    }
    return buffer;
}

// A buffer that only the device reads and writes, or none when `size` is zero.
Result<ComPtr<ID3D12Resource>> createDeviceBuffer(const Session& session, UINT64 size) {
    if (size == 0) {
        return ComPtr<ID3D12Resource>{};
    }
    return createBuffer(session, D3D12_HEAP_TYPE_DEFAULT, size, D3D12_RESOURCE_STATE_COMMON,
                        D3D12_RESOURCE_FLAG_ALLOW_UNORDERED_ACCESS);
}

void transition(ID3D12GraphicsCommandList& commands, ID3D12Resource* buffer,
                D3D12_RESOURCE_STATES before, D3D12_RESOURCE_STATES after) {
    D3D12_RESOURCE_BARRIER barrier{};
    barrier.Type = D3D12_RESOURCE_BARRIER_TYPE_TRANSITION;
    barrier.Transition.pResource = buffer;
    barrier.Transition.Subresource = D3D12_RESOURCE_BARRIER_ALL_SUBRESOURCES;
    barrier.Transition.StateBefore = before;
    barrier.Transition.StateAfter = after;
    commands.ResourceBarrier(1, &barrier);
}

// Executes the closed command list and returns when the device has finished it.
std::optional<Failure> executeAndWait(Session& session) {
    ID3D12CommandList* lists[] = {session.commands.Get()};
    session.queue->ExecuteCommandLists(1, lists);
    const UINT64 value = ++session.executions;
    HRESULT code = session.queue->Signal(session.fence.Get(), value);
    if (FAILED(code)) {
        return callFailure("ID3D12CommandQueue::Signal", code);
    }
    code = session.fence->SetEventOnCompletion(value, session.completed.get());
    if (FAILED(code)) {
        return callFailure("ID3D12Fence::SetEventOnCompletion", code);
    }
    if (WaitForSingleObject(session.completed.get(), INFINITE) != WAIT_OBJECT_0) {
        return callFailure("WaitForSingleObject", HRESULT_FROM_WIN32(GetLastError()));
    }
    code = session.device->GetDeviceRemovedReason();
    if (FAILED(code)) {
        return callFailure("the D3D12 device was removed; running the commands", code);
    }
    return std::nullopt;
}

// The compiled CAST operator of one line with its initializer.
struct CastOperator {
    ComPtr<IDMLCompiledOperator> compiled;
    ComPtr<IDMLOperatorInitializer> initializer;
};

// CAST is element by element, so the tensors are given to DirectML as one dimension of `count`.
Result<CastOperator> createCast(const Session& session, const Conversion& conversion, UINT count,
                                UINT64 sourceSize, UINT64 targetSize) {
    DML_BUFFER_TENSOR_DESC source{};
    source.DataType = conversion.source.dataType;
    source.DimensionCount = 1;
    source.Sizes = &count;
    source.TotalTensorSizeInBytes = sourceSize;
    DML_BUFFER_TENSOR_DESC target = source;
    target.DataType = conversion.target.dataType;
    target.TotalTensorSizeInBytes = targetSize;
    const DML_TENSOR_DESC input{DML_TENSOR_TYPE_BUFFER, &source};
    const DML_TENSOR_DESC output{DML_TENSOR_TYPE_BUFFER, &target};
    const DML_CAST_OPERATOR_DESC cast{&input, &output};
    const DML_OPERATOR_DESC description{DML_OPERATOR_CAST, &cast};

    ComPtr<IDMLOperator> created;
    HRESULT code = session.dml->CreateOperator(&description, IID_PPV_ARGS(&created));
    if (FAILED(code)) {
        return callFailure("IDMLDevice::CreateOperator", code);
    }
    CastOperator result;
    code = session.dml->CompileOperator(created.Get(), DML_EXECUTION_FLAG_NONE,
                                        IID_PPV_ARGS(&result.compiled));
    if (FAILED(code)) {
        return callFailure("IDMLDevice::CompileOperator", code);
    }
    IDMLCompiledOperator* operators[] = {result.compiled.Get()};
    code = session.dml->CreateOperatorInitializer(1, operators,
                                                  IID_PPV_ARGS(&result.initializer));
    if (FAILED(code)) {
        return callFailure("IDMLDevice::CreateOperatorInitializer", code);
    }
    return result;
}

// Initializes the operator and runs it from the buffer `upload` to the buffer `readback`.
std::optional<Failure> runCast(Session& session, const CastOperator& cast,
                               ID3D12Resource* upload, UINT64 sourceSize,
                               ID3D12Resource* readback, UINT64 targetSize) {
    const DML_BINDING_PROPERTIES initialization = cast.initializer->GetBindingProperties();
    const DML_BINDING_PROPERTIES execution = cast.compiled->GetBindingProperties();

    D3D12_DESCRIPTOR_HEAP_DESC heapDescription{};
    heapDescription.Type = D3D12_DESCRIPTOR_HEAP_TYPE_CBV_SRV_UAV;
    heapDescription.NumDescriptors =
        initialization.RequiredDescriptorCount + execution.RequiredDescriptorCount;
    heapDescription.Flags = D3D12_DESCRIPTOR_HEAP_FLAG_SHADER_VISIBLE;
    ComPtr<ID3D12DescriptorHeap> heap;
    HRESULT code = session.device->CreateDescriptorHeap(&heapDescription, IID_PPV_ARGS(&heap));
    if (FAILED(code)) {
        return callFailure("ID3D12Device::CreateDescriptorHeap", code);
    }

    // The initialization and the execution take turns in one temporary resource.
    const auto source = createDeviceBuffer(session, sourceSize);
    const auto target = createDeviceBuffer(session, targetSize);
    const auto persistent = createDeviceBuffer(session, execution.PersistentResourceSize);
    const auto temporary = createDeviceBuffer(
        session,
        std::max(initialization.TemporaryResourceSize, execution.TemporaryResourceSize));
    for (const auto* buffer : {&source, &target, &persistent, &temporary}) {
        if (const Failure* failure = std::get_if<Failure>(buffer)) {
            return *failure;
        }
    }
    ID3D12Resource* sourceBuffer = std::get<ComPtr<ID3D12Resource>>(source).Get();
    ID3D12Resource* targetBuffer = std::get<ComPtr<ID3D12Resource>>(target).Get();
    ID3D12Resource* persistentResource = std::get<ComPtr<ID3D12Resource>>(persistent).Get();
    ID3D12Resource* temporaryResource = std::get<ComPtr<ID3D12Resource>>(temporary).Get();

    const UINT increment =
        session.device->GetDescriptorHandleIncrementSize(heapDescription.Type);
    const auto bindingTable = [&](IDMLDispatchable* dispatchable, UINT first, UINT count,
                                  ComPtr<IDMLBindingTable>& table) {
        DML_BINDING_TABLE_DESC description{};
        description.Dispatchable = dispatchable;
        description.CPUDescriptorHandle = heap->GetCPUDescriptorHandleForHeapStart();
        description.CPUDescriptorHandle.ptr += std::size_t{first} * increment;
        description.GPUDescriptorHandle = heap->GetGPUDescriptorHandleForHeapStart();
        description.GPUDescriptorHandle.ptr += UINT64{first} * increment;
        description.SizeInDescriptors = count;
        return session.dml->CreateBindingTable(&description, IID_PPV_ARGS(&table));
    };
    ComPtr<IDMLBindingTable> initializationTable;
    ComPtr<IDMLBindingTable> executionTable;
    code = bindingTable(cast.initializer.Get(), 0, initialization.RequiredDescriptorCount,
                        initializationTable);
    if (FAILED(code)) {
        return callFailure("IDMLDevice::CreateBindingTable", code);
    }
    code = bindingTable(cast.compiled.Get(), initialization.RequiredDescriptorCount,
                        execution.RequiredDescriptorCount, executionTable);
    if (FAILED(code)) {
        return callFailure("IDMLDevice::CreateBindingTable", code);
    }

    // A binding refers to its buffer binding, which has to stay until it is bound.
    const auto bind = [](const DML_BUFFER_BINDING& buffer) {
        return DML_BINDING_DESC{DML_BINDING_TYPE_BUFFER, &buffer};
    };
    const DML_BUFFER_BINDING inputBuffer{sourceBuffer, 0, sourceSize};
    const DML_BUFFER_BINDING outputBuffer{targetBuffer, 0, targetSize};
    const DML_BUFFER_BINDING persistentBuffer{persistentResource, 0,
                                              execution.PersistentResourceSize};
    const DML_BUFFER_BINDING initializationTemporary{temporaryResource, 0,
                                                     initialization.TemporaryResourceSize};
    const DML_BUFFER_BINDING executionTemporary{temporaryResource, 0,
                                                execution.TemporaryResourceSize};
    const DML_BINDING_DESC input = bind(inputBuffer);
    const DML_BINDING_DESC output = bind(outputBuffer);
    const DML_BINDING_DESC kept = bind(persistentBuffer);

    if (initialization.TemporaryResourceSize != 0) {
        const DML_BINDING_DESC binding = bind(initializationTemporary);
        initializationTable->BindTemporaryResource(&binding);
    }
    if (persistentResource != nullptr) {
        // The initializer writes the persistent resource as its output.
        initializationTable->BindOutputs(1, &kept);
        executionTable->BindPersistentResource(&kept);
    }
    if (execution.TemporaryResourceSize != 0) {
        const DML_BINDING_DESC binding = bind(executionTemporary);
        executionTable->BindTemporaryResource(&binding);
    }
    executionTable->BindInputs(1, &input);
    executionTable->BindOutputs(1, &output);

    code = session.allocator->Reset();
    if (FAILED(code)) {
        return callFailure("ID3D12CommandAllocator::Reset", code);
    }
    code = session.commands->Reset(session.allocator.Get(), nullptr);
    if (FAILED(code)) {
        return callFailure("ID3D12GraphicsCommandList::Reset", code);
    }
    ID3D12GraphicsCommandList& commands = *session.commands.Get();
    commands.CopyBufferRegion(sourceBuffer, 0, upload, 0, sourceSize);
    transition(commands, sourceBuffer, D3D12_RESOURCE_STATE_COPY_DEST,
               D3D12_RESOURCE_STATE_UNORDERED_ACCESS);
    ID3D12DescriptorHeap* heaps[] = {heap.Get()};
    commands.SetDescriptorHeaps(1, heaps);
    session.recorder->RecordDispatch(&commands, cast.initializer.Get(), initializationTable.Get());
    D3D12_RESOURCE_BARRIER initialized{};
    initialized.Type = D3D12_RESOURCE_BARRIER_TYPE_UAV;
    commands.ResourceBarrier(1, &initialized);
    session.recorder->RecordDispatch(&commands, cast.compiled.Get(), executionTable.Get());
    transition(commands, targetBuffer, D3D12_RESOURCE_STATE_UNORDERED_ACCESS,
               D3D12_RESOURCE_STATE_COPY_SOURCE);
    commands.CopyBufferRegion(readback, 0, targetBuffer, 0, targetSize);
    code = commands.Close();
    if (FAILED(code)) {
        return callFailure("ID3D12GraphicsCommandList::Close", code);
    }
    // The buffers and tables of this function are released only after the device has finished.
    return executeAndWait(session);
}

// The size in bytes of a DirectML buffer that holds `bytes` bytes.
UINT64 bufferSize(std::size_t bytes) { return (UINT64{bytes} + 3) & ~UINT64{3}; }

Result<Tensor> runConversion(Session& session, const Conversion& conversion, const Tensor& input) {
    const std::size_t count = input.count();
    std::vector<std::byte> result(count * conversion.target.bytes);
    // DirectML has no empty tensors.
    if (count == 0) {
        return Tensor{input.shape, conversion.target.bytes, std::move(result)};
    }
    if (count > std::numeric_limits<UINT>::max()) {
        return Failure{"the tensor has more elements than a DirectML dimension holds"};
    }
    const UINT64 sourceSize = bufferSize(input.bytes.size());
    const UINT64 targetSize = bufferSize(result.size());
    const auto cast = createCast(session, conversion, static_cast<UINT>(count), sourceSize,
                                 targetSize);
    if (const Failure* failure = std::get_if<Failure>(&cast)) {
        return *failure;
    }

    const auto upload = createBuffer(session, D3D12_HEAP_TYPE_UPLOAD, sourceSize,
                                     D3D12_RESOURCE_STATE_GENERIC_READ, D3D12_RESOURCE_FLAG_NONE);
    const auto readback =
        createBuffer(session, D3D12_HEAP_TYPE_READBACK, targetSize,
                     D3D12_RESOURCE_STATE_COPY_DEST, D3D12_RESOURCE_FLAG_NONE);
    for (const auto* buffer : {&upload, &readback}) {
        if (const Failure* failure = std::get_if<Failure>(buffer)) {
            return *failure;
        }
    }
    ID3D12Resource* uploadBuffer = std::get<ComPtr<ID3D12Resource>>(upload).Get();
    ID3D12Resource* readbackBuffer = std::get<ComPtr<ID3D12Resource>>(readback).Get();

    const D3D12_RANGE nothing{0, 0};
    void* mapped = nullptr;
    HRESULT code = uploadBuffer->Map(0, &nothing, &mapped);
    if (FAILED(code)) {
        return callFailure("ID3D12Resource::Map", code);
    }
    std::memset(mapped, 0, static_cast<std::size_t>(sourceSize));
    std::memcpy(mapped, input.bytes.data(), input.bytes.size());
    uploadBuffer->Unmap(0, nullptr);

    if (auto failure = runCast(session, std::get<CastOperator>(cast), uploadBuffer, sourceSize,
                               readbackBuffer, targetSize)) {
        return std::move(*failure);
    }

    const D3D12_RANGE written{0, result.size()};
    code = readbackBuffer->Map(0, &written, &mapped);
    if (FAILED(code)) {
        return callFailure("ID3D12Resource::Map", code);
    }
    std::memcpy(result.data(), mapped, result.size());
    readbackBuffer->Unmap(0, &nothing);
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

// The graphics compiler that the driver has loaded to build the shaders of DirectML.
bool isKernelCompiler(std::wstring_view module) {
    return module.size() >= 3 && _wcsnicmp(module.data(), L"igc", 3) == 0;
}

bool isDirectMl(std::wstring_view module) {
    constexpr std::wstring_view name = L"DirectML.dll";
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
    auto directMl = loadedModuleVersion(isDirectMl);
    if (!directMl) {
        return Failure{"cannot read the version of the loaded DirectML.dll"};
    }
    return Environment{std::move(*name),
                       std::to_string(HIWORD(high)) + "." + std::to_string(LOWORD(high)) + "." +
                           std::to_string(HIWORD(low)) + "." + std::to_string(LOWORD(low)),
                       std::move(*compiler), std::move(*directMl)};
}

struct Settings {
    std::string seed;
    std::string count;
    std::string maxSize;
};

std::string recordJson(const Environment& environment, const Settings& settings,
                       std::string_view roundingMode, std::string_view subnormalMode) {
    // The adapter hands no options to the kernel compiler.
    return "{\n  \"device\": " + jsonString(environment.device) +
           ",\n  \"driver\": " + jsonString(environment.driver) +
           ",\n  \"compilers\": [\n    {\"role\": \"host\", \"name\": \"MSVC\", \"version\": " +
           jsonString(hostCompilerVersion()) +
           "},\n    {\"role\": \"kernel\", \"name\": \"IGC\", \"version\": " +
           jsonString(environment.kernelCompiler) +
           "}\n  ],\n  \"libraries\": [\n    {\"name\": \"DirectML.dll\", \"version\": " +
           jsonString(environment.directMl) + "}\n  ],\n  \"buildOptions\": \"\"" +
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
        const auto result = runConversion(session, conversion, plan.steps[i].input);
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

    ComPtr<IDXGIFactory4> factory;
    const HRESULT code = CreateDXGIFactory1(IID_PPV_ARGS(&factory));
    if (FAILED(code)) {
        return callFailure("CreateDXGIFactory1", code);
    }
    const auto adapter = findAdapter(*factory.Get());
    if (const Failure* failure = std::get_if<Failure>(&adapter)) {
        return *failure;
    }
    auto opened = openSession(*std::get<ComPtr<IDXGIAdapter1>>(adapter).Get());
    if (const Failure* failure = std::get_if<Failure>(&opened)) {
        return *failure;
    }
    Session& session = std::get<Session>(opened);

    const fs::path newOutput = temporaryFor(call.output);
    const fs::path newRecord = temporaryFor(call.record());
    if (auto failure = writeResults(newOutput, session, plan)) {
        return failure;
    }
    const auto environment = readEnvironment(*factory.Get(), *session.device.Get());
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
        std::cerr << "usage: directml-adapter <operation> --seed <seed> --count <count> "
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
