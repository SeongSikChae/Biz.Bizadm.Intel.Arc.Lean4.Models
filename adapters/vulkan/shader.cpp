#include "shader.h"

#include <array>
#include <initializer_list>
#include <span>
#include <string_view>

namespace spirv {
namespace {

// The numbers of the SPIR-V specification (unified1) and of SPV_KHR_bfloat16 and
// SPV_KHR_float_controls2.
constexpr std::uint32_t MagicNumber = 0x07230203;
constexpr std::uint32_t Version1_6 = 0x00010600;

enum Op : std::uint32_t {
    OpExtension = 10,
    OpMemoryModel = 14,
    OpEntryPoint = 15,
    OpExecutionMode = 16,
    OpCapability = 17,
    OpTypeVoid = 19,
    OpTypeInt = 21,
    OpTypeFloat = 22,
    OpTypeVector = 23,
    OpTypeRuntimeArray = 29,
    OpTypeStruct = 30,
    OpTypePointer = 32,
    OpTypeFunction = 33,
    OpConstant = 43,
    OpFunction = 54,
    OpFunctionEnd = 56,
    OpVariable = 59,
    OpLoad = 61,
    OpStore = 62,
    OpAccessChain = 65,
    OpDecorate = 71,
    OpMemberDecorate = 72,
    OpCompositeExtract = 81,
    OpFConvert = 115,
    OpQuantizeToF16 = 116,
    OpFAdd = 129,
    OpLabel = 248,
    OpReturn = 253
};

constexpr std::uint32_t CapabilityShader = 1;
constexpr std::uint32_t CapabilityFloat16 = 9;
constexpr std::uint32_t CapabilityStorageBuffer16BitAccess = 4433;
constexpr std::uint32_t CapabilityDenormPreserve = 4464;
constexpr std::uint32_t CapabilityDenormFlushToZero = 4465;
constexpr std::uint32_t CapabilitySignedZeroInfNanPreserve = 4466;
constexpr std::uint32_t CapabilityRoundingModeRTE = 4467;
constexpr std::uint32_t CapabilityRoundingModeRTZ = 4468;
constexpr std::uint32_t CapabilityBFloat16TypeKHR = 5116;
constexpr std::uint32_t CapabilityFloatControls2 = 6029;

constexpr std::uint32_t AddressingModelLogical = 0;
constexpr std::uint32_t MemoryModelGlsl450 = 1;
constexpr std::uint32_t ExecutionModelGlCompute = 5;
constexpr std::uint32_t ExecutionModeLocalSize = 17;
constexpr std::uint32_t ExecutionModeSignedZeroInfNanPreserve = 4461;
constexpr std::uint32_t StorageClassInput = 1;
constexpr std::uint32_t StorageClassStorageBuffer = 12;
constexpr std::uint32_t DecorationBlock = 2;
constexpr std::uint32_t DecorationArrayStride = 6;
constexpr std::uint32_t DecorationBuiltIn = 11;
constexpr std::uint32_t DecorationNonWritable = 24;
constexpr std::uint32_t DecorationBinding = 33;
constexpr std::uint32_t DecorationDescriptorSet = 34;
constexpr std::uint32_t DecorationOffset = 35;
constexpr std::uint32_t DecorationFpFastMathMode = 40;
constexpr std::uint32_t BuiltInGlobalInvocationId = 28;
constexpr std::uint32_t FpEncodingBFloat16 = 0;
constexpr std::uint32_t FunctionControlNone = 0;

struct ModeNumbers {
    std::uint32_t executionMode;
    std::uint32_t capability;
};

ModeNumbers numbersOf(RoundingMode mode) {
    switch (mode) {
        case RoundingMode::RoundingModeRTE:
            return {4462, CapabilityRoundingModeRTE};
        case RoundingMode::RoundingModeRTZ:
            return {4463, CapabilityRoundingModeRTZ};
    }
    return {};
}

ModeNumbers numbersOf(DenormMode mode) {
    switch (mode) {
        case DenormMode::DenormPreserve:
            return {4459, CapabilityDenormPreserve};
        case DenormMode::DenormFlushToZero:
            return {4460, CapabilityDenormFlushToZero};
    }
    return {};
}

void emit(std::vector<std::uint32_t>& section, Op op, std::span<const std::uint32_t> operands) {
    section.push_back((static_cast<std::uint32_t>(operands.size() + 1) << 16) | op);
    section.insert(section.end(), operands.begin(), operands.end());
}

void emit(std::vector<std::uint32_t>& section, Op op,
          std::initializer_list<std::uint32_t> operands) {
    emit(section, op, std::span<const std::uint32_t>(operands.begin(), operands.size()));
}

// A literal string: its bytes and a terminating zero, four to a word, lowest byte first.
void appendString(std::vector<std::uint32_t>& words, std::string_view text) {
    for (std::size_t i = 0; i <= text.size(); i += 4) {
        std::uint32_t word = 0;
        for (std::size_t byte = 0; byte < 4 && i + byte < text.size(); ++byte) {
            word |= static_cast<std::uint32_t>(static_cast<unsigned char>(text[i + byte]))
                    << (8 * byte);
        }
        words.push_back(word);
    }
}

// The sections of a module in the order of the logical layout.
struct Module {
    std::uint32_t nextId = 1;
    std::vector<std::uint32_t> capabilities;
    std::vector<std::uint32_t> extensions;
    std::vector<std::uint32_t> memoryModel;
    std::vector<std::uint32_t> entryPoints;
    std::vector<std::uint32_t> executionModes;
    std::vector<std::uint32_t> annotations;
    std::vector<std::uint32_t> declarations;
    std::vector<std::uint32_t> function;

    std::uint32_t newId() { return nextId++; }

    void capability(std::uint32_t value) { emit(capabilities, OpCapability, {value}); }

    void extension(std::string_view name) {
        std::vector<std::uint32_t> operands;
        appendString(operands, name);
        emit(extensions, OpExtension, operands);
    }

    // A declaration whose first operand is its result.
    std::uint32_t declare(Op op, std::initializer_list<std::uint32_t> operands) {
        const std::uint32_t id = newId();
        std::vector<std::uint32_t> words{id};
        words.insert(words.end(), operands);
        emit(declarations, op, words);
        return id;
    }

    // A declaration or instruction with a result type before its result.
    std::uint32_t result(std::vector<std::uint32_t>& section, Op op, std::uint32_t type,
                         std::initializer_list<std::uint32_t> operands) {
        const std::uint32_t id = newId();
        std::vector<std::uint32_t> words{type, id};
        words.insert(words.end(), operands);
        emit(section, op, words);
        return id;
    }

    std::vector<std::uint32_t> binary() const {
        std::vector<std::uint32_t> words{MagicNumber, Version1_6, 0, nextId, 0};
        for (const auto* section : {&capabilities, &extensions, &memoryModel, &entryPoints,
                                    &executionModes, &annotations, &declarations, &function}) {
            words.insert(words.end(), section->begin(), section->end());
        }
        return words;
    }
};

// A scalar type and what it takes to have a storage buffer of it.
struct BufferType {
    std::uint32_t scalar;
    std::uint32_t block;           // struct { scalar elements[]; }
    std::uint32_t blockPointer;    // StorageBuffer pointer to the block
    std::uint32_t elementPointer;  // StorageBuffer pointer to an element
};

BufferType declareBufferType(Module& module, NumberType type) {
    std::uint32_t scalar = 0;
    std::uint32_t stride = 0;
    switch (type) {
        case NumberType::F32:
            scalar = module.declare(OpTypeFloat, {32});
            stride = 4;
            break;
        case NumberType::F16:
            scalar = module.declare(OpTypeFloat, {16});
            stride = 2;
            break;
        case NumberType::Bf16:
            scalar = module.declare(OpTypeFloat, {16, FpEncodingBFloat16});
            stride = 2;
            break;
    }
    const std::uint32_t array = module.declare(OpTypeRuntimeArray, {scalar});
    emit(module.annotations, OpDecorate, {array, DecorationArrayStride, stride});
    const std::uint32_t block = module.declare(OpTypeStruct, {array});
    emit(module.annotations, OpDecorate, {block, DecorationBlock});
    emit(module.annotations, OpMemberDecorate, {block, 0, DecorationOffset, 0});
    const std::uint32_t blockPointer =
        module.declare(OpTypePointer, {StorageClassStorageBuffer, block});
    const std::uint32_t elementPointer =
        module.declare(OpTypePointer, {StorageClassStorageBuffer, scalar});
    return {scalar, block, blockPointer, elementPointer};
}

void declareRequirements(Module& module, const ShaderSpec& spec) {
    const bool usesF16 = spec.source == NumberType::F16 || spec.target == NumberType::F16;
    const bool usesBf16 = spec.source == NumberType::Bf16 || spec.target == NumberType::Bf16;
    module.capability(CapabilityShader);
    if (usesF16) {
        module.capability(CapabilityFloat16);
    }
    if (usesF16 || usesBf16) {
        module.capability(CapabilityStorageBuffer16BitAccess);
    }
    if (usesBf16) {
        module.capability(CapabilityBFloat16TypeKHR);
        module.extension("SPV_KHR_bfloat16");
    }
    if (spec.rounding) {
        module.capability(numbersOf(*spec.rounding).capability);
    }
    if (spec.denorm) {
        module.capability(numbersOf(spec.denorm->mode).capability);
    }
    if (spec.exact) {
        module.capability(CapabilityFloatControls2);
        module.extension("SPV_KHR_float_controls2");
    } else {
        module.capability(CapabilitySignedZeroInfNanPreserve);
    }
}

}  // namespace

std::vector<std::uint32_t> assembleShader(const ShaderSpec& spec) {
    Module module;
    declareRequirements(module, spec);
    emit(module.memoryModel, OpMemoryModel, {AddressingModelLogical, MemoryModelGlsl450});

    const std::uint32_t voidType = module.declare(OpTypeVoid, {});
    const std::uint32_t functionType = module.declare(OpTypeFunction, {voidType});
    const std::uint32_t uintType = module.declare(OpTypeInt, {32, 0});
    const std::uint32_t idType = module.declare(OpTypeVector, {uintType, 3});
    const std::uint32_t idPointer = module.declare(OpTypePointer, {StorageClassInput, idType});

    // Two equal non-aggregate types may not be declared twice.
    const BufferType source = declareBufferType(module, spec.source);
    const BufferType target =
        spec.target == spec.source ? source : declareBufferType(module, spec.target);

    const std::uint32_t invocationId =
        module.result(module.declarations, OpVariable, idPointer, {StorageClassInput});
    emit(module.annotations, OpDecorate,
         {invocationId, DecorationBuiltIn, BuiltInGlobalInvocationId});
    const std::uint32_t input = module.result(module.declarations, OpVariable,
                                              source.blockPointer, {StorageClassStorageBuffer});
    emit(module.annotations, OpDecorate, {input, DecorationDescriptorSet, 0});
    emit(module.annotations, OpDecorate, {input, DecorationBinding, 0});
    emit(module.annotations, OpDecorate, {input, DecorationNonWritable});
    const std::uint32_t output = module.result(module.declarations, OpVariable,
                                               target.blockPointer, {StorageClassStorageBuffer});
    emit(module.annotations, OpDecorate, {output, DecorationDescriptorSet, 0});
    emit(module.annotations, OpDecorate, {output, DecorationBinding, 1});

    const std::uint32_t memberZero =
        module.result(module.declarations, OpConstant, uintType, {0});
    // The bits of +0 are all zero in every width.
    const std::uint32_t zero =
        spec.operation == Operation::AddZero
            ? module.result(module.declarations, OpConstant, source.scalar, {0})
            : 0;

    const std::uint32_t main = module.newId();
    std::vector<std::uint32_t> entryPoint{ExecutionModelGlCompute, main};
    appendString(entryPoint, "main");
    entryPoint.insert(entryPoint.end(), {invocationId, input, output});
    emit(module.entryPoints, OpEntryPoint, entryPoint);
    emit(module.executionModes, OpExecutionMode,
         {main, ExecutionModeLocalSize, InvocationsPerGroup, 1, 1});
    for (const std::uint32_t width : FloatWidths) {
        if (!spec.exact) {
            emit(module.executionModes, OpExecutionMode,
                 {main, ExecutionModeSignedZeroInfNanPreserve, width});
        }
        if (spec.rounding) {
            emit(module.executionModes, OpExecutionMode,
                 {main, numbersOf(*spec.rounding).executionMode, width});
        }
    }
    if (spec.denorm) {
        emit(module.executionModes, OpExecutionMode,
             {main, numbersOf(spec.denorm->mode).executionMode, spec.denorm->width});
    }

    std::vector<std::uint32_t>& body = module.function;
    emit(body, OpFunction, {voidType, main, FunctionControlNone, functionType});
    emit(body, OpLabel, {module.newId()});
    const std::uint32_t id = module.result(body, OpLoad, idType, {invocationId});
    const std::uint32_t index = module.result(body, OpCompositeExtract, uintType, {id, 0});
    const std::uint32_t from =
        module.result(body, OpAccessChain, source.elementPointer, {input, memberZero, index});
    const std::uint32_t element = module.result(body, OpLoad, source.scalar, {from});
    std::uint32_t value = 0;
    switch (spec.operation) {
        case Operation::FConvert:
            value = module.result(body, OpFConvert, target.scalar, {element});
            break;
        case Operation::QuantizeToF16:
            value = module.result(body, OpQuantizeToF16, target.scalar, {element});
            break;
        case Operation::AddZero:
            value = module.result(body, OpFAdd, target.scalar, {element, zero});
            break;
    }
    if (spec.exact) {
        emit(module.annotations, OpDecorate, {value, DecorationFpFastMathMode, 0});
    }
    const std::uint32_t to =
        module.result(body, OpAccessChain, target.elementPointer, {output, memberZero, index});
    emit(body, OpStore, {to, value});
    emit(body, OpReturn, {});
    emit(body, OpFunctionEnd, {});
    return module.binary();
}

}  // namespace spirv
