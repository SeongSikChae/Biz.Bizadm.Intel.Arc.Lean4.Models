// SPIR-V compute shaders that do one conversion for every element of a storage buffer.
//
// Binding 0 of descriptor set 0 is the array of source elements, binding 1 the array of results.
// Invocation i handles element i, so both arrays must hold a whole number of workgroups.

#pragma once

#include <array>
#include <cstdint>
#include <optional>
#include <vector>

namespace spirv {

constexpr std::uint32_t InvocationsPerGroup = 64;

enum class NumberType { F32, F16, Bf16 };

enum class Operation {
    FConvert,       // OpFConvert from the source type to the target type
    QuantizeToF16,  // OpQuantizeToF16 of a 32-bit float
    AddZero         // OpFAdd of the element and +0
};

// The bit widths of floating point that the execution modes of the float controls are declared for.
constexpr std::array<std::uint32_t, 2> FloatWidths{16, 32};

// A rounding execution mode. A module declares it for every width of FloatWidths, because a device
// may require one rounding mode for all of its floating-point types.
enum class RoundingMode { RoundingModeRTE, RoundingModeRTZ };

enum class DenormMode { DenormPreserve, DenormFlushToZero };

// A denormal execution mode applies to one bit width only.
struct DenormControl {
    DenormMode mode;
    std::uint32_t width;
};

struct ShaderSpec {
    Operation operation;
    NumberType source;
    NumberType target;
    std::optional<RoundingMode> rounding{};
    std::optional<DenormControl> denorm{};
    // The sum is decorated with an empty FPFastMathMode. Without this the entry point declares
    // SignedZeroInfNanPreserve for every width of FloatWidths instead.
    bool exact = false;
};

std::vector<std::uint32_t> assembleShader(const ShaderSpec& spec);

}  // namespace spirv
