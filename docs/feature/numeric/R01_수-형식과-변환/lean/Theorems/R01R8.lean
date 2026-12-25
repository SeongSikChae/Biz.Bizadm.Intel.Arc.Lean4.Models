module

public import ArcModel.Conversion

@[expose] public section

open ArcModel

/-- `integer` is the real number `value` rounded to an integer in the given direction. -/
def IsRoundedInteger (mode : RoundingMode) (value : ℝ) (integer : Int) : Prop :=
  match mode with
  | .nearestEven => |value - integer| ≤ 1 / 2 ∧ (|value - integer| = 1 / 2 → Even integer)
  | .towardZero => integer = if 0 ≤ value then ⌊value⌋ else ⌈value⌉
  | .towardPositive => integer = ⌈value⌉
  | .towardNegative => integer = ⌊value⌋

/-- The integer obtained from a floating-point number is the number rounded in the given direction.
Clamping keeps it when the target holds it and otherwise gives the nearest end of the range, and
the bits of the result stand for that integer. -/
theorem «R01-R8» : ∀ source ∈ FloatFormat.all,
    ∀ (mode : RoundingMode), ∀ signed, ∀ width ∈ [8, 16, 32, 64], ∀ bits < 2 ^ source.width,
    ∀ negative mantissa exponent, source.read bits = .number negative mantissa exponent →
    let value := (if negative then -1 else 1) * (mantissa * (2 : ℝ) ^ exponent)
    let integer := roundToInteger mode negative mantissa exponent
    let clamped := clamp signed width integer
    IsRoundedInteger mode value integer ∧
      (IsInRange signed width integer → clamped = integer) ∧
      (integer < integerMin signed width → clamped = integerMin signed width) ∧
      (integerMax signed width < integer → clamped = integerMax signed width) ∧
      integerValue signed width (integerBits width clamped) = clamped := by
  sorry
