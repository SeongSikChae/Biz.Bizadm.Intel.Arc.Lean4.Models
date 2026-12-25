module

public import ArcModel.FloatFormat

@[expose] public section

/-! Rounding a number `mantissa * 2 ^ exponent` to a floating-point format. -/

namespace ArcModel

open Float.Model

inductive RoundingMode where
  | nearestEven
  | towardZero
  | towardPositive
  | towardNegative

def RoundingMode.number : RoundingMode → Nat
  | .nearestEven => 0
  | .towardZero => 1
  | .towardPositive => 2
  | .towardNegative => 3

instance : DecidableEq RoundingMode := fun left right =>
  decidable_of_iff (left.number = right.number) (by
    cases left <;> cases right <;> simp [RoundingMode.number])

/-- The rounding of the magnitude once the sign is known. -/
inductive MagnitudeRounding where
  | nearestEven
  | down
  | up

def MagnitudeRounding.number : MagnitudeRounding → Nat
  | .nearestEven => 0
  | .down => 1
  | .up => 2

instance : DecidableEq MagnitudeRounding := fun left right =>
  decidable_of_iff (left.number = right.number) (by
    cases left <;> cases right <;> simp [MagnitudeRounding.number])

def RoundingMode.onMagnitude (mode : RoundingMode) (negative : Bool) : MagnitudeRounding :=
  match mode, negative with
  | .nearestEven, _ => .nearestEven
  | .towardZero, _ => .down
  | .towardPositive, false => .up
  | .towardPositive, true => .down
  | .towardNegative, false => .down
  | .towardNegative, true => .up

/-- What stands for a number that is beyond the largest finite one after rounding without a limit on
the exponent: the infinity of the format (NaN where it has none), or the largest finite number. -/
inductive OverflowRule where
  | special
  | saturate

def OverflowRule.number : OverflowRule → Nat
  | .special => 0
  | .saturate => 1

instance : DecidableEq OverflowRule := fun left right =>
  decidable_of_iff (left.number = right.number) (by
    cases left <;> cases right <;> simp [OverflowRule.number])

/-- `mantissa / 2 ^ shift` as an integer. -/
def roundShift (rounding : MagnitudeRounding) (mantissa shift : Nat) : Nat :=
  let quotient := mantissa >>> shift
  let remainder := mantissa - quotient <<< shift
  match rounding with
  | .down => quotient
  | .up => if remainder = 0 then quotient else quotient + 1
  | .nearestEven =>
    let twice := 2 * remainder
    let one := 1 <<< shift
    if twice < one || (twice = one && quotient % 2 = 0) then quotient else quotient + 1

namespace FloatFormat

variable (format : FloatFormat)

/-- Magnitude bits of the rounded number, without a limit on the exponent. -/
def roundMagnitude (rounding : MagnitudeRounding) (mantissa : Nat) (exponent : Int) : Nat :=
  if mantissa = 0 then 0
  else
    let target := format.core.targetExponent (totalExponent mantissa exponent)
    let significand :=
      if target ≤ exponent then mantissa <<< (exponent - target).toNat
      else roundShift rounding mantissa (target - exponent).toNat
    (target - format.minExponent).toNat * 2 ^ format.fractionBits + significand

def specialMagnitude : Nat :=
  if format.hasInfinity then format.infinityMagnitude else format.nanMagnitude

/-- Applies the exponent limit of the format to magnitude bits rounded without one. -/
def limitMagnitude (rounding : MagnitudeRounding) (overflow : OverflowRule) (magnitude : Nat) : Nat :=
  if magnitude ≤ format.maxFiniteMagnitude then magnitude
  else if rounding = .down ∨ overflow = .saturate then format.maxFiniteMagnitude
  else format.specialMagnitude

/-- Bits of the number `mantissa * 2 ^ exponent` with the given sign, rounded to the format. -/
def roundBits (mode : RoundingMode) (overflow : OverflowRule) (negative : Bool)
    (mantissa : Nat) (exponent : Int) : Nat :=
  if mantissa = 0 then format.withSign negative 0
  else if mode = .nearestEven ∧ overflow = .special ∧ format.hasInfinity then
    let sign : UnpackedFloat.Sign := if negative then .negative else .positive
    (UnpackedFloat.pack format.core
      (UnpackedFloat.round format.core sign mantissa exponent)).toNat
  else
    let rounding := mode.onMagnitude negative
    format.withSign negative
      (format.limitMagnitude rounding overflow (format.roundMagnitude rounding mantissa exponent))

/-- `magnitude` is what the rounding makes of the nonnegative number `x` when the exponent has no
limit. -/
def IsRounded (rounding : MagnitudeRounding) (x : ℝ) (magnitude : Nat) : Prop :=
  match rounding with
  | .nearestEven => ∀ other,
    |x - format.gridValue magnitude| ≤ |x - format.gridValue other| ∧
      (|x - format.gridValue magnitude| = |x - format.gridValue other| →
        other = magnitude ∨ Even magnitude)
  | .down => format.gridValue magnitude ≤ x ∧ x < format.gridValue (magnitude + 1)
  | .up => x ≤ format.gridValue magnitude ∧ ∀ less < magnitude, format.gridValue less < x

end FloatFormat

end ArcModel
