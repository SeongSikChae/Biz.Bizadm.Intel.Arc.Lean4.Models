module

public import ArcModel.Rounding

@[expose] public section

/-! Number types, what their bit patterns stand for, and conversions between them. -/

namespace ArcModel

open Float.Model

inductive FloatName where
  | binary16
  | bfloat16
  | tensorFloat32
  | float8E5M2
  | float8E4M3
  | binary32
  | binary64

def FloatName.number : FloatName → Nat
  | .binary16 => 0
  | .bfloat16 => 1
  | .tensorFloat32 => 2
  | .float8E5M2 => 3
  | .float8E4M3 => 4
  | .binary32 => 5
  | .binary64 => 6

instance : DecidableEq FloatName := fun left right =>
  decidable_of_iff (left.number = right.number) (by
    cases left <;> cases right <;> simp [FloatName.number])

def FloatName.format : FloatName → FloatFormat
  | .binary16 => .binary16
  | .bfloat16 => .bfloat16
  | .tensorFloat32 => .tensorFloat32
  | .float8E5M2 => .float8E5M2
  | .float8E4M3 => .float8E4M3
  | .binary32 => .binary32
  | .binary64 => .binary64

inductive NumberType where
  | float (name : FloatName)
  | integer (signed : Bool) (width : Nat)
  | boolean

def NumberType.parts : NumberType → Nat × Nat
  | .float name => (0, name.number)
  | .integer false width => (1, width)
  | .integer true width => (2, width)
  | .boolean => (3, 0)

instance : DecidableEq NumberType := fun left right =>
  decidable_of_iff (left.parts = right.parts) (by
    rcases left with left | ⟨_ | _, _⟩ | _ <;> rcases right with right | ⟨_ | _, _⟩ | _ <;>
      simp [NumberType.parts]
    cases left <;> cases right <;> simp [FloatName.number])

/-- The number read from a pattern, as `mantissa * 2 ^ exponent` with a sign. -/
inductive Reading where
  | nan
  | infinity (negative : Bool)
  | number (negative : Bool) (mantissa : Nat) (exponent : Int)

namespace FloatFormat

def read (format : FloatFormat) (bits : Nat) : Reading :=
  match format.decode bits with
  | .notANumber => .nan
  | .infinity sign => .infinity (sign == .negative)
  | .zero sign => .number (sign == .negative) 0 0
  | .finite sign mantissa exponent _ => .number (sign == .negative) mantissa exponent

/-- Converts one pattern to another format with a single rounding. -/
def convert (source target : FloatFormat) (mode : RoundingMode) (overflow : OverflowRule)
    (bits : Nat) : Nat :=
  match source.read bits with
  | .nan => target.nanMagnitude
  | .infinity negative =>
    target.withSign negative
      (if overflow = .saturate then target.maxFiniteMagnitude else target.specialMagnitude)
  | .number negative mantissa exponent => target.roundBits mode overflow negative mantissa exponent

/-- Every number of `narrow` is also a number of `wide`. -/
def IsWidening (narrow wide : FloatFormat) : Prop :=
  narrow.fractionBits ≤ wide.fractionBits ∧ wide.hasInfinity = true ∧
    narrow.core.exponentBits ≤ wide.core.exponentBits ∧
    (narrow.hasInfinity = true ∨ narrow.core.exponentBits < wide.core.exponentBits)

instance (narrow wide : FloatFormat) : Decidable (IsWidening narrow wide) := by
  unfold IsWidening; infer_instance

end FloatFormat

/-- The bits of an integer in two's complement, keeping the lowest `width` bits. -/
def integerBits (width : Nat) (value : Int) : Nat := (value % 2 ^ width).toNat

def integerMin (signed : Bool) (width : Nat) : Int := if signed then -2 ^ (width - 1) else 0

def integerMax (signed : Bool) (width : Nat) : Int :=
  if signed then 2 ^ (width - 1) - 1 else 2 ^ width - 1

def IsInRange (signed : Bool) (width : Nat) (value : Int) : Prop :=
  integerMin signed width ≤ value ∧ value ≤ integerMax signed width

instance (signed : Bool) (width : Nat) (value : Int) : Decidable (IsInRange signed width value) := by
  unfold IsInRange; infer_instance

def clamp (signed : Bool) (width : Nat) (value : Int) : Int :=
  max (integerMin signed width) (min value (integerMax signed width))

def integerValue (signed : Bool) (width bits : Nat) : Int :=
  if signed ∧ 2 ^ (width - 1) ≤ bits then (bits : Int) - 2 ^ width else bits

def signedInteger (negative : Bool) (magnitude : Nat) : Int :=
  if negative then -(magnitude : Int) else magnitude

/-- Rounds a number to an integer. -/
def roundToInteger (mode : RoundingMode) (negative : Bool) (mantissa : Nat) (exponent : Int) : Int :=
  signedInteger negative <|
    if 0 ≤ exponent then mantissa <<< exponent.toNat
    else roundShift (mode.onMagnitude negative) mantissa (-exponent).toNat

def NumberType.read : NumberType → Nat → Reading
  | .float name, bits => name.format.read bits
  | .integer signed width, bits =>
    let value := integerValue signed width bits
    .number (decide (value < 0)) value.natAbs 0
  | .boolean, bits => .number false (if bits = 0 then 0 else 1) 0

end ArcModel
