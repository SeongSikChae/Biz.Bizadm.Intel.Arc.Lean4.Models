module

public import ArcModel.Conversion

@[expose] public section

/-! The results that a rule allows for one converted element. -/

namespace ArcModel

inductive RoundingRule where
  | to (mode : RoundingMode)
  /-- Either neighbour of the exact number in the format it is rounded to. -/
  | neighbours
  /-- Either neighbour, and also zero below the smallest normal number. -/
  | stochastic

def RoundingRule.isStochastic : RoundingRule → Bool
  | .stochastic => true
  | .to _ => false
  | .neighbours => false

inductive SubnormalRule where
  | keep
  | mayFlush
  | mustFlush

def SubnormalRule.number : SubnormalRule → Nat
  | .keep => 0
  | .mayFlush => 1
  | .mustFlush => 2

instance : DecidableEq SubnormalRule := fun left right =>
  decidable_of_iff (left.number = right.number) (by
    cases left <;> cases right <;> simp [SubnormalRule.number])

/-- What becomes of a number that the integer target cannot hold. -/
inductive RangeRule where
  | saturate
  | wrap
  | wrapToUnsigned
  | wrapNegativeToUnsigned
  | unspecified

def RangeRule.number : RangeRule → Nat
  | .saturate => 0
  | .wrap => 1
  | .wrapToUnsigned => 2
  | .wrapNegativeToUnsigned => 3
  | .unspecified => 4

instance : DecidableEq RangeRule := fun left right =>
  decidable_of_iff (left.number = right.number) (by
    cases left <;> cases right <;> simp [RangeRule.number])

structure Rule where
  rounding : RoundingRule
  /-- The value is rounded to this format, and the result is that number in the target format. -/
  through : Option FloatName := none
  /-- Formats that the value may be rounded to on the way, besides taking no such step. -/
  narrowings : List FloatName := []
  subnormalOperand : SubnormalRule := .keep
  subnormalResult : SubnormalRule := .keep
  outOfRange : RangeRule := .unspecified
  nanIsZero : Bool := false
  /-- Positive zero is added to the value. -/
  addsZero : Bool := false
  /-- A number at least one unit in the last place above the largest finite number does not become
  that finite number. -/
  overflowIsSpecial : Bool := false
  anyZeroSign : Bool := false

/-- `nan` allows every NaN of the format. -/
structure Allowed where
  bits : List Nat := []
  nan : Option FloatName := none
  anything : Bool := false

namespace Allowed

def Accepts (allowed : Allowed) (output : UInt64) : Prop :=
  allowed.anything = true ∨
    (∃ name ∈ allowed.nan, name.format.IsNaN output.toNat) ∨
    ∃ bits ∈ allowed.bits, output = UInt64.ofNat bits

instance (allowed : Allowed) (output : UInt64) : Decidable (allowed.Accepts output) := by
  unfold Accepts; infer_instance

def choose (allowed : Allowed) : UInt64 :=
  match allowed.bits, allowed.nan with
  | bits :: _, _ => UInt64.ofNat bits
  | [], some name => UInt64.ofNat name.format.nanMagnitude
  | [], none => 0

def append (left right : Allowed) : Allowed where
  bits := left.bits ++ right.bits
  nan := left.nan <|> right.nan
  anything := left.anything || right.anything

end Allowed

namespace FloatFormat

variable (format : FloatFormat)

def zeros : List Nat := [0, format.withSign true 0]

def awayFromZero (negative : Bool) : RoundingMode :=
  if negative then .towardNegative else .towardPositive

/-- The number is not zero and lies below the smallest normal number of the format. -/
def IsBelowNormal (mantissa : Nat) (exponent : Int) : Prop :=
  mantissa ≠ 0 ∧ format.roundMagnitude .down mantissa exponent < format.minNormalMagnitude

instance (mantissa : Nat) (exponent : Int) : Decidable (format.IsBelowNormal mantissa exponent) := by
  unfold IsBelowNormal; infer_instance

def IsSubnormal (bits : Nat) : Prop :=
  0 < format.magnitudeOf bits ∧ format.magnitudeOf bits < format.minNormalMagnitude

instance (bits : Nat) : Decidable (format.IsSubnormal bits) := by unfold IsSubnormal; infer_instance

def allowedRoundings (rule : Rule) (negative : Bool) (mantissa : Nat) (exponent : Int) : List Nat :=
  let round (mode : RoundingMode) := format.roundBits mode .special negative mantissa exponent
  let isBeyondRange :=
    format.maxFiniteMagnitude < format.roundMagnitude .down mantissa exponent
  let rounded := match rule.rounding with
    | .to mode => [round mode]
    | .neighbours =>
      if rule.overflowIsSpecial ∧ isBeyondRange then [round (awayFromZero negative)]
      else [round .towardZero, round (awayFromZero negative)]
    | .stochastic =>
      [round .towardZero, round (awayFromZero negative)] ++
        if format.IsBelowNormal mantissa exponent then format.zeros else []
  let flushed :=
    if format.IsBelowNormal mantissa exponent then
      match rule.subnormalResult with
      | .keep => rounded
      | .mayFlush => rounded ++ format.zeros
      | .mustFlush => rounded.filter (fun bits => ¬format.IsSubnormal bits) ++ format.zeros
    else rounded
  if rule.anyZeroSign ∧ flushed.any (format.magnitudeOf · = 0) then flushed ++ format.zeros
  else flushed

end FloatFormat

/-- Results of a value rounded to `name` and then held in `target`, which has all its numbers. -/
def allowedFloats (rule : Rule) (name target : FloatName) (negative : Bool) (mantissa : Nat)
    (exponent : Int) : Allowed :=
  let bits := (name.format.allowedRoundings rule negative mantissa exponent).map fun bits =>
    if name = target then bits
    else name.format.convert target.format .nearestEven .special bits
  { bits, nan := if bits.any (fun bits => target.format.IsNaN bits) then some target else none }

def allowedIntegers (rule : Rule) (signed : Bool) (width : Nat) (value : Int) : Allowed :=
  if IsInRange signed width value then { bits := [integerBits width value] }
  else
    let wrapped : Allowed := { bits := [integerBits width value] }
    match rule.outOfRange with
    | .saturate => { bits := [integerBits width (clamp signed width value)] }
    | .wrap => wrapped
    | .wrapToUnsigned => if signed then { anything := true } else wrapped
    | .wrapNegativeToUnsigned =>
      if signed ∨ 0 ≤ value then { anything := true } else wrapped
    | .unspecified => { anything := true }

def allowedNumbers (rule : Rule) (target : NumberType) (negative : Bool) (mantissa : Nat)
    (exponent : Int) : Allowed :=
  match target with
  | .float name =>
    let negative := negative && !(rule.addsZero && mantissa == 0)
    rule.narrowings.foldl
      (fun allowed narrow =>
        allowed.append (allowedFloats rule narrow name negative mantissa exponent))
      (allowedFloats rule (rule.through.getD name) name negative mantissa exponent)
  | .integer signed width =>
    let round (mode : RoundingMode) :=
      allowedIntegers rule signed width (roundToInteger mode negative mantissa exponent)
    match rule.rounding with
    | .to mode => round mode
    | .neighbours | .stochastic => (round .towardZero).append (round (FloatFormat.awayFromZero negative))
  | .boolean => { bits := [if mantissa = 0 then 0 else 1] }

def allowedInfinity (rule : Rule) (target : NumberType) (negative : Bool) : Allowed :=
  match target with
  | .float name =>
    if name.format.hasInfinity then
      { bits := [name.format.withSign negative name.format.infinityMagnitude] }
    else { nan := some name }
  | .integer signed width =>
    if rule.outOfRange = .saturate then
      { bits := [integerBits width
          (if negative then integerMin signed width else integerMax signed width)] }
    else { anything := true }
  | .boolean => { bits := [1] }

def allowedNaN (rule : Rule) (target : NumberType) : Allowed :=
  match target with
  | .float name => { nan := some name }
  | .integer _ _ => if rule.nanIsZero then { bits := [0] } else { anything := true }
  | .boolean => { bits := [1] }

def NumberType.IsSubnormal : NumberType → Nat → Prop
  | .float name, bits => name.format.IsSubnormal bits
  | .integer _ _, _ => False
  | .boolean, _ => False

instance (type : NumberType) (bits : Nat) : Decidable (type.IsSubnormal bits) := by
  unfold NumberType.IsSubnormal; split <;> infer_instance

/-- A stochastic rounding is not judged on infinities and NaNs. -/
def allowedResults (rule : Rule) (source target : NumberType) (bits : Nat) : Allowed :=
  match source.read bits with
  | .nan => if rule.rounding.isStochastic then { anything := true } else allowedNaN rule target
  | .infinity negative =>
    if rule.rounding.isStochastic then { anything := true }
    else allowedInfinity rule target negative
  | .number negative mantissa exponent =>
    let allowed := allowedNumbers rule target negative mantissa exponent
    if source.IsSubnormal bits ∧ rule.subnormalOperand ≠ .keep then
      (allowed.append (allowedNumbers rule target false 0 0)).append
        (allowedNumbers rule target true 0 0)
    else allowed

end ArcModel
