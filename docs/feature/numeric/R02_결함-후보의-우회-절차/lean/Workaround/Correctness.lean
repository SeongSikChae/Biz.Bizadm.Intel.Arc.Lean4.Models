module

public import ArcModel.Conversion
public import Workaround.Program

@[expose] public section

/-! What it means for a program to be right. -/

namespace ArcModel.Workaround

/-- `program` turns every `source` pattern into the exact number rounded once to nearest, ties to
even, a NaN into a NaN and an infinity into the infinity of the same sign. -/
def RoundsToNearest (source target : FloatFormat) (program : Program) : Prop :=
  ∀ bits : UInt32, bits.toNat < 2 ^ source.width →
    ∃ result, program.run [bits] = some [result] ∧ result.toNat < 2 ^ target.width ∧
      match source.meaning bits.toNat with
      | .nan => target.IsNaN result.toNat
      | .infinity negative => result.toNat = target.withSign negative target.infinityMagnitude
      | .number negative value => ∃ magnitude,
          target.IsRounded .nearestEven value magnitude ∧
          result.toNat =
            target.withSign negative (target.limitMagnitude .nearestEven .special magnitude)

/-- The words that hold a value of `width` bits, the lower word first. -/
def inputWords (width bits : Nat) : List UInt32 :=
  if width ≤ 32 then [UInt32.ofNat bits] else [UInt32.ofNat bits, UInt32.ofNat (bits / 2 ^ 32)]

/-- `program` gives 0 for the patterns below `2 ^ width` that satisfy `isZero` and 1 for the rest. -/
def GivesBoolean (width : Nat) (isZero : Nat → Prop) (program : Program) : Prop :=
  ∀ bits < 2 ^ width, ∃ result, program.run (inputWords width bits) = some [result] ∧
    (isZero bits → result = 0) ∧ (¬isZero bits → result = 1)

def MeansZero (format : FloatFormat) (bits : Nat) : Prop :=
  ∃ negative, format.meaning bits = .number negative 0

/-- `program` keeps the lowest `targetWidth` bits of an integer in two's complement. -/
def KeepsLowBits (signed : Bool) (width targetWidth : Nat) (program : Program) : Prop :=
  ∀ bits < 2 ^ width, ∃ result, program.run (inputWords width bits) = some [result] ∧
    result.toNat = integerBits targetWidth (integerValue signed width bits)

/-- The integer that is left when the fraction of `value` with the given sign is dropped. -/
noncomputable def truncate (negative : Bool) (value : ℝ) : Int :=
  if negative then -⌊value⌋ else ⌊value⌋

/-- Distance from the number at `below` to `value`, in units of the distance between the numbers at
`below` and `below + 1`. -/
noncomputable def fractionAbove (format : FloatFormat) (below : Nat) (value : ℝ) : ℝ :=
  (value - format.gridValue below) / (format.gridValue (below + 1) - format.gridValue below)

/-- A finite number whose magnitude, rounded toward zero without a limit on the exponent, is at most
the largest finite one goes to that magnitude or to the next one. The words that give the next one
are a part of all `2 ^ 32` words that differs from the fraction by less than `2 ^ -32`, and is the
fraction when that is a multiple of `2 ^ -32`. -/
def RoundsInProportion (target : FloatFormat) (program : Program) : Prop :=
  ∀ (bits : UInt32) (negative : Bool) (value : ℝ) (below : Nat),
    FloatFormat.binary32.meaning bits.toNat = .number negative value →
    target.IsRounded .down value below → below ≤ target.maxFiniteMagnitude →
    ∃ away : Finset UInt32,
      (∀ random, ∃ result, program.run [bits, random] = some [result] ∧
        result.toNat = target.withSign negative
          (if random ∈ away then target.limitMagnitude .up .special (below + 1) else below)) ∧
      |(away.card : ℝ) / 2 ^ 32 - fractionAbove target below value| < 1 / 2 ^ 32 ∧
      ∀ count : Nat, fractionAbove target below value = count / 2 ^ 32 → away.card = count

/-- Whatever the random word is, a NaN gives a NaN, and an infinity or a number at least one unit in
the last place above the largest finite one gives the infinity of the same sign, or a NaN in a format
without infinities. -/
def KeepsSpecials (target : FloatFormat) (program : Program) : Prop :=
  ∀ bits random : UInt32, ∃ result,
    (program.run [bits, random] = some [result] ∧ result.toNat < 2 ^ target.width) ∧
      let IsSpecial (negative : Bool) : Prop :=
        if target.hasInfinity then
          result.toNat = target.withSign negative target.infinityMagnitude
        else target.IsNaN result.toNat
      match FloatFormat.binary32.meaning bits.toNat with
      | .nan => target.IsNaN result.toNat
      | .infinity negative => IsSpecial negative
      | .number negative value =>
        target.gridValue (target.maxFiniteMagnitude + 1) ≤ value → IsSpecial negative

end ArcModel.Workaround
