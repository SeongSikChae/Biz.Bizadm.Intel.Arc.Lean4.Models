module

public import Mathlib.Tactic
public import ArcModel.RoundingCorrect
public import ArcModel.FormatFields
public import ArcModel.SignedMagnitude
public import Workaround.Correctness
public import Workaround.Narrowing

@[expose] public section

/-! What a stochastic rounding program from `binary32` has to give for every input and random word,
and why a program that gives it rounds in proportion to the fraction and keeps NaNs and
infinities. -/

namespace ArcModel.Workaround

open ArcModel FloatFormat

/-- A target that has `d` fewer fraction bits than `binary32`, a bias that is smaller by `b`, and a
largest finite number below what the infinity of `binary32` rounds to. -/
structure NarrowsBinary32 (target : FloatFormat) (b d : Nat) : Prop where
  fraction : 23 = target.fractionBits + d
  minimum : target.minExponent = FloatFormat.binary32.minExponent + b + d
  positive : 0 < d
  bias : b < 255
  infinity : target.maxFiniteMagnitude + 1 ≤ (0x7f800000 - b * 2 ^ 23) / 2 ^ d

theorem narrows_binary16 : NarrowsBinary32 .binary16 112 13 :=
  ⟨rfl, rfl, by decide, by decide, by decide⟩

theorem narrows_bfloat16 : NarrowsBinary32 .bfloat16 0 16 :=
  ⟨rfl, rfl, by decide, by decide, by decide⟩

theorem narrows_float8E5M2 : NarrowsBinary32 .float8E5M2 112 21 :=
  ⟨rfl, rfl, by decide, by decide, by decide⟩

theorem narrows_float8E4M3 : NarrowsBinary32 .float8E4M3 120 20 :=
  ⟨rfl, rfl, by decide, by decide, by decide⟩

/-- Low bits of the `binary32` significand that are dropped for the exponent field `field`: `d`
from the smallest normal number of the target up, and more below it. -/
def droppedBits (b d field : Nat) : Nat := if b < field then d else d + b + 1 - max field 1

/-- The dropped part of the significand of the magnitude `M` in units of `2 ^ -32` of the last
place, rounded toward zero. The random words below it move a finite result away from zero, so it is
also their number. -/
def awayCount (b d M : Nat) : Nat :=
  (FloatFormat.binary32.splitMagnitude M).1 % 2 ^ droppedBits b d (M / 2 ^ 23) * 2 ^ 32 /
    2 ^ droppedBits b d (M / 2 ^ 23)

/-- The magnitude bits of the result for the input magnitude `M` and the random word `random`. -/
def stochasticMagnitude (target : FloatFormat) (b d M random : Nat) : Nat :=
  let below := target.roundMagnitude .down (FloatFormat.binary32.splitMagnitude M).1
    (FloatFormat.binary32.splitMagnitude M).2
  if 0x7f800000 < M then target.nanMagnitude
  else if target.maxFiniteMagnitude + 1 ≤ below then target.maxFiniteMagnitude + 1
  else below + if random < awayCount b d M then 1 else 0

/-- `program` gives the sign of the input with `stochasticMagnitude` of its magnitude. -/
def ComputesStochasticRounding (target : FloatFormat) (b d : Nat) (program : Program) : Prop :=
  ∀ word random : UInt32, ∃ result, program.run [word, random] = some [result] ∧
    result.toNat = target.withSign (decide (2 ^ 31 ≤ word.toNat))
      (stochasticMagnitude target b d (FloatFormat.binary32.magnitudeOf word.toNat) random.toNat)

theorem maxFiniteMagnitude_succ (format : FloatFormat) :
    format.maxFiniteMagnitude + 1 = format.specialMagnitude := by
  unfold maxFiniteMagnitude specialMagnitude
  split_ifs with infinite
  · have fields : 2 ^ 2 ≤ 2 ^ format.core.exponentBits :=
      Nat.pow_le_pow_right two_pos format.core.he
    have positive : 0 < format.infinityMagnitude :=
      Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    omega
  · have wide : 2 ^ 1 ≤ 2 ^ (format.width - 1) := by
      refine Nat.pow_le_pow_right two_pos ?_
      have := format.fractionBits_pos
      rw [format.width_sub_one]
      omega
    rw [nanMagnitude, ite_eq_right infinite]
    omega

theorem specialMagnitude_le_nanMagnitude (format : FloatFormat) :
    format.specialMagnitude ≤ format.nanMagnitude := by
  unfold specialMagnitude nanMagnitude
  split_ifs
  · exact Nat.le_add_right _ _
  · exact le_rfl

theorem awayCount_lt (b d M : Nat) : awayCount b d M < 2 ^ 32 := by
  unfold awayCount
  apply Nat.div_lt_of_lt_mul
  exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)

/-- The fraction above a number rounded down is what the shift by `shift` bits dropped. -/
private theorem fractionAbove_down (format : FloatFormat) (mantissa : Nat) (exponent target : Int)
    (shift : Nat) (nonzero : mantissa ≠ 0)
    (targetValue : target =
      max (mantissa.log2 + exponent - format.fractionBits) format.minExponent)
    (distance : target = exponent + shift) (positive : 0 < shift) :
    fractionAbove format (format.roundMagnitude .down mantissa exponent)
        (mantissa * (2 : ℝ) ^ exponent) =
      (mantissa % 2 ^ shift : Nat) / 2 ^ shift := by
  have bounds := format.significand_bounds .down mantissa exponent target nonzero targetValue
  have inexact : ¬target ≤ exponent := by omega
  have shifted : (target - exponent).toNat = shift := by omega
  simp only [ite_eq_right inexact, roundShift_eq, shifted] at bounds
  have value : format.roundMagnitude .down mantissa exponent =
      (target - format.minExponent).toNat * 2 ^ format.fractionBits + mantissa / 2 ^ shift := by
    rw [format.roundMagnitude_of_ne_zero .down mantissa exponent nonzero target targetValue,
      ite_eq_right inexact, shifted, roundShift_eq]
  have small : mantissa / 2 ^ shift < 2 ^ (format.fractionBits + 1) := by
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add]
    exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have steps : format.minExponent + ((target - format.minExponent).toNat : Int) = target := by
    omega
  have low : format.gridValue (format.roundMagnitude .down mantissa exponent) =
      (mantissa / 2 ^ shift : Nat) * (2 : ℝ) ^ target := by
    rw [value, format.gridValue_add _ _ bounds.1 bounds.2, steps]
  have high : format.gridValue (format.roundMagnitude .down mantissa exponent + 1) =
      ((mantissa / 2 ^ shift : Nat) + 1) * (2 : ℝ) ^ target := by
    rw [value, Nat.add_assoc, format.gridValue_add _ _ small
      (bounds.2.imp_right fun large => Nat.le_succ_of_le large), steps, Nat.cast_succ]
  have scale : (2 : ℝ) ^ target = 2 ^ shift * (2 : ℝ) ^ exponent := by
    rw [distance, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_natCast, mul_comm]
  have parts : (mantissa : ℝ) =
      (mantissa / 2 ^ shift : Nat) * 2 ^ shift + (mantissa % 2 ^ shift : Nat) := by
    have split := Nat.div_add_mod mantissa (2 ^ shift)
    rw [Nat.mul_comm] at split
    exact_mod_cast split.symm
  have unit : (0 : ℝ) < (2 : ℝ) ^ exponent := zpow_pos two_pos _
  have power : (0 : ℝ) < (2 : ℝ) ^ shift := by positivity
  unfold fractionAbove
  rw [low, high, scale]
  generalize mantissa / 2 ^ shift = quotient at *
  generalize mantissa % 2 ^ shift = remainder at *
  rw [parts]
  field_simp
  ring

private theorem fractionAbove_narrow (target : FloatFormat) (b d M : Nat)
    (narrows : NarrowsBinary32 target b d)
    (nonzero : (FloatFormat.binary32.splitMagnitude M).1 ≠ 0) :
    fractionAbove target
        (target.roundMagnitude .down (FloatFormat.binary32.splitMagnitude M).1
          (FloatFormat.binary32.splitMagnitude M).2)
        (FloatFormat.binary32.gridValue M) =
      ((FloatFormat.binary32.splitMagnitude M).1 % 2 ^ droppedBits b d (M / 2 ^ 23) : Nat) /
        2 ^ droppedBits b d (M / 2 ^ 23) := by
  have fraction := narrows.fraction
  have minimum := narrows.minimum
  have positive := narrows.positive
  have small : M % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  have split : FloatFormat.binary32.splitMagnitude M =
      if M / 2 ^ 23 = 0 then (M % 2 ^ 23, FloatFormat.binary32.minExponent)
      else (2 ^ 23 + M % 2 ^ 23, FloatFormat.binary32.minExponent + (M / 2 ^ 23 - 1 : Nat)) := rfl
  have significand : (FloatFormat.binary32.splitMagnitude M).1 < 2 ^ 24 := by
    rw [split]; split_ifs <;> dsimp only <;> omega
  have exponent : (FloatFormat.binary32.splitMagnitude M).2 =
      FloatFormat.binary32.minExponent + (max (M / 2 ^ 23) 1 - 1 : Nat) := by
    rw [split]
    split_ifs with zero
    · rw [zero]; simp
    · dsimp only; congr 2; omega
  have log : (FloatFormat.binary32.splitMagnitude M).1.log2 ≤ 23 :=
    Nat.lt_succ_iff.1 ((Nat.log2_lt nonzero).2 significand)
  have width := target.fractionBits_pos
  unfold gridValue droppedBits
  by_cases normal : b < M / 2 ^ 23
  · rw [ite_eq_left normal]
    have full : (FloatFormat.binary32.splitMagnitude M).1.log2 = 23 := by
      rw [Nat.log2_eq_iff nonzero, split, ite_eq_right (by omega : M / 2 ^ 23 ≠ 0)]
      dsimp only
      omega
    refine fractionAbove_down target _ _
      ((FloatFormat.binary32.splitMagnitude M).2 + d) d nonzero ?_ rfl positive
    rw [full, exponent, minimum]
    omega
  · rw [ite_eq_right normal]
    refine fractionAbove_down target _ _ target.minExponent _ nonzero ?_ ?_ (by omega)
    · refine (max_eq_right ?_).symm
      rw [exponent, minimum]
      omega
    · rw [exponent, minimum]; omega

/-- The parts of a `binary32` pattern that stands for a finite number. -/
private theorem finite_parts (bits : UInt32) (negative : Bool) (value : ℝ)
    (means : FloatFormat.binary32.meaning bits.toNat = .number negative value) :
    FloatFormat.binary32.magnitudeOf bits.toNat < 0x7f800000 ∧
      negative = decide (2 ^ 31 ≤ bits.toNat) ∧
      value = FloatFormat.binary32.gridValue (FloatFormat.binary32.magnitudeOf bits.toNat) := by
  rw [FloatFormat.binary32.meaning_of_hasInfinity bits.toNat bits.toNat_lt rfl] at means
  split_ifs at means with ones zero
  injection means with sign magnitude
  refine ⟨?_, sign.symm, magnitude.symm⟩
  have field := FloatFormat.binary32.magnitudeOf_div bits.toNat
  have fractionBits : FloatFormat.binary32.fractionBits = 23 := rfl
  have exponentBits : FloatFormat.binary32.core.exponentBits = 8 := rfl
  rw [fractionBits, exponentBits] at field ones
  have below : FloatFormat.binary32.magnitudeOf bits.toNat < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  omega

/-- Rounding `ratio / 2 ^ shift` down to a multiple of `2 ^ -32` loses less than `2 ^ -32`, and
nothing when the ratio is such a multiple. -/
private theorem floor_ratio (ratio shift : Nat) :
    |((ratio * 2 ^ 32 / 2 ^ shift : Nat) : ℝ) / 2 ^ 32 - (ratio : ℝ) / 2 ^ shift| < 1 / 2 ^ 32 ∧
      ∀ count : Nat, (ratio : ℝ) / 2 ^ shift = count / 2 ^ 32 →
        ratio * 2 ^ 32 / 2 ^ shift = count := by
  have power : (0 : ℝ) < 2 ^ shift := by positivity
  constructor
  · have parts := Nat.div_add_mod (ratio * 2 ^ 32) (2 ^ shift)
    have rest : ratio * 2 ^ 32 % 2 ^ shift < 2 ^ shift := Nat.mod_lt _ (Nat.two_pow_pos _)
    generalize ratio * 2 ^ 32 / 2 ^ shift = count at parts ⊢
    generalize ratio * 2 ^ 32 % 2 ^ shift = remainder at parts rest
    have exact : (2 : ℝ) ^ shift * count + remainder = ratio * 2 ^ 32 := by exact_mod_cast parts
    have less : (remainder : ℝ) < 2 ^ shift := by exact_mod_cast rest
    have difference : (count : ℝ) / 2 ^ 32 - ratio / 2 ^ shift =
        -(remainder / 2 ^ shift) / 2 ^ 32 := by
      field_simp
      linear_combination exact
    rw [difference, abs_div, abs_neg,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) power.le),
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 32)]
    exact div_lt_div_of_pos_right ((div_lt_one power).2 less) (by positivity)
  · intro count equal
    rw [div_eq_div_iff power.ne' (by positivity)] at equal
    have natural : ratio * 2 ^ 32 = count * 2 ^ shift := by exact_mod_cast equal
    rw [natural, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

private theorem mem_image_range (count : Nat) (small : count ≤ 2 ^ 32) (word : UInt32) :
    word ∈ (Finset.range count).image UInt32.ofNat ↔ word.toNat < count := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨number, inside, rfl⟩
    rw [Finset.mem_range] at inside
    rwa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  · intro inside
    exact ⟨word.toNat, Finset.mem_range.2 inside, UInt32.ofNat_toNat⟩

private theorem card_image_range (count : Nat) (small : count ≤ 2 ^ 32) :
    ((Finset.range count).image UInt32.ofNat).card = count := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro first firstInside second secondInside equal
  rw [Finset.coe_range, Set.mem_Iio] at firstInside secondInside
  have numbers := congrArg UInt32.toNat equal
  rwa [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at numbers

theorem roundsInProportion_of_computes {target : FloatFormat} {b d : Nat} {program : Program}
    (narrows : NarrowsBinary32 target b d)
    (computes : ComputesStochasticRounding target b d program) :
    RoundsInProportion target program := by
  intro bits negative value below meaning rounded finite
  obtain ⟨finiteInput, sign, magnitude⟩ := finite_parts bits negative value meaning
  set M := FloatFormat.binary32.magnitudeOf bits.toNat with MValue
  have belowValue : below = target.roundMagnitude .down (FloatFormat.binary32.splitMagnitude M).1
      (FloatFormat.binary32.splitMagnitude M).2 := by
    have other := target.isRounded_roundMagnitude .down
      (FloatFormat.binary32.splitMagnitude M).1 (FloatFormat.binary32.splitMagnitude M).2
    change target.IsRounded .down (FloatFormat.binary32.gridValue M) _ at other
    rw [← magnitude] at other
    exact le_antisymm (target.isRounded_down_le value _ _ rounded.1 other.2)
      (target.isRounded_down_le value _ _ other.1 rounded.2)
  have countSmall : awayCount b d M ≤ 2 ^ 32 := (awayCount_lt b d M).le
  refine ⟨(Finset.range (awayCount b d M)).image UInt32.ofNat, ?_, ?_⟩
  · intro random
    obtain ⟨result, ran, equal⟩ := computes bits random
    refine ⟨result, ran, ?_⟩
    have limited : target.limitMagnitude .up .special (below + 1) = below + 1 := by
      unfold limitMagnitude
      split_ifs with inside saturates
      · rfl
      · exact absurd saturates (by decide)
      · rw [← maxFiniteMagnitude_succ]; omega
    rw [equal, ← sign, ← MValue]
    congr 1
    unfold stochasticMagnitude
    dsimp only
    rw [← belowValue, ite_eq_right (by omega : ¬0x7f800000 < M),
      ite_eq_right (by omega : ¬target.maxFiniteMagnitude + 1 ≤ below), limited]
    by_cases away : random.toNat < awayCount b d M
    · rw [ite_eq_left away, ite_eq_left ((mem_image_range _ countSmall random).2 away)]
    · rw [ite_eq_right away, ite_eq_right (mt (mem_image_range _ countSmall random).1 away),
        Nat.add_zero]
  rw [card_image_range _ countSmall]
  by_cases nonzero : (FloatFormat.binary32.splitMagnitude M).1 = 0
  · have zeroValue : value = 0 := by
      rw [magnitude, gridValue, nonzero, Nat.cast_zero, zero_mul]
    have belowZero : below = 0 := by
      rw [belowValue, nonzero]; rfl
    have count : awayCount b d M = 0 := by
      unfold awayCount; rw [nonzero]; simp
    have none : fractionAbove target below value = 0 := by
      unfold fractionAbove
      rw [belowZero, zeroValue, target.gridValue_zero]; simp
    rw [none, count]
    refine ⟨by norm_num, fun other equal => ?_⟩
    have zero : (other : ℝ) = 0 := by
      have flipped := equal.symm
      rw [div_eq_zero_iff] at flipped
      exact flipped.resolve_right (by norm_num)
    exact_mod_cast zero.symm
  have dropped := fractionAbove_narrow target b d M narrows nonzero
  rw [← belowValue, ← magnitude] at dropped
  rw [dropped]
  exact floor_ratio _ _

theorem keepsSpecials_of_computes {target : FloatFormat} {b d : Nat} {program : Program}
    (narrows : NarrowsBinary32 target b d)
    (computes : ComputesStochasticRounding target b d program) :
    KeepsSpecials target program := by
  intro bits random
  obtain ⟨result, ran, equal⟩ := computes bits random
  have inside : bits.toNat < 2 ^ FloatFormat.binary32.width := bits.toNat_lt
  set M := FloatFormat.binary32.magnitudeOf bits.toNat with MValue
  set below := target.roundMagnitude .down (FloatFormat.binary32.splitMagnitude M).1
    (FloatFormat.binary32.splitMagnitude M).2 with belowValue
  have low := target.isRounded_roundMagnitude .down
    (FloatFormat.binary32.splitMagnitude M).1 (FloatFormat.binary32.splitMagnitude M).2
  change target.IsRounded .down (FloatFormat.binary32.gridValue M) below at low
  have field := FloatFormat.binary32.magnitudeOf_div bits.toNat
  have fraction := FloatFormat.binary32.magnitudeOf_mod bits.toNat
  rw [← MValue] at field fraction
  have fractionBits : FloatFormat.binary32.fractionBits = 23 := rfl
  have exponentBits : FloatFormat.binary32.core.exponentBits = 8 := rfl
  rw [fractionBits, exponentBits] at field
  rw [fractionBits] at fraction
  have nanBound : target.maxFiniteMagnitude + 1 ≤ target.nanMagnitude := by
    rw [maxFiniteMagnitude_succ]; exact specialMagnitude_le_nanMagnitude target
  have nan : ∀ negative, target.IsNaN (target.withSign negative target.nanMagnitude) := by
    intro negative
    have own : target.magnitudeOf target.nanMagnitude = target.nanMagnitude :=
      Nat.mod_eq_of_lt target.nanMagnitude_lt
    have unsigned := target.isNaN_nanMagnitude
    unfold IsNaN at unsigned ⊢
    rw [target.magnitudeOf_withSign _ _ target.nanMagnitude_lt]
    rwa [own] at unsigned
  have atInfinity : M = 0x7f800000 → target.maxFiniteMagnitude + 1 ≤ below := by
    intro infinite
    have narrow := roundMagnitude_narrow .binary32 target b d narrows.fraction narrows.minimum
      narrows.positive .down 0x7f800000
    have normal : b < 0x7f800000 / 2 ^ FloatFormat.binary32.fractionBits := by
      rw [fractionBits]; have := narrows.bias; omega
    rw [ite_eq_left normal, roundShift_eq] at narrow
    rw [belowValue, infinite, narrow]
    exact narrows.infinity
  have overflow : ∀ negative : Bool,
      result.toNat = target.withSign negative (target.maxFiniteMagnitude + 1) →
        if target.hasInfinity then
          result.toNat = target.withSign negative target.infinityMagnitude
        else target.IsNaN result.toNat := by
    intro negative value
    have special := maxFiniteMagnitude_succ target
    unfold specialMagnitude at special
    split_ifs with infinite
    · rw [ite_eq_left infinite] at special
      rw [← special]; exact value
    · rw [ite_eq_right infinite] at special
      rw [value, special]
      exact nan _
  unfold stochasticMagnitude at equal
  dsimp only at equal
  rw [← belowValue] at equal
  refine ⟨result, ⟨ran, ?_⟩, ?_⟩
  · rw [equal]
    refine target.withSign_lt _ _ (lt_of_le_of_lt ?_ target.nanMagnitude_lt)
    split_ifs
    · exact le_rfl
    · exact nanBound
    · omega
    · omega
  dsimp only
  rw [FloatFormat.binary32.meaning_of_hasInfinity bits.toNat inside rfl, fractionBits,
    exponentBits]
  by_cases ones : bits.toNat / 2 ^ 23 % 2 ^ 8 = 2 ^ 8 - 1
  · rw [ite_eq_left ones]
    by_cases zero : bits.toNat % 2 ^ 23 = 0
    · rw [ite_eq_left zero]
      have infinite : M = 0x7f800000 := by omega
      rw [ite_eq_right (by omega), ite_eq_left (atInfinity infinite)] at equal
      exact overflow _ equal
    · rw [ite_eq_right zero]
      have above : 0x7f800000 < M := by omega
      rw [ite_eq_left above] at equal
      dsimp only
      rw [equal]
      exact nan _
  · rw [ite_eq_right ones]
    intro large
    have finite : ¬0x7f800000 < M := by omega
    have above : target.maxFiniteMagnitude + 1 ≤ below :=
      target.isRounded_down_le _ _ _ large low.2
    rw [ite_eq_right finite, ite_eq_left above] at equal
    exact overflow _ equal

end ArcModel.Workaround
