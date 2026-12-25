module

public import Mathlib.Tactic
public import ArcModel.RoundingCorrect
public import ArcModel.GridValue

public section

/-! Rounding a magnitude of one format to a format with fewer fraction bits and no larger a bias, as
one shift of its bits. -/

namespace ArcModel.Workaround

open ArcModel FloatFormat

private theorem roundShift_add_multiple (r : MagnitudeRounding) (k x d t : Nat)
    (positive : 0 < t) :
    roundShift r (k * 2 ^ (t + d) + x) d = k * 2 ^ t + roundShift r x d := by
  have split : k * 2 ^ (t + d) + x = 2 ^ d * (k * 2 ^ t) + x := by rw [pow_add]; ring
  have quotient : (k * 2 ^ (t + d) + x) / 2 ^ d = k * 2 ^ t + x / 2 ^ d := by
    rw [split, Nat.mul_add_div (Nat.two_pow_pos d)]
  have remainder : (k * 2 ^ (t + d) + x) % 2 ^ d = x % 2 ^ d := by
    rw [split, Nat.mul_add_mod]
  have even : (k * 2 ^ t + x / 2 ^ d) % 2 = x / 2 ^ d % 2 := by
    have two : k * 2 ^ t % 2 = 0 := by
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
      rw [pow_succ, ← mul_assoc, Nat.mul_mod_left]
    omega
  rw [roundShift_eq, roundShift_eq]
  cases r <;> dsimp only <;> simp only [quotient, remainder, even] <;> split_ifs <;> omega

/-- Rounding a `source` magnitude to `target`, which has `d` fewer fraction bits and a bias that is
`b` smaller, drops `d` bits of the rebased magnitude, and more of the significand below the smallest
normal number of `target`. -/
theorem roundMagnitude_narrow (source target : FloatFormat) (b d : Nat)
    (fraction : source.fractionBits = target.fractionBits + d)
    (minimum : target.minExponent = source.minExponent + b + d) (positive : 0 < d)
    (r : MagnitudeRounding) (M : Nat) :
    target.roundMagnitude r (source.splitMagnitude M).1 (source.splitMagnitude M).2 =
      if b < M / 2 ^ source.fractionBits then
        roundShift r (M - b * 2 ^ source.fractionBits) d
      else roundShift r (source.splitMagnitude M).1
        (d + b + 1 - max (M / 2 ^ source.fractionBits) 1) := by
  set s := source.fractionBits with sValue
  set t := target.fractionBits with tValue
  have tPositive : 0 < t := target.fractionBits_pos
  set field := M / 2 ^ s with fieldValue
  set frac := M % 2 ^ s with fracValue
  have fracSmall : frac < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos _)
  have parts : M = field * 2 ^ s + frac := by
    rw [mul_comm]; exact (Nat.div_add_mod M (2 ^ s)).symm
  have split : source.splitMagnitude M =
      if field = 0 then (frac, source.minExponent)
      else (2 ^ s + frac, source.minExponent + (field - 1 : Nat)) := by
    conv_lhs => rw [parts]
    exact source.splitMagnitude_parts field frac fracSmall
  by_cases normal : b < field
  · have nonzeroField : field ≠ 0 := by omega
    rw [ite_eq_left normal, split, ite_eq_right nonzeroField]
    dsimp only
    have nonzero : 2 ^ s + frac ≠ 0 := by have := Nat.two_pow_pos s; omega
    have log : (2 ^ s + frac).log2 = s := by
      rw [Nat.log2_eq_iff nonzero, pow_succ]; omega
    have targetValue : source.minExponent + d + field - 1 =
        max ((2 ^ s + frac).log2 + (source.minExponent + (field - 1 : Nat)) - t)
          target.minExponent := by
      rw [log, minimum]; omega
    rw [target.roundMagnitude_of_ne_zero r _ _ nonzero _ targetValue,
      ite_eq_right (by omega)]
    have steps : (source.minExponent + d + field - 1 - target.minExponent).toNat =
        field - 1 - b := by rw [minimum]; omega
    have shift : (source.minExponent + d + field - 1 -
        (source.minExponent + (field - 1 : Nat))).toNat = d := by omega
    have rebased : M - b * 2 ^ s = (field - 1 - b) * 2 ^ (t + d) + (2 ^ s + frac) := by
      have : field * 2 ^ s = b * 2 ^ s + ((field - 1 - b) * 2 ^ s + 2 ^ s) := by
        conv_lhs => rw [show field = b + (field - 1 - b + 1) by omega]
        ring
      rw [← fraction]
      omega
    rw [steps, shift, ← tValue, rebased, roundShift_add_multiple r _ _ _ _ tPositive]
  · rw [ite_eq_right normal]
    by_cases zero : (source.splitMagnitude M).1 = 0
    · rw [zero, roundMagnitude, ite_eq_left rfl, roundShift_eq]
      cases r <;> simp
    have significand : (source.splitMagnitude M).1 < 2 ^ (s + 1) := by
      rw [split, pow_succ]; split_ifs <;> dsimp only <;> omega
    have exponent : (source.splitMagnitude M).2 =
        source.minExponent + (max field 1 - 1 : Nat) := by
      rw [split]
      split_ifs with h
      · simp [h]
      · dsimp only; congr 2; omega
    have log : (source.splitMagnitude M).1.log2 ≤ s :=
      Nat.lt_succ_iff.1 ((Nat.log2_lt zero).2 significand)
    have targetValue : target.minExponent =
        max ((source.splitMagnitude M).1.log2 + (source.splitMagnitude M).2 - t)
          target.minExponent := by
      refine (max_eq_right ?_).symm
      have top : max field 1 - 1 + 1 ≤ b ∨ b = 0 ∧ field = 0 := by
        clear_value field
        rcases Nat.eq_zero_or_pos b with hb | hb
        · exact Or.inr ⟨hb, by omega⟩
        · left
          have : max field 1 ≤ b := max_le (by omega) hb
          have : 1 ≤ max field 1 := le_max_right _ _
          omega
      rw [exponent, minimum]
      rcases top with top | ⟨hb, hf⟩
      · omega
      · have none : max field 1 - 1 = 0 := by omega
        rw [none]; omega
    rw [target.roundMagnitude_of_ne_zero r _ _ zero _ targetValue,
      ite_eq_right (by rw [exponent, minimum]; omega)]
    have shift : (target.minExponent - (source.splitMagnitude M).2).toNat =
        d + b + 1 - max field 1 := by
      rw [exponent, minimum]; omega
    rw [shift, sub_self]
    simp

/-- With the same bias, the whole magnitude is shifted, subnormal numbers included. -/
theorem roundMagnitude_narrow_same_bias (source target : FloatFormat) (d : Nat)
    (fraction : source.fractionBits = target.fractionBits + d)
    (minimum : target.minExponent = source.minExponent + d) (positive : 0 < d)
    (r : MagnitudeRounding) (M : Nat) :
    target.roundMagnitude r (source.splitMagnitude M).1 (source.splitMagnitude M).2 =
      roundShift r M d := by
  rw [roundMagnitude_narrow source target 0 d fraction (by rw [minimum]; simp) positive r M]
  split_ifs with h
  · rw [Nat.zero_mul, Nat.sub_zero]
  · have zero : M / 2 ^ source.fractionBits = 0 := Nat.eq_zero_of_not_pos h
    have low : M < 2 ^ source.fractionBits :=
      (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 zero
    have split : (source.splitMagnitude M).1 = M := by
      unfold splitMagnitude
      dsimp only
      rw [ite_eq_left zero]
      exact Nat.mod_eq_of_lt low
    rw [split, zero, Nat.zero_max, Nat.add_zero, Nat.add_sub_cancel]

end ArcModel.Workaround
