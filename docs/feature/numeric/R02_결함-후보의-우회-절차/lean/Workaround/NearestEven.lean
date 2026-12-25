module

public import Mathlib.Tactic
public import ArcModel.RoundingCorrect
public import ArcModel.FormatFields
public import ArcModel.SignedMagnitude
public import Workaround.Correctness
public import Workaround.Execution

public section

/-! Rounding to nearest, ties to even, with words, and what a program that does so has to give. -/

namespace ArcModel.Workaround

open ArcModel FloatFormat

private theorem roundShift_nearestEven_add (x k : Nat) (positive : 0 < k) :
    (x + (2 ^ (k - 1) - 1) + x / 2 ^ k % 2) / 2 ^ k = roundShift .nearestEven x k := by
  rw [roundShift_eq]
  dsimp only
  have double : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have half : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
  have parts := Nat.div_add_mod x (2 ^ k)
  have small : x % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos _)
  set q := x / 2 ^ k
  set r := x % 2 ^ k
  set h := 2 ^ (k - 1)
  have rearranged : x + (h - 1) + q % 2 = 2 ^ k * q + (r + (h - 1) + q % 2) := by omega
  rw [rearranged, Nat.mul_add_div (Nat.two_pow_pos k)]
  split_ifs with keep
  · rw [Nat.div_eq_of_lt (by omega), Nat.add_zero]
  · have one : (r + (h - 1) + q % 2) / 2 ^ k = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [one]

/-- The words of `roundOff` hold `word / 2 ^ amount` rounded to nearest, ties to even. -/
theorem toNat_roundOff {word amount quotient odd less half lessHalf sum raised result : UInt32}
    {k : Nat} (amountValue : amount.toNat = k) (positive : 0 < k) (small : k < 32)
    (bounded : word.toNat + 2 ^ (k - 1) < 2 ^ 32)
    (h1 : quotient = word >>> amount) (h2 : odd = quotient &&& 1) (h3 : less = amount - 1)
    (h4 : half = 1 <<< less) (h5 : lessHalf = half - 1) (h6 : sum = word + lessHalf)
    (h7 : raised = sum + odd) (h8 : result = raised >>> amount) :
    result.toNat = roundShift .nearestEven word.toNat k := by
  have q : quotient.toNat = word.toNat / 2 ^ k := by
    rw [toNat_shiftRight_lt h1 (by omega), amountValue]
  have o : odd.toNat = word.toNat / 2 ^ k % 2 := by
    rw [h2, toNat_and_mask _ 1 _ rfl, q, pow_one]
  have l : less.toNat = k - 1 := by
    rw [toNat_sub_le h3 (by rw [UInt32.toNat_one]; omega), amountValue, UInt32.toNat_one]
  have halfBound : 2 ^ (k - 1) < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have halfPositive : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
  have hv : half.toNat = 2 ^ (k - 1) := by
    rw [h4, UInt32.toNat_shiftLeft, l, Nat.mod_eq_of_lt (show k - 1 < 32 by omega),
      UInt32.toNat_one, Nat.one_shiftLeft, Nat.mod_eq_of_lt halfBound]
  have lh : lessHalf.toNat = 2 ^ (k - 1) - 1 := by
    rw [toNat_sub_le h5 (by rw [UInt32.toNat_one, hv]; omega), hv, UInt32.toNat_one]
  have sv : sum.toNat = word.toNat + (2 ^ (k - 1) - 1) := by
    rw [h6, UInt32.toNat_add, lh, Nat.mod_eq_of_lt (by omega)]
  have rv : raised.toNat = word.toNat + (2 ^ (k - 1) - 1) + word.toNat / 2 ^ k % 2 := by
    rw [h7, UInt32.toNat_add, sv, o, Nat.mod_eq_of_lt (by omega)]
  rw [toNat_shiftRight_lt h8 (by omega), amountValue, rv, roundShift_nearestEven_add _ _ positive]

theorem roundShift_le (x k bound : Nat) (r : MagnitudeRounding) (below : x ≤ bound * 2 ^ k) :
    roundShift r x k ≤ bound := by
  have quotient : x / 2 ^ k ≤ bound := Nat.div_le_of_le_mul (by rwa [mul_comm])
  have top : x / 2 ^ k = bound → x % 2 ^ k = 0 := by
    intro equal
    have parts := Nat.div_add_mod x (2 ^ k)
    rw [equal, mul_comm] at parts
    omega
  have positive : 0 < 2 ^ k := Nat.two_pow_pos _
  rw [roundShift_eq]
  by_cases equal : x / 2 ^ k = bound
  · have none := top equal
    cases r <;> dsimp only <;> (try split_ifs) <;> omega
  · cases r <;> dsimp only <;> (try split_ifs) <;> omega

/-- Less than half of the last place is dropped. -/
theorem roundShift_of_lt_half (x s : Nat) (positive : 0 < s) (small : x < 2 ^ (s - 1)) :
    roundShift .nearestEven x s = 0 := by
  have double : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [roundShift_eq]
  dsimp only
  rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), ite_eq_left (Or.inl (by omega))]

/-- What a program that rounds to nearest has to do with the magnitude bits of its input. -/
theorem roundsToNearest_of_magnitude (source target : FloatFormat) (program : Program)
    (sourceInfinity : source.hasInfinity = true) (targetInfinity : target.hasInfinity = true)
    (computes : ∀ bits : UInt32, bits.toNat < 2 ^ source.width → ∃ result,
      program.run [bits] = some [result] ∧ result.toNat =
        target.withSign (decide (2 ^ (source.width - 1) ≤ bits.toNat))
          (if source.infinityMagnitude < source.magnitudeOf bits.toNat then target.nanMagnitude
           else if source.magnitudeOf bits.toNat = source.infinityMagnitude then
             target.infinityMagnitude
           else target.limitMagnitude .nearestEven .special
             (target.roundMagnitude .nearestEven
               (source.splitMagnitude (source.magnitudeOf bits.toNat)).1
               (source.splitMagnitude (source.magnitudeOf bits.toNat)).2))) :
    RoundsToNearest source target program := by
  intro bits inside
  obtain ⟨result, ran, value⟩ := computes bits inside
  have infinityBound : target.infinityMagnitude ≤ target.nanMagnitude := by
    rw [nanMagnitude, ite_eq_left targetInfinity]
    exact Nat.le_add_right _ _
  have maxBound : target.maxFiniteMagnitude ≤ target.nanMagnitude := by
    rw [maxFiniteMagnitude, ite_eq_left targetInfinity]
    exact le_trans (Nat.sub_le _ _) infinityBound
  have special : target.specialMagnitude = target.infinityMagnitude := by
    rw [specialMagnitude, ite_eq_left targetInfinity]
  have limited : ∀ m, target.limitMagnitude .nearestEven .special m ≤ target.nanMagnitude := by
    intro m
    unfold limitMagnitude
    split_ifs with h h'
    · exact le_trans h maxBound
    · exact maxBound
    · rw [special]; exact infinityBound
  refine ⟨result, ran, ?_, ?_⟩
  · rw [value]
    refine target.withSign_lt _ _ (lt_of_le_of_lt ?_ target.nanMagnitude_lt)
    split_ifs
    · exact le_rfl
    · exact infinityBound
    · exact limited _
  have fieldEq := source.magnitudeOf_div bits.toNat
  have fraction := source.magnitudeOf_mod bits.toNat
  have parts := Nat.div_add_mod (source.magnitudeOf bits.toNat) (2 ^ source.fractionBits)
  rw [fieldEq, fraction] at parts
  have fieldSmall : bits.toNat / 2 ^ source.fractionBits % 2 ^ source.core.exponentBits <
      2 ^ source.core.exponentBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have fractionSmall : bits.toNat % 2 ^ source.fractionBits < 2 ^ source.fractionBits :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  have infinity : source.infinityMagnitude =
      2 ^ source.fractionBits * (2 ^ source.core.exponentBits - 1) := by
    rw [infinityMagnitude, mul_comm]
  have compare : (source.infinityMagnitude < source.magnitudeOf bits.toNat ↔
        bits.toNat / 2 ^ source.fractionBits % 2 ^ source.core.exponentBits =
          2 ^ source.core.exponentBits - 1 ∧ bits.toNat % 2 ^ source.fractionBits ≠ 0) ∧
      (source.magnitudeOf bits.toNat = source.infinityMagnitude ↔
        bits.toNat / 2 ^ source.fractionBits % 2 ^ source.core.exponentBits =
          2 ^ source.core.exponentBits - 1 ∧ bits.toNat % 2 ^ source.fractionBits = 0) := by
    rw [← parts, infinity]
    set field := bits.toNat / 2 ^ source.fractionBits % 2 ^ source.core.exponentBits
    set frac := bits.toNat % 2 ^ source.fractionBits
    have positive : 0 < 2 ^ source.core.exponentBits := Nat.two_pow_pos _
    set fields := 2 ^ source.core.exponentBits
    set step := 2 ^ source.fractionBits
    by_cases top : field = fields - 1
    · rw [top]; omega
    · have less : step * field + step ≤ step * (fields - 1) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
  rw [source.meaning_of_hasInfinity _ inside sourceInfinity]
  by_cases ones : bits.toNat / 2 ^ source.fractionBits % 2 ^ source.core.exponentBits =
      2 ^ source.core.exponentBits - 1
  · rw [ite_eq_left ones]
    by_cases zero : bits.toNat % 2 ^ source.fractionBits = 0
    · have equal := compare.2.2 ⟨ones, zero⟩
      have notAbove : ¬source.infinityMagnitude < source.magnitudeOf bits.toNat := by omega
      rw [ite_eq_right notAbove, ite_eq_left equal] at value
      rw [ite_eq_left zero]
      exact value
    · have above := compare.1.2 ⟨ones, zero⟩
      rw [ite_eq_left above] at value
      rw [ite_eq_right zero]
      change target.IsNaN result.toNat
      have nan := target.isNaN_nanMagnitude
      unfold IsNaN at nan ⊢
      rw [value, target.magnitudeOf_withSign _ _ target.nanMagnitude_lt]
      have own : target.magnitudeOf target.nanMagnitude = target.nanMagnitude :=
        Nat.mod_eq_of_lt target.nanMagnitude_lt
      rwa [own] at nan
  · rw [ite_eq_right ones]
    have notAbove : ¬source.infinityMagnitude < source.magnitudeOf bits.toNat :=
      fun h => ones (compare.1.1 h).1
    have notEqual : source.magnitudeOf bits.toNat ≠ source.infinityMagnitude :=
      fun h => ones (compare.2.1 h).1
    rw [ite_eq_right notAbove, ite_eq_right notEqual] at value
    exact ⟨_, target.isRounded_roundMagnitude .nearestEven _ _, value⟩

end ArcModel.Workaround
