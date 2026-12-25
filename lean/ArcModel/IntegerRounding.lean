module

public import ArcModel.RoundingCorrect
public import ArcModel.Conversion

public section

/-! Rounding `mantissa * 2 ^ exponent` to an integer, and the bits of an integer. -/

namespace ArcModel

/-- The nonnegative integer that `roundToInteger` gives its sign to. -/
theorem roundToInteger_eq (mode : RoundingMode) (negative : Bool) (mantissa : Nat)
    (exponent : Int) :
    roundToInteger mode negative mantissa exponent =
      signedInteger negative
        (if 0 ≤ exponent then mantissa <<< exponent.toNat
          else roundShift (mode.onMagnitude negative) mantissa (-exponent).toNat) := rfl

theorem roundedMagnitude_bounds (rounding : MagnitudeRounding) (mantissa : Nat) (exponent : Int) :
    let magnitude : Nat :=
      if 0 ≤ exponent then mantissa <<< exponent.toNat
      else roundShift rounding mantissa (-exponent).toNat
    let value : ℝ := mantissa * (2 : ℝ) ^ exponent
    match rounding with
    | .down => (magnitude : ℝ) ≤ value ∧ value < magnitude + 1
    | .up => value ≤ magnitude ∧ (magnitude : ℝ) < value + 1
    | .nearestEven =>
        |value - magnitude| ≤ 1 / 2 ∧ (|value - magnitude| = 1 / 2 → Even magnitude) := by
  intro magnitude value
  by_cases whole : 0 ≤ exponent
  · have exact : (magnitude : ℝ) = value := by
      simp only [magnitude, value, ite_eq_left whole, Nat.shiftLeft_eq]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg whole]
    cases rounding
    · dsimp only
      rw [exact, sub_self, abs_zero]
      exact ⟨by norm_num, fun half => by norm_num at half⟩
    · dsimp only
      rw [exact]
      exact ⟨le_rfl, lt_add_one _⟩
    · dsimp only
      rw [exact]
      exact ⟨le_rfl, lt_add_one _⟩
  set shift := (-exponent).toNat with shiftValue
  set quotient := mantissa / 2 ^ shift with quotientValue
  set remainder := mantissa % 2 ^ shift with remainderValue
  have positive : (0 : ℝ) < (2 : ℝ) ^ shift := pow_pos two_pos _
  set part : ℝ := remainder / (2 : ℝ) ^ shift with partValue
  have partNonneg : 0 ≤ part := div_nonneg (Nat.cast_nonneg _) positive.le
  have partSmall : part < 1 := by
    rw [partValue, div_lt_one positive]
    exact_mod_cast (show remainder < 2 ^ shift from Nat.mod_lt _ (Nat.two_pow_pos _))
  have split : value = quotient + part := by
    have parts := Nat.div_add_mod mantissa (2 ^ shift)
    rw [← quotientValue, ← remainderValue] at parts
    have real : (mantissa : ℝ) = (2 : ℝ) ^ shift * quotient + remainder := by
      exact_mod_cast parts.symm
    have inverse : (2 : ℝ) ^ exponent = ((2 : ℝ) ^ shift)⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]
      congr 1
      omega
    change (mantissa : ℝ) * (2 : ℝ) ^ exponent = _
    rw [inverse, real, partValue]
    field_simp
  have rounded : magnitude = roundShift rounding mantissa shift := by
    simp only [magnitude, ite_eq_right whole, ← shiftValue]
  have twice : 2 * (remainder : ℝ) = 2 * part * (2 : ℝ) ^ shift := by
    rw [partValue]
    field_simp
  rw [rounded, roundShift_eq, ← quotientValue, ← remainderValue]
  cases rounding with
  | down =>
    dsimp only
    rw [split]
    exact ⟨by linarith, by linarith⟩
  | up =>
    dsimp only
    rw [split]
    split_ifs with zero
    · have none : part = 0 := by rw [partValue, zero, Nat.cast_zero, zero_div]
      exact ⟨by linarith, by linarith⟩
    · have some : 0 < part := by
        rw [partValue]
        exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero zero) positive
      rw [Nat.cast_add, Nat.cast_one]
      exact ⟨by linarith, by linarith⟩
  | nearestEven =>
    dsimp only
    rw [split]
    split_ifs with stays
    · have atMost : 2 * (remainder : ℝ) ≤ (2 : ℝ) ^ shift := by
        exact_mod_cast (show 2 * remainder ≤ 2 ^ shift by omega)
      have small : part ≤ 1 / 2 := by
        rw [partValue, div_le_iff₀ positive]
        linarith
      rw [add_sub_cancel_left, abs_of_nonneg partNonneg]
      refine ⟨small, fun half => ?_⟩
      have halfway : 2 * remainder = 2 ^ shift := by
        have real : 2 * (remainder : ℝ) = (2 : ℝ) ^ shift := by
          rw [twice, half]
          ring
        exact_mod_cast real
      exact Nat.even_iff.2 (by omega)
    · have atLeast : (2 : ℝ) ^ shift ≤ 2 * (remainder : ℝ) := by
        exact_mod_cast (show 2 ^ shift ≤ 2 * remainder by omega)
      have large : 1 / 2 ≤ part := by
        rw [partValue, le_div_iff₀ positive]
        linarith
      have distance : |(quotient : ℝ) + part - ((quotient + 1 : Nat) : ℝ)| = 1 - part := by
        rw [abs_sub_comm, Nat.cast_add, Nat.cast_one, abs_of_nonneg (by linarith)]
        ring
      rw [distance]
      refine ⟨by linarith, fun half => ?_⟩
      have halfway : 2 * remainder = 2 ^ shift := by
        have real : 2 * (remainder : ℝ) = (2 : ℝ) ^ shift := by
          rw [twice, show part = 1 / 2 by linarith]
          ring
        exact_mod_cast real
      exact Nat.even_iff.2 (by omega)

theorem integerMin_le_integerMax (signed : Bool) (width : Nat) :
    integerMin signed width ≤ integerMax signed width := by
  have half : (1 : Int) ≤ 2 ^ (width - 1) := one_le_pow₀ one_le_two
  have full : (1 : Int) ≤ 2 ^ width := one_le_pow₀ one_le_two
  unfold integerMin integerMax
  split <;> omega

theorem isInRange_clamp (signed : Bool) (width : Nat) (value : Int) :
    IsInRange signed width (clamp signed width value) := by
  have order := integerMin_le_integerMax signed width
  unfold IsInRange clamp
  omega

theorem integerValue_integerBits (signed : Bool) (width : Nat) (standard : width ∈ [8, 16, 32, 64])
    (value : Int) (inside : IsInRange signed width value) :
    integerValue signed width (integerBits width value) = value := by
  unfold IsInRange integerMin integerMax at inside
  unfold integerValue integerBits
  simp only [List.mem_cons, List.not_mem_nil, or_false] at standard
  rcases standard with rfl | rfl | rfl | rfl <;> cases signed <;>
    norm_num at inside ⊢ <;> omega

end ArcModel
