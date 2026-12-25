module

public import ArcModel.IntegerRounding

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
  intro source _ mode signed width standard bits _ negative mantissa exponent _
  dsimp only
  have order := integerMin_le_integerMax signed width
  refine ⟨?_, ?_, ?_, ?_,
    integerValue_integerBits signed width standard _ (isInRange_clamp signed width _)⟩
  swap
  · intro inside
    unfold IsInRange at inside
    unfold clamp
    omega
  swap
  · intro under
    unfold clamp
    omega
  swap
  · intro beyond
    unfold clamp
    omega
  rw [roundToInteger_eq]
  have bounds := roundedMagnitude_bounds (mode.onMagnitude negative) mantissa exponent
  dsimp only at bounds
  generalize (if 0 ≤ exponent then mantissa <<< exponent.toNat
    else roundShift (mode.onMagnitude negative) mantissa (-exponent).toNat) = magnitude at bounds ⊢
  have nonneg : (0 : ℝ) ≤ mantissa * (2 : ℝ) ^ exponent :=
    mul_nonneg (Nat.cast_nonneg _) (zpow_pos two_pos _).le
  generalize (mantissa : ℝ) * (2 : ℝ) ^ exponent = size at bounds nonneg ⊢
  have whole : (0 : ℝ) ≤ magnitude := Nat.cast_nonneg _
  unfold IsRoundedInteger signedInteger
  cases mode <;> cases negative <;>
    simp only [RoundingMode.onMagnitude, Bool.false_eq_true, ite_false, ite_true, one_mul,
      neg_one_mul, Int.cast_neg, Int.cast_natCast] at bounds ⊢
  · exact ⟨bounds.1, fun half => (Int.even_natCast _).2 (bounds.2 half)⟩
  · rw [neg_sub_neg, abs_sub_comm]
    exact ⟨bounds.1, fun half => ((Int.even_natCast _).2 (bounds.2 half)).neg⟩
  · rw [ite_eq_left nonneg, eq_comm, Int.floor_eq_iff]
    exact_mod_cast bounds
  · split_ifs with zero
    · have none : size = 0 := by linarith
      have empty : magnitude = 0 := by
        have : (magnitude : ℝ) ≤ 0 := none ▸ bounds.1
        exact_mod_cast le_antisymm this whole
      rw [none, empty, neg_zero, Int.floor_zero, Nat.cast_zero, neg_zero]
    · rw [Int.ceil_neg, neg_inj, eq_comm, Int.floor_eq_iff]
      exact_mod_cast bounds
  · rw [eq_comm, Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [Int.cast_natCast]
      linarith [bounds.2]
    · rw [Int.cast_natCast]
      exact bounds.1
  · rw [Int.ceil_neg, neg_inj, eq_comm, Int.floor_eq_iff]
    exact_mod_cast bounds
  · rw [eq_comm, Int.floor_eq_iff]
    exact_mod_cast bounds
  · rw [Int.floor_neg, neg_inj, eq_comm, Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [Int.cast_natCast]
      linarith [bounds.2]
    · rw [Int.cast_natCast]
      exact bounds.1
