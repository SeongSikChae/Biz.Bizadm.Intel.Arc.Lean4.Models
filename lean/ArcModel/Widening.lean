module

public import ArcModel.RoundingCorrect
public import ArcModel.SignedMagnitude

public section

/-! The numbers of a format that another format has too. -/

namespace ArcModel.FloatFormat

open Float.Model

variable (format narrow wide : FloatFormat)

/-- The first number of a binade is a power of two. -/
theorem gridValue_mul_implicit (field : Nat) (positive : 0 < field) :
    format.gridValue (field * 2 ^ format.fractionBits) =
      (2 : ℝ) ^ ((field : Int) + 1 - 2 ^ (format.core.exponentBits - 1)) := by
  obtain ⟨steps, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  rw [Nat.succ_eq_add_one, Nat.succ_mul, format.gridValue_add steps (2 ^ format.fractionBits)
    (Nat.pow_le_pow_right two_pos (Nat.le_succ _)) (Or.inr le_rfl), Nat.cast_pow,
    Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
  congr 1
  rw [minExponent_eq]
  push_cast
  omega

theorem exists_gridValue_eq (fraction : narrow.fractionBits ≤ wide.fractionBits)
    (exponent : narrow.core.exponentBits ≤ wide.core.exponentBits) (magnitude : Nat) :
    ∃ same, wide.gridValue same = narrow.gridValue magnitude := by
  obtain ⟨steps, significand, -, upper, -, split⟩ := narrow.magnitude_decomposition magnitude
  refine ⟨wide.roundMagnitude .down significand (narrow.minExponent + steps), ?_⟩
  rw [wide.gridValue_roundMagnitude_of_exact, gridValue, split]
  by_cases zero : significand = 0
  · exact Or.inl zero
  refine Or.inr ⟨?_, ?_⟩
  · apply Nat.le_of_lt_succ
    rw [Nat.log2_lt zero]
    exact upper.trans_le (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ fraction))
  · have bias : (2 : Int) ^ (narrow.core.exponentBits - 1) ≤
        2 ^ (wide.core.exponentBits - 1) :=
      pow_le_pow_right₀ one_le_two (Nat.sub_le_sub_right exponent 1)
    rw [minExponent_eq, minExponent_eq]
    omega

theorem exists_finite_gridValue_eq (widening : narrow.IsWidening wide) (magnitude : Nat)
    (finite : magnitude ≤ narrow.maxFiniteMagnitude) :
    ∃ same ≤ wide.maxFiniteMagnitude, wide.gridValue same = narrow.gridValue magnitude := by
  obtain ⟨fraction, infinite, exponent, special⟩ := widening
  obtain ⟨same, equal⟩ := exists_gridValue_eq narrow wide fraction exponent magnitude
  refine ⟨same, ?_, equal⟩
  have fields : ∀ format : FloatFormat, 4 ≤ 2 ^ format.core.exponentBits :=
    fun format => Nat.pow_le_pow_right two_pos format.core.he
  have double : ∀ format : FloatFormat, ((2 ^ format.core.exponentBits : Nat) : Int) =
      2 * 2 ^ (format.core.exponentBits - 1) := by
    intro format
    have positive : format.core.exponentBits = format.core.exponentBits - 1 + 1 := by
      have := format.core.he
      omega
    conv => lhs; rw [positive, Nat.pow_succ]
    push_cast
    ring
  have half : (2 : Int) ≤ 2 ^ (narrow.core.exponentBits - 1) :=
    le_self_pow₀ one_le_two (by
      have := narrow.core.he
      omega)
  have wideFields := fields wide
  have infinity := wide.gridValue_mul_implicit (2 ^ wide.core.exponentBits - 1) (by omega)
  change wide.gridValue wide.infinityMagnitude = _ at infinity
  have below : narrow.gridValue magnitude < wide.gridValue wide.infinityMagnitude := by
    rw [infinity]
    have wideDouble := double wide
    have narrowDouble := double narrow
    have narrowFields := fields narrow
    cases narrowInfinite : narrow.hasInfinity
    · have larger := special.resolve_left (by simp [narrowInfinite])
      have halves : (2 : Int) ^ (narrow.core.exponentBits - 1) * 2 ≤
          2 ^ (wide.core.exponentBits - 1) := by
        rw [← pow_succ]
        refine pow_le_pow_right₀ one_le_two ?_
        have := narrow.core.he
        omega
      have bound := narrow.gridValue_mul_implicit (2 ^ narrow.core.exponentBits) (by omega)
      rw [← narrow.two_pow_width_sub_one] at bound
      have inside : magnitude < 2 ^ (narrow.width - 1) :=
        Nat.lt_of_le_of_lt finite narrow.maxFiniteMagnitude_lt
      refine (narrow.gridValue_strictMono inside).trans_le ?_
      rw [bound]
      exact zpow_le_zpow_right₀ one_le_two (by omega)
    · have halves : (2 : Int) ^ (narrow.core.exponentBits - 1) ≤
          2 ^ (wide.core.exponentBits - 1) :=
        pow_le_pow_right₀ one_le_two (Nat.sub_le_sub_right exponent 1)
      have bound := narrow.gridValue_mul_implicit (2 ^ narrow.core.exponentBits - 1) (by omega)
      change narrow.gridValue narrow.infinityMagnitude = _ at bound
      have inside : magnitude < narrow.infinityMagnitude := by
        rw [maxFiniteMagnitude, ite_eq_left narrowInfinite] at finite
        have : 0 < narrow.infinityMagnitude :=
          Nat.mul_pos (by omega) (Nat.two_pow_pos _)
        omega
      refine (narrow.gridValue_strictMono inside).trans_le ?_
      rw [bound]
      exact zpow_le_zpow_right₀ one_le_two (by omega)
  rw [← equal, wide.gridValue_strictMono.lt_iff_lt] at below
  rw [maxFiniteMagnitude, ite_eq_left infinite]
  omega

end ArcModel.FloatFormat
