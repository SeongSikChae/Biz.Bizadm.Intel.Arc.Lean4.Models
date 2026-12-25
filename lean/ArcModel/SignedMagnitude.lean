module

public import ArcModel.Conversion
public import ArcModel.FormatFields

public section

/-! What the patterns built from a sign and magnitude bits stand for. -/

namespace ArcModel.FloatFormat

open Float.Model

variable (format : FloatFormat)

theorem two_pow_width_sub_one :
    2 ^ (format.width - 1) = 2 ^ format.core.exponentBits * 2 ^ format.fractionBits := by
  rw [width_sub_one, Nat.pow_add]

theorem infinityMagnitude_add :
    format.infinityMagnitude + 2 ^ format.fractionBits = 2 ^ (format.width - 1) := by
  have positive : 0 < 2 ^ format.core.exponentBits := Nat.two_pow_pos _
  rw [two_pow_width_sub_one, infinityMagnitude, ← Nat.succ_mul]
  congr 1
  omega

theorem maxFiniteMagnitude_lt : format.maxFiniteMagnitude < 2 ^ (format.width - 1) := by
  have sum := format.infinityMagnitude_add
  have positive : 0 < 2 ^ format.fractionBits := Nat.two_pow_pos _
  have wide : 0 < 2 ^ (format.width - 1) := Nat.two_pow_pos _
  unfold maxFiniteMagnitude
  split <;> omega

theorem nanMagnitude_lt : format.nanMagnitude < 2 ^ (format.width - 1) := by
  have sum := format.infinityMagnitude_add
  have half : 2 ^ (format.fractionBits - 1) < 2 ^ format.fractionBits :=
    Nat.pow_lt_pow_right one_lt_two (Nat.sub_lt format.core.hm Nat.one_pos)
  have wide : 0 < 2 ^ (format.width - 1) := Nat.two_pow_pos _
  unfold nanMagnitude
  split <;> omega

theorem withSign_lt (negative : Bool) (magnitude : Nat)
    (small : magnitude < 2 ^ (format.width - 1)) :
    format.withSign negative magnitude < 2 ^ format.width := by
  have double : 2 ^ format.width = 2 ^ (format.width - 1) + 2 ^ (format.width - 1) := by
    have positive : format.width = format.width - 1 + 1 := by
      unfold width Format.numBits
      omega
    conv => lhs; rw [positive, Nat.pow_succ]
    omega
  unfold withSign
  split <;> omega

theorem magnitudeOf_withSign (negative : Bool) (magnitude : Nat)
    (small : magnitude < 2 ^ (format.width - 1)) :
    format.magnitudeOf (format.withSign negative magnitude) = magnitude := by
  unfold magnitudeOf withSign
  split
  · rw [Nat.add_mod_left, Nat.mod_eq_of_lt small]
  · exact Nat.mod_eq_of_lt small

theorem isNegative_withSign (negative : Bool) (magnitude : Nat)
    (small : magnitude < 2 ^ (format.width - 1)) :
    format.isNegative (format.withSign negative magnitude) = negative := by
  have positive : 0 < 2 ^ (format.width - 1) := Nat.two_pow_pos _
  unfold isNegative withSign
  cases negative
  · rw [ite_eq_right Bool.false_ne_true, Nat.div_eq_of_lt small]
    rfl
  · rw [ite_eq_left rfl, Nat.add_div_left _ positive, Nat.div_eq_of_lt small]
    rfl

private theorem sign_withSign (negative : Bool) (magnitude : Nat)
    (small : magnitude < 2 ^ (format.width - 1)) :
    decide (2 ^ (format.width - 1) ≤ format.withSign negative magnitude) = negative := by
  rw [← format.isNegative_eq _ (format.withSign_lt negative magnitude small),
    format.isNegative_withSign negative magnitude small]

private theorem field_withSign (negative : Bool) (magnitude : Nat)
    (small : magnitude < 2 ^ (format.width - 1)) :
    format.withSign negative magnitude / 2 ^ format.fractionBits % 2 ^ format.core.exponentBits =
      magnitude / 2 ^ format.fractionBits := by
  rw [← format.magnitudeOf_div, format.magnitudeOf_withSign negative magnitude small]

theorem meaning_withSign_of_le (negative : Bool) (magnitude : Nat)
    (finite : magnitude ≤ format.maxFiniteMagnitude) :
    format.meaning (format.withSign negative magnitude) =
      .number negative (format.gridValue magnitude) := by
  have small : magnitude < 2 ^ (format.width - 1) :=
    Nat.lt_of_le_of_lt finite format.maxFiniteMagnitude_lt
  have bounded := format.withSign_lt negative magnitude small
  cases infinite : format.hasInfinity
  · rw [format.meaning_of_not_hasInfinity _ bounded infinite,
      format.sign_withSign negative magnitude small,
      format.magnitudeOf_withSign negative magnitude small, ite_eq_right]
    intro special
    have nan := (format.magnitudeOf_eq_nanMagnitude_iff _ infinite).2 special
    rw [format.magnitudeOf_withSign negative magnitude small] at nan
    rw [maxFiniteMagnitude, ite_eq_right (by simp [infinite])] at finite
    rw [nanMagnitude, ite_eq_right (by simp [infinite])] at nan
    have two : 2 ≤ 2 ^ (format.width - 1) := by
      have : 1 ≤ format.width - 1 := by
        have := format.core.he
        rw [width_sub_one]
        omega
      exact Nat.pow_le_pow_right two_pos this
    omega
  · rw [format.meaning_of_hasInfinity _ bounded infinite,
      format.sign_withSign negative magnitude small,
      format.magnitudeOf_withSign negative magnitude small,
      format.field_withSign negative magnitude small, ite_eq_right]
    have positive : 0 < 2 ^ format.core.exponentBits - 1 := by
      have := Nat.pow_le_pow_right two_pos format.core.he
      omega
    have below : magnitude < format.infinityMagnitude := by
      rw [maxFiniteMagnitude, ite_eq_left infinite] at finite
      have : 0 < format.infinityMagnitude := Nat.mul_pos positive (Nat.two_pow_pos _)
      omega
    exact Nat.ne_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 below)

theorem meaning_withSign_infinity (negative : Bool) (infinite : format.hasInfinity = true) :
    format.meaning (format.withSign negative format.infinityMagnitude) = .infinity negative := by
  have small : format.infinityMagnitude < 2 ^ (format.width - 1) := by
    have sum := format.infinityMagnitude_add
    have positive : 0 < 2 ^ format.fractionBits := Nat.two_pow_pos _
    omega
  have fraction : format.withSign negative format.infinityMagnitude % 2 ^ format.fractionBits =
      0 := by
    rw [← format.magnitudeOf_mod, format.magnitudeOf_withSign negative _ small]
    exact Nat.mul_mod_left _ _
  rw [format.meaning_of_hasInfinity _ (format.withSign_lt negative _ small) infinite,
    format.sign_withSign negative _ small, format.field_withSign negative _ small, fraction,
    ite_eq_left, ite_eq_left rfl]
  exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)

theorem isNaN_nanMagnitude : format.IsNaN format.nanMagnitude := by
  have own : format.magnitudeOf format.nanMagnitude = format.nanMagnitude :=
    Nat.mod_eq_of_lt format.nanMagnitude_lt
  have half : 0 < 2 ^ (format.fractionBits - 1) := Nat.two_pow_pos _
  have wide : 2 ≤ 2 ^ (format.width - 1) := by
    have : 1 ≤ format.width - 1 := by
      have := format.core.he
      rw [width_sub_one]
      omega
    exact Nat.pow_le_pow_right two_pos this
  have positive : 0 < format.infinityMagnitude := by
    refine Nat.mul_pos ?_ (Nat.two_pow_pos _)
    have := Nat.pow_le_pow_right two_pos format.core.he
    omega
  unfold IsNaN
  rw [own]
  cases infinite : format.hasInfinity
  · simp only [maxFiniteMagnitude, nanMagnitude, infinite, Bool.false_eq_true, ite_false,
      false_and, not_false_eq_true, and_true]
    omega
  · simp only [maxFiniteMagnitude, nanMagnitude, infinite, ite_true, true_and]
    omega

theorem meaning_nanMagnitude : format.meaning format.nanMagnitude = .nan := by
  have small := format.nanMagnitude_lt
  have bounded : format.nanMagnitude < 2 ^ format.width :=
    format.withSign_lt false _ small
  have own : format.magnitudeOf format.nanMagnitude = format.nanMagnitude :=
    Nat.mod_eq_of_lt small
  cases infinite : format.hasInfinity
  · rw [format.meaning_of_not_hasInfinity _ bounded infinite, ite_eq_left]
    exact (format.magnitudeOf_eq_nanMagnitude_iff _ infinite).1 own
  · have half : 2 ^ (format.fractionBits - 1) < 2 ^ format.fractionBits :=
      Nat.pow_lt_pow_right one_lt_two (Nat.sub_lt format.core.hm Nat.one_pos)
    have magnitude : format.nanMagnitude =
        (2 ^ format.core.exponentBits - 1) * 2 ^ format.fractionBits +
          2 ^ (format.fractionBits - 1) := by
      rw [nanMagnitude, ite_eq_left infinite, infinityMagnitude]
    have field : format.nanMagnitude / 2 ^ format.fractionBits % 2 ^ format.core.exponentBits =
        2 ^ format.core.exponentBits - 1 := by
      rw [← format.magnitudeOf_div, own, magnitude, Nat.mul_comm,
        Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt half, Nat.add_zero]
    have fraction : format.nanMagnitude % 2 ^ format.fractionBits =
        2 ^ (format.fractionBits - 1) := by
      rw [magnitude, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt half]
    rw [format.meaning_of_hasInfinity _ bounded infinite, field, fraction, ite_eq_left rfl,
      ite_eq_right (Nat.two_pow_pos _).ne']

/-- The number of a pattern that stands for a number is one of the grid. -/
theorem exists_gridValue_of_meaning (bits : Nat) (bounded : bits < 2 ^ format.width)
    (negative : Bool) (value : ℝ) (means : format.meaning bits = .number negative value) :
    ∃ magnitude ≤ format.maxFiniteMagnitude, value = format.gridValue magnitude := by
  refine ⟨format.magnitudeOf bits, ?_⟩
  have small : format.magnitudeOf bits < 2 ^ (format.width - 1) :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  cases infinite : format.hasInfinity
  · rw [format.meaning_of_not_hasInfinity bits bounded infinite] at means
    split_ifs at means with special
    have notNan := mt (format.magnitudeOf_eq_nanMagnitude_iff bits infinite).1 special
    rw [nanMagnitude, ite_eq_right (by simp [infinite])] at notNan
    rw [maxFiniteMagnitude, ite_eq_right (by simp [infinite])]
    exact ⟨by omega, (Meaning.number.inj means).2.symm⟩
  · rw [format.meaning_of_hasInfinity bits bounded infinite] at means
    split_ifs at means with ones
    have field : bits / 2 ^ format.fractionBits % 2 ^ format.core.exponentBits <
        2 ^ format.core.exponentBits - 1 := by
      have := Nat.mod_lt (bits / 2 ^ format.fractionBits)
        (Nat.two_pow_pos format.core.exponentBits)
      omega
    rw [← format.magnitudeOf_div, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)] at field
    change format.magnitudeOf bits < format.infinityMagnitude at field
    rw [maxFiniteMagnitude, ite_eq_left infinite]
    exact ⟨by omega, (Meaning.number.inj means).2.symm⟩

theorem meaning_eq_read (bits : Nat) :
    format.meaning bits =
      match format.read bits with
      | .nan => .nan
      | .infinity negative => .infinity negative
      | .number negative mantissa exponent => .number negative (mantissa * (2 : ℝ) ^ exponent) := by
  unfold meaning read
  cases format.decode bits <;> simp

theorem read_of_meaning_infinity (bits : Nat) (negative : Bool)
    (means : format.meaning bits = .infinity negative) :
    format.read bits = .infinity negative := by
  rw [meaning_eq_read] at means
  split at means
  · cases means
  · next sign equal =>
    cases means
    exact equal
  · cases means

theorem read_of_meaning_number (bits : Nat) (negative : Bool) (value : ℝ)
    (means : format.meaning bits = .number negative value) :
    ∃ mantissa exponent, format.read bits = .number negative mantissa exponent ∧
      value = mantissa * (2 : ℝ) ^ exponent := by
  rw [meaning_eq_read] at means
  split at means
  · cases means
  · cases means
  · next sign mantissa exponent equal =>
    cases means
    exact ⟨mantissa, exponent, equal, rfl⟩

end ArcModel.FloatFormat
