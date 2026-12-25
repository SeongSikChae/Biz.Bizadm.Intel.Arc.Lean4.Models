module

public import ArcModel.Widening

@[expose] public section

open ArcModel

/-- Conversion to a format that has every number of the source changes neither the number, its sign
nor an infinity, whatever the direction. -/
theorem «R01-R5» : ∀ narrow ∈ FloatFormat.all, ∀ wide ∈ FloatFormat.all,
    narrow.IsWidening wide → ∀ (mode : RoundingMode), ∀ bits < 2 ^ narrow.width,
    wide.meaning (narrow.convert wide mode .special bits) = narrow.meaning bits := by
  intro narrow _ wide _ widening mode bits small
  have infinite : wide.hasInfinity = true := widening.2.1
  rw [narrow.meaning_eq_read]
  unfold FloatFormat.convert
  cases reading : narrow.read bits with
  | nan => exact wide.meaning_nanMagnitude
  | infinity negative =>
    have special : wide.specialMagnitude = wide.infinityMagnitude := by
      rw [FloatFormat.specialMagnitude, ite_eq_left infinite]
    dsimp only
    rw [ite_eq_right (show OverflowRule.special ≠ .saturate by decide), special]
    exact wide.meaning_withSign_infinity negative infinite
  | number negative mantissa exponent =>
    have means : narrow.meaning bits = .number negative (mantissa * (2 : ℝ) ^ exponent) := by
      rw [narrow.meaning_eq_read, reading]
    obtain ⟨own, finite, value⟩ := narrow.exists_gridValue_of_meaning bits small _ _ means
    obtain ⟨same, inside, equal⟩ :=
      FloatFormat.exists_finite_gridValue_eq narrow wide widening own finite
    have exactValue : (mantissa : ℝ) * (2 : ℝ) ^ exponent = wide.gridValue same :=
      value.trans equal.symm
    have rounded := wide.isRounded_roundMagnitude (mode.onMagnitude negative) mantissa exponent
    rw [exactValue] at rounded
    have unique : wide.roundMagnitude (mode.onMagnitude negative) mantissa exponent = same :=
      (wide.existsUnique_isRounded (mode.onMagnitude negative) (wide.gridValue same)
        (exactValue ▸ mul_nonneg (Nat.cast_nonneg _) (zpow_pos two_pos _).le)).unique rounded
        (wide.isRounded_gridValue _ same)
    dsimp only
    rw [wide.roundBits_eq, unique, FloatFormat.limitMagnitude, ite_eq_left inside,
      wide.meaning_withSign_of_le negative same inside, ← exactValue]
