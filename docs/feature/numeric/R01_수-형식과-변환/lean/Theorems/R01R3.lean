module

public import ArcModel.RoundingCorrect

@[expose] public section

open ArcModel

/-- In each of the four directions a nonnegative real number has one magnitude that
`FloatFormat.IsRounded` describes, and `FloatFormat.roundBits` gives it for `mantissa * 2 ^ exponent`.
The overflow rule applies when that magnitude is beyond the largest finite number. -/
theorem «R01-R3» : ∀ format ∈ FloatFormat.all,
    (∀ (rounding : MagnitudeRounding) (x : ℝ), 0 ≤ x →
      ∃! magnitude, format.IsRounded rounding x magnitude) ∧
    ∀ (mode : RoundingMode) (overflow : OverflowRule) (negative : Bool) (mantissa : Nat)
      (exponent : Int),
    ∃ magnitude,
      format.IsRounded (mode.onMagnitude negative) (mantissa * (2 : ℝ) ^ exponent) magnitude ∧
      format.roundBits mode overflow negative mantissa exponent =
        format.withSign negative
          (format.limitMagnitude (mode.onMagnitude negative) overflow magnitude) := by
  intro format _
  exact ⟨fun rounding x nonneg => format.existsUnique_isRounded rounding x nonneg,
    fun mode overflow negative mantissa exponent =>
      ⟨_, format.isRounded_roundMagnitude _ mantissa exponent,
        format.roundBits_eq mode overflow negative mantissa exponent⟩⟩
