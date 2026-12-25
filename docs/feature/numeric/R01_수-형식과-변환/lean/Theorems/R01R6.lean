module

public import ArcModel.RoundingCorrect
public import ArcModel.SignedMagnitude

@[expose] public section

open ArcModel

/-- A conversion rounds the exact number once, and sends an infinity to what the overflow rule names
and a NaN to a NaN. -/
theorem «R01-R6» : ∀ source ∈ FloatFormat.all, ∀ target ∈ FloatFormat.all,
    ∀ (mode : RoundingMode) (overflow : OverflowRule), ∀ bits < 2 ^ source.width,
    let result := source.convert target mode overflow bits
    match source.meaning bits with
    | .nan => target.IsNaN result
    | .infinity negative => result = target.withSign negative
        (if overflow = .saturate then target.maxFiniteMagnitude else target.specialMagnitude)
    | .number negative value => ∃ magnitude,
        target.IsRounded (mode.onMagnitude negative) value magnitude ∧
        result = target.withSign negative
          (target.limitMagnitude (mode.onMagnitude negative) overflow magnitude) := by
  intro source _ target _ mode overflow bits _
  dsimp only
  rw [source.meaning_eq_read]
  unfold FloatFormat.convert
  cases source.read bits with
  | nan => exact target.isNaN_nanMagnitude
  | infinity negative => rfl
  | number negative mantissa exponent =>
    exact ⟨_, target.isRounded_roundMagnitude _ mantissa exponent,
      target.roundBits_eq mode overflow negative mantissa exponent⟩
