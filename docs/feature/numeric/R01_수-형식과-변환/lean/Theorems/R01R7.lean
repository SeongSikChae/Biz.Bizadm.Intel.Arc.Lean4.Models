module

public import ArcModel.Conversion

@[expose] public section

open ArcModel

/-- Rounding to nearest twice, first to a format that has every number of the target, gives one of
the two neighbours of the exact number. -/
theorem «R01-R7» : ∀ source ∈ FloatFormat.all, ∀ middle ∈ FloatFormat.all,
    ∀ target ∈ FloatFormat.all, target.IsWidening middle → ∀ bits < 2 ^ source.width,
    ∀ negative value, source.meaning bits = .number negative value →
    ∃ magnitude, (target.IsRounded .down value magnitude ∨ target.IsRounded .up value magnitude) ∧
      middle.convert target .nearestEven .special
          (source.convert middle .nearestEven .special bits) =
        target.withSign negative (target.limitMagnitude .nearestEven .special magnitude) := by
  sorry
