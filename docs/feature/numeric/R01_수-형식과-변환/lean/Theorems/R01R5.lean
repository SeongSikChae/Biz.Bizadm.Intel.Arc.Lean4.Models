module

public import ArcModel.Conversion

@[expose] public section

open ArcModel

/-- Conversion to a format that has every number of the source changes neither the number, its sign
nor an infinity, whatever the direction. -/
theorem «R01-R5» : ∀ narrow ∈ FloatFormat.all, ∀ wide ∈ FloatFormat.all,
    narrow.IsWidening wide → ∀ (mode : RoundingMode), ∀ bits < 2 ^ narrow.width,
    wide.meaning (narrow.convert wide mode .special bits) = narrow.meaning bits := by
  sorry
