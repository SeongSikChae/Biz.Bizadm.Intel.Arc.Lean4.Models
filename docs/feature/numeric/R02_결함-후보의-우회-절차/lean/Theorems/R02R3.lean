module

public import Workaround.Conversions
public import Workaround.Correctness

@[expose] public section

open ArcModel Workaround

/-- The conversions to a Boolean give 0 for the two zeros of a floating-point format and for the
integer 0, and 1 for every other pattern, infinities and NaNs included. -/
theorem «R02-R3» :
    GivesBoolean 32 (MeansZero .binary32) f32ToBool ∧
    GivesBoolean 16 (MeansZero .binary16) f16ToBool ∧
    ∀ signed, (∀ width ∈ [8, 16, 32],
        GivesBoolean width (fun bits => integerValue signed width bits = 0) integerToBool) ∧
      GivesBoolean 64 (fun bits => integerValue signed 64 bits = 0) integer64ToBool := by
  sorry
