module

public import Workaround.Conversions
public import Workaround.Correctness

@[expose] public section

open ArcModel Workaround

/-- The program from `binary32` to `bfloat16` rounds the exact number once to nearest, ties to even,
subnormal numbers included, gives an infinity on overflow, and keeps infinities and NaNs. -/
theorem «R02-R2» : RoundsToNearest .binary32 .bfloat16 f32ToBf16 := by
  sorry
