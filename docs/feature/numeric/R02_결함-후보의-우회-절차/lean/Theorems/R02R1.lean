module

public import Workaround.Conversions
public import Workaround.Correctness

@[expose] public section

open ArcModel Workaround

/-- The programs from `binary32` and `binary16` to `float8E5M2` round the exact number once to
nearest, ties to even, give an infinity on overflow, and keep infinities and NaNs. -/
theorem «R02-R1» :
    RoundsToNearest .binary32 .float8E5M2 f32ToE5m2 ∧
      RoundsToNearest .binary16 .float8E5M2 f16ToE5m2 := by
  sorry
