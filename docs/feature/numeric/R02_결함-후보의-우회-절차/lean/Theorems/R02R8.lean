module

public import Workaround.Correctness
public import Workaround.Stochastic

@[expose] public section

open ArcModel Workaround

/-- The stochastic programs keep NaNs and infinities, and overflow for every random word when the
number is at least one unit in the last place above the largest finite one. -/
theorem «R02-R8» :
    KeepsSpecials .binary16 f32ToF16Stochastic ∧
    KeepsSpecials .bfloat16 f32ToBf16Stochastic ∧
    KeepsSpecials .float8E5M2 f32ToE5m2Stochastic ∧
    KeepsSpecials .float8E4M3 f32ToE4m3Stochastic := by
  sorry
