module

public import Workaround.Correctness
public import Workaround.Stochastic

@[expose] public section

open ArcModel Workaround

/-- The stochastic programs from `binary32` to four formats round a number to either neighbour, and
the part of the random words that gives the one away from zero is the fraction. -/
theorem «R02-R7» :
    RoundsInProportion .binary16 f32ToF16Stochastic ∧
    RoundsInProportion .bfloat16 f32ToBf16Stochastic ∧
    RoundsInProportion .float8E5M2 f32ToE5m2Stochastic ∧
    RoundsInProportion .float8E4M3 f32ToE4m3Stochastic := by
  sorry
