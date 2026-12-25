module

public import Workaround.Correctness
public import Workaround.Stochastic
public import Workaround.StochasticRun

@[expose] public section

open ArcModel Workaround

/-- The stochastic programs from `binary32` to four formats round a number to either neighbour, and
the part of the random words that gives the one away from zero is the fraction. -/
theorem «R02-R7» :
    RoundsInProportion .binary16 f32ToF16Stochastic ∧
    RoundsInProportion .bfloat16 f32ToBf16Stochastic ∧
    RoundsInProportion .float8E5M2 f32ToE5m2Stochastic ∧
    RoundsInProportion .float8E4M3 f32ToE4m3Stochastic := by
  exact ⟨roundsInProportion_of_computes narrows_binary16 computes_f32ToF16Stochastic,
    roundsInProportion_of_computes narrows_bfloat16 computes_f32ToBf16Stochastic,
    roundsInProportion_of_computes narrows_float8E5M2 computes_f32ToE5m2Stochastic,
    roundsInProportion_of_computes narrows_float8E4M3 computes_f32ToE4m3Stochastic⟩
