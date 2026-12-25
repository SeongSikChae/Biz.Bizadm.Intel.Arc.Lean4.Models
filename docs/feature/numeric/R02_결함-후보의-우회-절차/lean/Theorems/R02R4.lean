module

public import Workaround.Conversions
public import Workaround.Correctness

@[expose] public section

open ArcModel Workaround

/-- The program from `float8E5M2` to `bfloat16` gives a pattern with the same meaning: the same
number, zero with the same sign, infinity of the same sign, or a NaN for a NaN. -/
theorem «R02-R4» : ∀ bits : UInt32, bits.toNat < 2 ^ FloatFormat.float8E5M2.width →
    ∃ result, e5m2ToBf16.run [bits] = some [result] ∧
      result.toNat < 2 ^ FloatFormat.bfloat16.width ∧
      FloatFormat.bfloat16.meaning result.toNat = FloatFormat.float8E5M2.meaning bits.toNat := by
  sorry
