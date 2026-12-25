module

public import Workaround.Conversions
public import Workaround.Correctness

@[expose] public section

open ArcModel Workaround

/-- Every integer type goes to 8 bits, and `s8` to 16 bits, by keeping the lowest bits of the integer
in two's complement. -/
theorem «R02-R5» :
    (∀ signed, (∀ width ∈ [8, 16, 32], KeepsLowBits signed width 8 integerToByte) ∧
      KeepsLowBits signed 64 8 integer64ToByte) ∧
    KeepsLowBits true 8 16 s8ToU16 := by
  sorry
