module

public import Workaround.Conversions
public import Workaround.Correctness

@[expose] public section

open ArcModel Workaround

/-- The program from `binary32` to `s64` always gives two words, and they hold the number with its
fraction dropped when a signed 64-bit integer can hold that. -/
theorem «R02-R6» : ∀ bits : UInt32, ∃ low high, f32ToS64.run [bits] = some [low, high] ∧
    ∀ negative value, FloatFormat.binary32.meaning bits.toNat = .number negative value →
      IsInRange true 64 (truncate negative value) →
      low.toNat + 2 ^ 32 * high.toNat = integerBits 64 (truncate negative value) := by
  sorry
