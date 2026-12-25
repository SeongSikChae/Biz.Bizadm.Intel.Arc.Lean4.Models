module

public import Workaround.Conversions
public import Workaround.Correctness
import Workaround.Execution
import Workaround.Narrowing
import Workaround.NearestEven

@[expose] public section

open ArcModel Workaround

private theorem limitMagnitude_bfloat16 (m : Nat) :
    FloatFormat.bfloat16.limitMagnitude .nearestEven .special m = min m 0x7f80 := by
  have largest : FloatFormat.bfloat16.maxFiniteMagnitude = 0x7f7f := rfl
  have infinity : FloatFormat.bfloat16.specialMagnitude = 0x7f80 := rfl
  unfold FloatFormat.limitMagnitude
  rw [largest, infinity]
  split_ifs with first second
  · omega
  · exact absurd second (by decide)
  · omega

/-- The program from `binary32` to `bfloat16` rounds the exact number once to nearest, ties to even,
subnormal numbers included, gives an infinity on overflow, and keeps infinities and NaNs. -/
theorem «R02-R2» : RoundsToNearest .binary32 .bfloat16 f32ToBf16 := by
  refine roundsToNearest_of_magnitude _ _ _ rfl rfl fun word inside => ?_
  unfold f32ToBf16
  list_instructions
  refine Program.run_one_of_executes rfl ?_
  execute_shift_right r1 h1 16 (by decide)
  execute r2 h2
  execute r3 h3
  execute_shift_right r4 h4 16 (by decide)
  execute r5 h5
  execute r6 h6
  execute_shift_left r7 h7 r6 (by rw [h6]; decide)
  execute r8 h8
  execute r9 h9
  execute r10 h10
  execute_shift_right r11 h11 16 (by decide)
  execute r12 h12
  execute r13 h13
  refine ⟨r13, by read_operand, ?_⟩
  have sv : r2.toNat = if 2 ^ 31 ≤ word.toNat then 2 ^ 15 else 0 :=
    toNat_sign (a := 16) (sourceWidth := 32) (targetWidth := 16) rfl (by norm_num) rfl rfl inside
      (by norm_num) h1 h2
  have magnitudeValue : FloatFormat.binary32.magnitudeOf word.toNat = r3.toNat := by
    rw [h3, toNat_and_mask word 31 _ rfl]; rfl
  have magnitudeSmall : r3.toNat < 2 ^ 31 := by
    rw [← magnitudeValue]; exact Nat.mod_lt _ (Nat.two_pow_pos 31)
  have rounded : r11.toNat = roundShift .nearestEven r3.toNat 16 :=
    toNat_roundOff (amount := 16) rfl (by norm_num) (by norm_num) (by omega) h4 h5 h6 h7 h8 h9 h10
      h11
  have nan : r12.toNat = if 0x7f800000 < r3.toNat then 0x7fc0 else r11.toNat := toNat_ite_lt h12
  have finiteBound : r3.toNat ≤ 0x7f800000 → r11.toNat ≤ 0x7f80 := by
    intro h
    rw [rounded]; exact roundShift_le _ _ _ _ (by omega)
  have magnitude : r12.toNat < 2 ^ 15 := by
    rw [nan]
    split_ifs with h
    · norm_num
    · have := finiteBound (by omega); omega
  have value : r12.toNat =
      (if FloatFormat.binary32.infinityMagnitude < r3.toNat then
          FloatFormat.bfloat16.nanMagnitude
        else if r3.toNat = FloatFormat.binary32.infinityMagnitude then
          FloatFormat.bfloat16.infinityMagnitude
        else FloatFormat.bfloat16.limitMagnitude .nearestEven .special
          (FloatFormat.bfloat16.roundMagnitude .nearestEven
            (FloatFormat.binary32.splitMagnitude r3.toNat).1
            (FloatFormat.binary32.splitMagnitude r3.toNat).2)) := by
    rw [show FloatFormat.binary32.infinityMagnitude = 0x7f800000 from rfl,
      show FloatFormat.bfloat16.nanMagnitude = 0x7fc0 from rfl,
      show FloatFormat.bfloat16.infinityMagnitude = 0x7f80 from rfl,
      roundMagnitude_narrow_same_bias .binary32 .bfloat16 16 rfl rfl (by norm_num), nan]
    split_ifs with above infinite
    · rfl
    · rw [rounded, infinite]
      rfl
    · have := finiteBound (by omega)
      rw [limitMagnitude_bfloat16, ← rounded, min_eq_left this]
  rw [magnitudeValue, ← value]
  exact toNat_withSign .bfloat16 (width := 16) rfl sv magnitude h13
