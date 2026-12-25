module

public import Workaround.Conversions
public import Workaround.Correctness
import Workaround.Execution
import Workaround.Narrowing
import Workaround.NearestEven

@[expose] public section

open ArcModel Workaround

private theorem limitMagnitude_float8E5M2 (m : Nat) :
    FloatFormat.float8E5M2.limitMagnitude .nearestEven .special m = min m 0x7c := by
  have largest : FloatFormat.float8E5M2.maxFiniteMagnitude = 0x7b := rfl
  have infinity : FloatFormat.float8E5M2.specialMagnitude = 0x7c := rfl
  unfold FloatFormat.limitMagnitude
  rw [largest, infinity]
  split_ifs with first second
  · omega
  · exact absurd second (by decide)
  · omega

/-- Below the smallest normal `float8E5M2` number the program shifts the significand with its
leading bit by at most 31, and that is the rounding of the `binary32` number, subnormal or not. -/
private theorem roundShift_binary32_subnormal (M distance : Nat) (small : M < 0x38800000)
    (distanceValue : distance = min (134 - min (M / 2 ^ 23) 112) 31) :
    roundShift .nearestEven (2 ^ 23 + M % 2 ^ 23) distance =
      roundShift .nearestEven (FloatFormat.binary32.splitMagnitude M).1
        (134 - max (M / 2 ^ 23) 1) := by
  have fraction : M % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (Nat.two_pow_pos 23)
  have field : M / 2 ^ 23 < 113 := by omega
  have split : (FloatFormat.binary32.splitMagnitude M).1 =
      if M / 2 ^ 23 = 0 then M % 2 ^ 23 else 2 ^ 23 + M % 2 ^ 23 := by
    unfold FloatFormat.splitMagnitude
    dsimp only
    rw [show FloatFormat.binary32.fractionBits = 23 from rfl]
    split_ifs <;> rfl
  have nothing : ∀ x s, x < 2 ^ 24 → 25 ≤ s → roundShift .nearestEven x s = 0 := by
    intro x s bounded large
    exact roundShift_of_lt_half _ _ (by omega)
      (lt_of_lt_of_le bounded (Nat.pow_le_pow_right two_pos (by omega)))
  rw [split]
  rcases Nat.eq_zero_or_pos (M / 2 ^ 23) with zero | positive
  · have far : distance = 31 := by omega
    rw [ite_eq_left zero, zero, far, nothing _ 31 (by omega) (by norm_num),
      nothing _ _ (by omega) (by norm_num)]
  · rw [ite_eq_right positive.ne', show max (M / 2 ^ 23) 1 = M / 2 ^ 23 by omega]
    rcases le_or_gt (134 - M / 2 ^ 23) 31 with near | far
    · rw [show distance = 134 - M / 2 ^ 23 by omega]
    · rw [show distance = 31 by omega, nothing _ 31 (by omega) (by norm_num),
        nothing _ _ (by omega) (by omega)]

private theorem roundsToNearest_f32ToE5m2 :
    RoundsToNearest .binary32 .float8E5M2 f32ToE5m2 := by
  refine roundsToNearest_of_magnitude _ _ _ rfl rfl fun word inside => ?_
  unfold f32ToE5m2
  list_instructions
  refine Program.run_one_of_executes rfl ?_
  execute_shift_right r1 h1 24 (by decide)
  execute r2 h2
  execute r3 h3
  execute r4 h4
  execute_shift_right r5 h5 21 (by decide)
  execute r6 h6
  execute r7 h7
  execute_shift_left r8 h8 r7 (by rw [h7]; decide)
  execute r9 h9
  execute r10 h10
  execute r11 h11
  execute_shift_right r12 h12 21 (by decide)
  execute_shift_right r13 h13 23 (by decide)
  execute r14 h14
  execute r15 h15
  execute r16 h16
  execute r17 h17
  execute r18 h18
  have v14 : r14.toNat = min r13.toNat 112 := toNat_min h14
  have v15 : r15.toNat = 134 - r14.toNat :=
    toNat_sub_le (a := 134) (b := r14) h15 (by have : (134 : UInt32).toNat = 134 := rfl; omega)
  have v16 : r16.toNat = min r15.toNat 31 := toNat_min h16
  have distanceLow : 22 ≤ r16.toNat := by omega
  have distanceHigh : r16.toNat < 32 := by omega
  execute_shift_right r19 h19 r16 (lt_32_of_toNat_lt distanceHigh)
  execute r20 h20
  execute r21 h21
  have v21 : r21.toNat = r16.toNat - 1 := toNat_sub_le (a := r16) (b := 1) h21 (by
    have : (1 : UInt32).toNat = 1 := rfl; omega)
  execute_shift_left r22 h22 r21 (lt_32_of_toNat_lt (by omega))
  execute r23 h23
  execute r24 h24
  execute r25 h25
  execute_shift_right r26 h26 r16 (lt_32_of_toNat_lt distanceHigh)
  execute r27 h27
  execute r28 h28
  execute r29 h29
  execute r30 h30
  refine ⟨r30, by read_operand, ?_⟩
  have sv : r2.toNat = if 2 ^ 31 ≤ word.toNat then 2 ^ 7 else 0 :=
    toNat_sign (a := 24) (sourceWidth := 32) (targetWidth := 8) rfl (by norm_num) rfl rfl inside
      (by norm_num) h1 h2
  have magnitudeValue : FloatFormat.binary32.magnitudeOf word.toNat = r3.toNat := by
    rw [h3, toNat_and_mask word 31 _ rfl]; rfl
  have magnitudeSmall : r3.toNat < 2 ^ 31 := by
    rw [← magnitudeValue]; exact Nat.mod_lt _ (Nat.two_pow_pos 31)
  have field : r13.toNat = r3.toNat / 2 ^ 23 := toNat_shiftRight_lt h13 (by decide)
  have significand : r18.toNat = 2 ^ 23 + r3.toNat % 2 ^ 23 := toNat_significand h17 h18
  have halfSmall : 2 ^ (r16.toNat - 1) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have subnormal : r26.toNat = roundShift .nearestEven r18.toNat r16.toNat :=
    toNat_roundOff rfl (by omega) distanceHigh (by omega) h19 h20 h21 h22 h23 h24 h25 h26
  have subnormalSmall : r26.toNat ≤ 4 := by
    rw [subnormal]
    refine roundShift_le _ _ _ _ ?_
    have : 2 ^ 22 ≤ 2 ^ r16.toNat := Nat.pow_le_pow_right (by norm_num) distanceLow
    omega
  have limited : r27.toNat = min r12.toNat 0x7c := toNat_min h27
  have number : r28.toNat = if r3.toNat < 0x38800000 then r26.toNat else r27.toNat :=
    toNat_ite_lt h28
  have nan : r29.toNat = if 0x7f800000 < r3.toNat then 0x7e else r28.toNat := toNat_ite_lt h29
  have magnitude : r29.toNat < 2 ^ 7 := by
    rw [nan, number, limited]
    split_ifs <;> omega
  have normalValue : 0x38800000 ≤ r3.toNat →
      r12.toNat = roundShift .nearestEven (r3.toNat - 112 * 2 ^ 23) 21 := by
    intro normal
    have rebias : (0x38000000 : UInt32).toNat = 112 * 2 ^ 23 := rfl
    have v4 : r4.toNat = r3.toNat - 112 * 2 ^ 23 := by
      rw [toNat_sub_le (a := r3) (b := 0x38000000) h4 (by omega), rebias]
    have := toNat_roundOff (word := r4) (k := 21) rfl (by norm_num) (by norm_num) (by omega)
      h5 h6 h7 h8 h9 h10 h11 h12
    rw [this, v4]
  have narrow := roundMagnitude_narrow .binary32 .float8E5M2 112 21 rfl rfl (by norm_num)
    .nearestEven r3.toNat
  rw [show FloatFormat.binary32.fractionBits = 23 from rfl] at narrow
  have value : r29.toNat =
      (if FloatFormat.binary32.infinityMagnitude < r3.toNat then
          FloatFormat.float8E5M2.nanMagnitude
        else if r3.toNat = FloatFormat.binary32.infinityMagnitude then
          FloatFormat.float8E5M2.infinityMagnitude
        else FloatFormat.float8E5M2.limitMagnitude .nearestEven .special
          (FloatFormat.float8E5M2.roundMagnitude .nearestEven
            (FloatFormat.binary32.splitMagnitude r3.toNat).1
            (FloatFormat.binary32.splitMagnitude r3.toNat).2)) := by
    rw [show FloatFormat.binary32.infinityMagnitude = 0x7f800000 from rfl,
      show FloatFormat.float8E5M2.nanMagnitude = 0x7e from rfl,
      show FloatFormat.float8E5M2.infinityMagnitude = 0x7c from rfl, nan]
    split_ifs with above infinite
    · rfl
    · rw [number, ite_eq_right (by omega), limited, normalValue (by omega), infinite]
      rfl
    · rw [limitMagnitude_float8E5M2, narrow, number]
      by_cases normal : r3.toNat < 0x38800000
      · have fieldLow : ¬112 < r3.toNat / 2 ^ 23 := by omega
        have same := roundShift_binary32_subnormal r3.toNat r16.toNat normal (by omega)
        rw [← significand, ← subnormal] at same
        rw [ite_eq_left normal, ite_eq_right fieldLow, ← same,
          min_eq_left (le_trans subnormalSmall (by norm_num))]
      · have fieldHigh : 112 < r3.toNat / 2 ^ 23 := by omega
        rw [ite_eq_right normal, ite_eq_left fieldHigh, limited, normalValue (by omega)]
  rw [magnitudeValue, ← value]
  exact toNat_withSign .float8E5M2 (width := 8) rfl sv magnitude h30

private theorem roundsToNearest_f16ToE5m2 :
    RoundsToNearest .binary16 .float8E5M2 f16ToE5m2 := by
  refine roundsToNearest_of_magnitude _ _ _ rfl rfl fun word inside => ?_
  unfold f16ToE5m2
  list_instructions
  refine Program.run_one_of_executes rfl ?_
  execute_shift_right r1 h1 8 (by decide)
  execute r2 h2
  execute r3 h3
  execute_shift_right r4 h4 8 (by decide)
  execute r5 h5
  execute r6 h6
  execute_shift_left r7 h7 r6 (by rw [h6]; decide)
  execute r8 h8
  execute r9 h9
  execute r10 h10
  execute_shift_right r11 h11 8 (by decide)
  execute r12 h12
  execute r13 h13
  refine ⟨r13, by read_operand, ?_⟩
  have sv : r2.toNat = if 2 ^ 15 ≤ word.toNat then 2 ^ 7 else 0 :=
    toNat_sign (a := 8) (sourceWidth := 16) (targetWidth := 8) rfl (by norm_num) rfl rfl inside
      (by norm_num) h1 h2
  have magnitudeValue : FloatFormat.binary16.magnitudeOf word.toNat = r3.toNat := by
    rw [h3, toNat_and_mask word 15 _ rfl]; rfl
  have magnitudeSmall : r3.toNat < 2 ^ 15 := by
    rw [← magnitudeValue]; exact Nat.mod_lt _ (Nat.two_pow_pos 15)
  have rounded : r11.toNat = roundShift .nearestEven r3.toNat 8 :=
    toNat_roundOff (amount := 8) rfl (by norm_num) (by norm_num) (by omega) h4 h5 h6 h7 h8 h9 h10
      h11
  have nan : r12.toNat = if 0x7c00 < r3.toNat then 0x7e else r11.toNat := toNat_ite_lt h12
  have finiteBound : r3.toNat ≤ 0x7c00 → r11.toNat ≤ 0x7c := by
    intro h
    rw [rounded]; exact roundShift_le _ _ _ _ (by omega)
  have magnitude : r12.toNat < 2 ^ 7 := by
    rw [nan]
    split_ifs with h
    · norm_num
    · have := finiteBound (by omega); omega
  have value : r12.toNat =
      (if FloatFormat.binary16.infinityMagnitude < r3.toNat then
          FloatFormat.float8E5M2.nanMagnitude
        else if r3.toNat = FloatFormat.binary16.infinityMagnitude then
          FloatFormat.float8E5M2.infinityMagnitude
        else FloatFormat.float8E5M2.limitMagnitude .nearestEven .special
          (FloatFormat.float8E5M2.roundMagnitude .nearestEven
            (FloatFormat.binary16.splitMagnitude r3.toNat).1
            (FloatFormat.binary16.splitMagnitude r3.toNat).2)) := by
    rw [show FloatFormat.binary16.infinityMagnitude = 0x7c00 from rfl,
      show FloatFormat.float8E5M2.nanMagnitude = 0x7e from rfl,
      show FloatFormat.float8E5M2.infinityMagnitude = 0x7c from rfl,
      roundMagnitude_narrow_same_bias .binary16 .float8E5M2 8 rfl rfl (by norm_num), nan]
    split_ifs with above infinite
    · rfl
    · rw [rounded, infinite]
      rfl
    · have := finiteBound (by omega)
      rw [limitMagnitude_float8E5M2, ← rounded, min_eq_left this]
  rw [magnitudeValue, ← value]
  exact toNat_withSign .float8E5M2 (width := 8) rfl sv magnitude h13

/-- The programs from `binary32` and `binary16` to `float8E5M2` round the exact number once to
nearest, ties to even, give an infinity on overflow, and keep infinities and NaNs. -/
theorem «R02-R1» :
    RoundsToNearest .binary32 .float8E5M2 f32ToE5m2 ∧
      RoundsToNearest .binary16 .float8E5M2 f16ToE5m2 := by
  exact ⟨roundsToNearest_f32ToE5m2, roundsToNearest_f16ToE5m2⟩
