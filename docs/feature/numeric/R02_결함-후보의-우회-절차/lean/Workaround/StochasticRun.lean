module

public import Mathlib.Tactic
public import Workaround.Execution
public import Workaround.Proportion
public import Workaround.Stochastic

public section

/-! What the stochastic rounding programs give for every input and random word. -/

namespace ArcModel.Workaround

open ArcModel FloatFormat

private theorem toNat_bit {random part bit : UInt32} (h : bit = if random < part then 1 else 0) :
    bit.toNat = if random.toNat < part.toNat then 1 else 0 := by
  rw [toNat_ite_lt h]; rfl

private theorem toNat_min31 {x result : UInt32} (h : result = if x < 31 then x else 31) :
    result.toNat = min x.toNat 31 :=
  toNat_min h

/-- A right shift by the amount or by 31, whichever is smaller, divides a significand by
`2 ^ amount`. -/
private theorem toNat_shiftRight_min {word amount limited result : UInt32}
    (h1 : limited = if amount < 31 then amount else 31) (h2 : result = word >>> limited)
    (small : word.toNat < 2 ^ 24) : result.toNat = word.toNat / 2 ^ amount.toNat := by
  have bounded := toNat_min31 h1
  rw [toNat_shiftRight_lt h2 (by omega), bounded]
  rcases le_or_gt amount.toNat 31 with near | far
  · rw [min_eq_left near]
  · have nothing : ∀ k, 31 ≤ k → word.toNat / 2 ^ k = 0 := fun k large =>
      Nat.div_eq_of_lt (lt_of_lt_of_le small (Nat.pow_le_pow_right two_pos (by omega)))
    rw [min_eq_right far.le, nothing 31 le_rfl, nothing _ far.le]

/-- A left shift by `32 - dropped` leaves the lowest `dropped` bits in units of `2 ^ -32` of the
bit above them. -/
private theorem toNat_shiftLeft_fraction {word amount result : UInt32} {dropped : Nat}
    (h : result = word <<< amount) (value : amount.toNat = 32 - dropped) (positive : 0 < dropped)
    (small : dropped ≤ 32) :
    result.toNat = word.toNat % 2 ^ dropped * 2 ^ 32 / 2 ^ dropped := by
  have whole : 2 ^ 32 = 2 ^ dropped * 2 ^ (32 - dropped) := by
    rw [← pow_add]; congr 1; omega
  rw [h, UInt32.toNat_shiftLeft, value, Nat.mod_eq_of_lt (by omega : 32 - dropped < 32),
    Nat.shiftLeft_eq]
  conv_rhs => rw [whole, ← Nat.mul_assoc, Nat.mul_comm (word.toNat % 2 ^ dropped),
    Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  conv_lhs => rw [whole, Nat.mul_mod_mul_right]

/-- The words that give the dropped part of a significand below the smallest normal number, for a
shift of any distance. -/
private theorem toNat_subnormalPart
    {significand distance negated wrapped short excess limited long part : UInt32}
    (h1 : negated = 32 - distance) (h2 : wrapped = negated &&& 31)
    (h3 : short = significand <<< wrapped) (h4 : excess = distance - 32)
    (h5 : limited = if excess < 31 then excess else 31) (h6 : long = significand >>> limited)
    (h7 : part = if distance < 33 then short else long) (small : significand.toNat < 2 ^ 24)
    (positive : 0 < distance.toNat) :
    part.toNat = significand.toNat % 2 ^ distance.toNat * 2 ^ 32 / 2 ^ distance.toNat := by
  have chosen : part.toNat = if distance.toNat < 33 then short.toNat else long.toNat :=
    toNat_ite_lt h7
  rw [chosen]
  split_ifs with near
  · refine toNat_shiftLeft_fraction h3 ?_ positive (by omega)
    have negatedValue : negated.toNat = (2 ^ 32 - distance.toNat + 32) % 2 ^ 32 := by
      rw [h1, UInt32.toNat_sub]; rfl
    rw [h2, toNat_and_mask _ 5 31 rfl, negatedValue]
    omega
  · have excessValue : excess.toNat = distance.toNat - 32 :=
      toNat_sub_le h4 (by have : (32 : UInt32).toNat = 32 := rfl; omega)
    have whole : 2 ^ distance.toNat = 2 ^ excess.toNat * 2 ^ 32 := by
      rw [← pow_add, excessValue]; congr 1; omega
    have all : significand.toNat % 2 ^ distance.toNat = significand.toNat :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le small (Nat.pow_le_pow_right two_pos (by omega)))
    rw [toNat_shiftRight_min h5 h6 small, all, whole,
      Nat.mul_div_mul_right _ _ (Nat.two_pow_pos 32)]

/-- The two branches of a program, for normal and smaller results, give the magnitude rounded down
and the dropped part. -/
private theorem roundedDown_of_branches (target : FloatFormat)
    (b d M below part significand distance : Nat) (narrows : NarrowsBinary32 target b d)
    (large : 57 ≤ b + d) (significandValue : significand = 2 ^ 23 + M % 2 ^ 23)
    (distanceValue : distance = b + d + 1 - min (M / 2 ^ 23) b)
    (belowValue : below = if M < (b + 1) * 2 ^ 23 then significand / 2 ^ distance
      else (M - b * 2 ^ 23) / 2 ^ d)
    (partValue : part = if M < (b + 1) * 2 ^ 23 then
        significand % 2 ^ distance * 2 ^ 32 / 2 ^ distance
      else (M - b * 2 ^ 23) % 2 ^ d * 2 ^ 32 / 2 ^ d) :
    below = target.roundMagnitude .down (FloatFormat.binary32.splitMagnitude M).1
        (FloatFormat.binary32.splitMagnitude M).2 ∧
      part = awayCount b d M := by
  have fractionBits : FloatFormat.binary32.fractionBits = 23 := rfl
  have narrow := roundMagnitude_narrow .binary32 target b d narrows.fraction narrows.minimum
    narrows.positive .down M
  rw [fractionBits, roundShift_eq, roundShift_eq] at narrow
  dsimp only at narrow
  rw [narrow, belowValue, partValue]
  unfold awayCount droppedBits
  by_cases normal : b < M / 2 ^ 23
  · have above : ¬M < (b + 1) * 2 ^ 23 := by omega
    rw [ite_eq_right above, ite_eq_right above, ite_eq_left normal, ite_eq_left normal]
    refine ⟨rfl, ?_⟩
    have split : (FloatFormat.binary32.splitMagnitude M).1 = 2 ^ 23 + M % 2 ^ 23 := by
      unfold splitMagnitude
      dsimp only
      rw [fractionBits, ite_eq_right (by omega)]
    have parts : M - b * 2 ^ 23 = (M / 2 ^ 23 - 1 - b) * 2 ^ 23 + (2 ^ 23 + M % 2 ^ 23) := by
      have := Nat.div_add_mod M (2 ^ 23)
      omega
    have step : (2 : Nat) ^ 23 = 2 ^ d * 2 ^ target.fractionBits := by
      rw [← pow_add]; congr 1; have := narrows.fraction; omega
    have multiple : (M / 2 ^ 23 - 1 - b) * 2 ^ 23 =
        2 ^ d * ((M / 2 ^ 23 - 1 - b) * 2 ^ target.fractionBits) := by
      rw [Nat.mul_left_comm, ← step]
    rw [split, parts, multiple, Nat.mul_add_mod]
  · have low : M < (b + 1) * 2 ^ 23 := by omega
    rw [ite_eq_left low, ite_eq_left low, ite_eq_right normal, ite_eq_right normal]
    rcases Nat.eq_zero_or_pos (M / 2 ^ 23) with zero | positive
    · have split : (FloatFormat.binary32.splitMagnitude M).1 = M % 2 ^ 23 := by
        unfold splitMagnitude
        dsimp only
        rw [fractionBits, ite_eq_left zero]
      have tiny : ∀ x k, x < 2 ^ 24 → 57 ≤ k →
          x / 2 ^ k = 0 ∧ x % 2 ^ k * 2 ^ 32 / 2 ^ k = 0 := by
        intro x k inside far
        have less : x < 2 ^ k := lt_of_lt_of_le inside (Nat.pow_le_pow_right two_pos (by omega))
        refine ⟨Nat.div_eq_of_lt less, ?_⟩
        rw [Nat.mod_eq_of_lt less]
        apply Nat.div_eq_of_lt
        calc x * 2 ^ 32 < 2 ^ 24 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right inside (Nat.two_pow_pos _)
          _ = 2 ^ 56 := by rw [← pow_add]
          _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (by omega)
      have first := tiny significand distance (by omega) (by omega)
      have second := tiny (M % 2 ^ 23) (d + b + 1 - max (M / 2 ^ 23) 1) (by omega) (by omega)
      rw [split, first.1, first.2, second.1, second.2]
      exact ⟨rfl, rfl⟩
    · have split : (FloatFormat.binary32.splitMagnitude M).1 = significand := by
        unfold splitMagnitude
        dsimp only
        rw [fractionBits, ite_eq_right positive.ne', significandValue]
      have shift : d + b + 1 - max (M / 2 ^ 23) 1 = distance := by omega
      rw [split, shift]
      exact ⟨rfl, rfl⟩

/-- `stochasticToNarrow` gives the stochastic rounding to `target` when the constants of `narrow`
are those of the target, the bias differs by 112 to 120 and at least 13 fraction bits are
dropped. -/
private theorem computes_stochasticToNarrow (narrow : NarrowTarget) (target : FloatFormat)
    (d : Nat) (narrows : NarrowsBinary32 target narrow.biasDifference d) (dLow : 13 ≤ d)
    (bLow : 112 ≤ narrow.biasDifference) (bHigh : narrow.biasDifference ≤ 120)
    (fraction : narrow.fractionBits = target.fractionBits)
    (overflow : narrow.overflowMagnitude = target.maxFiniteMagnitude + 1)
    (nan : narrow.nanMagnitude = target.nanMagnitude)
    (width : narrow.width = target.width) (widthLow : 8 ≤ target.width)
    (widthHigh : target.width ≤ 16) :
    ComputesStochasticRounding target narrow.biasDifference d (stochasticToNarrow narrow) := by
  intro word random
  have dropped : 23 - narrow.fractionBits = d := by have := narrows.fraction; omega
  have dHigh : d < 32 := by have := narrows.fraction; omega
  have nanSmall := target.nanMagnitude_lt
  have overBelowNan : target.maxFiniteMagnitude + 1 ≤ target.nanMagnitude := by
    rw [maxFiniteMagnitude_succ]; exact specialMagnitude_le_nanMagnitude target
  have halfWord : 2 ^ (target.width - 1) ≤ 2 ^ 15 := Nat.pow_le_pow_right two_pos (by omega)
  unfold stochasticToNarrow
  list_instructions
  refine Program.run_one_of_executes rfl ?_
  simp only [dropped, overflow, nan, width, constantOf]
  generalize narrow.biasDifference = b at narrows bLow bHigh ⊢
  have signShift : (UInt32.ofNat (32 - target.width)).toNat = 32 - target.width :=
    toNat_ofNat_lt (by omega)
  have droppedShift : (UInt32.ofNat d).toNat = d := toNat_ofNat_lt (by omega)
  have keptShift : (UInt32.ofNat (32 - d)).toNat = 32 - d := toNat_ofNat_lt (by omega)
  execute_shift_right r1 h1 (UInt32.ofNat (32 - target.width)) (lt_32_of_toNat_lt (by omega))
  execute r2 h2
  execute r3 h3
  execute r4 h4
  execute_shift_right r5 h5 (UInt32.ofNat d) (lt_32_of_toNat_lt (by omega))
  execute_shift_left r6 h6 (UInt32.ofNat (32 - d)) (lt_32_of_toNat_lt (by omega))
  execute_shift_right r7 h7 23 (by decide)
  execute r8 h8
  execute r9 h9
  execute r10 h10
  execute r11 h11
  execute r12 h12
  replace h12 : r12 = if r11 < 31 then r11 else 31 := h12
  have limit12 := toNat_min31 h12
  execute_shift_right r13 h13 r12 (lt_32_of_toNat_lt (by omega))
  execute r14 h14
  execute r15 h15
  replace h15 : r15 = r14 &&& 31 := h15
  have limit15 := toNat_and_mask r14 5 31 rfl
  rw [← h15] at limit15
  execute_shift_left r16 h16 r15 (lt_32_of_toNat_lt (by omega))
  execute r17 h17
  execute r18 h18
  replace h18 : r18 = if r17 < 31 then r17 else 31 := h18
  have limit18 := toNat_min31 h18
  execute_shift_right r19 h19 r18 (lt_32_of_toNat_lt (by omega))
  execute r20 h20
  execute r21 h21
  execute r22 h22
  execute r23 h23
  execute r24 h24
  execute r25 h25
  execute r26 h26
  execute r27 h27
  refine ⟨r27, rfl, ?_⟩
  have magnitudeValue : FloatFormat.binary32.magnitudeOf word.toNat = r3.toNat := by
    have masked : r3 = word &&& 0x7fffffff := h3
    rw [masked, toNat_and_mask _ 31 _ rfl]; rfl
  have magnitudeSmall : r3.toNat < 2 ^ 31 := by
    rw [← magnitudeValue]; exact Nat.mod_lt _ (by norm_num)
  have significandValue : r10.toNat = 2 ^ 23 + r3.toNat % 2 ^ 23 := toNat_significand h9 h10
  have significandSmall : r10.toNat < 2 ^ 24 := by omega
  have fieldValue : r7.toNat = r3.toNat / 2 ^ 23 :=
    toNat_shiftRight_lt (show r7 = r3 >>> 23 from h7) (by decide)
  have exponentValue : r8.toNat = min r7.toNat b := by
    rw [toNat_min (show r8 = if r7 < UInt32.ofNat b then r7 else UInt32.ofNat b from h8),
      toNat_ofNat_lt (by omega)]
  have distanceValue : r11.toNat = b + d + 1 - r8.toNat := by
    have whole : (UInt32.ofNat (b + d + 1)).toNat = b + d + 1 := toNat_ofNat_lt (by omega)
    rw [toNat_sub_le (a := UInt32.ofNat (b + d + 1)) (b := r8) h11 (by omega), whole]
  have subnormalBelow : r13.toNat = r10.toNat / 2 ^ r11.toNat :=
    toNat_shiftRight_min h12 h13 significandSmall
  have subnormalPart : r20.toNat = r10.toNat % 2 ^ r11.toNat * 2 ^ 32 / 2 ^ r11.toNat :=
    toNat_subnormalPart h14 h15 h16 h17 h18 h19 h20 significandSmall (by omega)
  have rebased : b * 2 ^ 23 ≤ r3.toNat → r4.toNat = r3.toNat - b * 2 ^ 23 := by
    intro above
    have whole : (UInt32.ofNat (b * 2 ^ 23)).toNat = b * 2 ^ 23 := toNat_ofNat_lt (by omega)
    rw [toNat_sub_le (a := r3) (b := UInt32.ofNat (b * 2 ^ 23)) h4 (by omega), whole]
  have normalBelow : r5.toNat = r4.toNat / 2 ^ d := by
    rw [toNat_shiftRight_lt h5 (by omega), droppedShift]
  have normalPart : r6.toNat = r4.toNat % 2 ^ d * 2 ^ 32 / 2 ^ d :=
    toNat_shiftLeft_fraction h6 keptShift narrows.positive (by omega)
  have firstNormal : (UInt32.ofNat ((b + 1) * 2 ^ 23)).toNat = (b + 1) * 2 ^ 23 :=
    toNat_ofNat_lt (by omega)
  have belowChoice : r21.toNat =
      if r3.toNat < (b + 1) * 2 ^ 23 then r13.toNat else r5.toNat := by
    rw [toNat_ite_lt h21, firstNormal]
  have partChoice : r22.toNat =
      if r3.toNat < (b + 1) * 2 ^ 23 then r20.toNat else r6.toNat := by
    rw [toNat_ite_lt h22, firstNormal]
  obtain ⟨belowValue, partValue⟩ := roundedDown_of_branches target b d r3.toNat r21.toNat
    r22.toNat r10.toNat r11.toNat narrows (by omega) significandValue
    (by rw [distanceValue, exponentValue, fieldValue])
    (by
      rw [belowChoice]
      split_ifs
      · exact subnormalBelow
      · rw [normalBelow, rebased (by omega)])
    (by
      rw [partChoice]
      split_ifs
      · exact subnormalPart
      · rw [normalPart, rebased (by omega)])
  have bitValue : r23.toNat = if random.toNat < r22.toNat then 1 else 0 := toNat_bit h23
  have belowSmall : r21.toNat < 2 ^ 31 := by
    rw [belowChoice]
    split_ifs
    · rw [subnormalBelow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    · rw [normalBelow]
      refine Nat.div_lt_of_lt_mul (lt_of_lt_of_le r4.toNat_lt ?_)
      have : 2 ^ 13 ≤ 2 ^ d := Nat.pow_le_pow_right two_pos dLow
      omega
  have sumValue : r24.toNat = r21.toNat + r23.toNat := by
    rw [h24, UInt32.toNat_add, Nat.mod_eq_of_lt (by rw [bitValue]; split_ifs <;> omega)]
  have overValue : (UInt32.ofNat (target.maxFiniteMagnitude + 1)).toNat =
      target.maxFiniteMagnitude + 1 := toNat_ofNat_lt (by omega)
  have nanValue : (UInt32.ofNat target.nanMagnitude).toNat = target.nanMagnitude :=
    toNat_ofNat_lt (by omega)
  have limitedValue : r25.toNat = if r21.toNat < target.maxFiniteMagnitude + 1 then r24.toNat
      else target.maxFiniteMagnitude + 1 := by
    rw [toNat_ite_lt h25, overValue]
  have chosenValue : r26.toNat =
      if 0x7f800000 < r3.toNat then target.nanMagnitude else r25.toNat := by
    rw [toNat_ite_lt h26, nanValue]; rfl
  have signValue : r2.toNat = if 2 ^ 31 ≤ word.toNat then 2 ^ (target.width - 1) else 0 :=
    toNat_sign (a := 32 - target.width) (sourceWidth := 32) (targetWidth := target.width)
      signShift (by omega) (toNat_ofNat_lt (by omega)) (by omega) word.toNat_lt (by norm_num)
      h1 h2
  have resultSmall : r26.toNat < 2 ^ (target.width - 1) := by
    rw [chosenValue, limitedValue]
    split_ifs
    · exact nanSmall
    · rw [sumValue, bitValue]; split_ifs <;> omega
    · omega
  have value : r26.toNat = stochasticMagnitude target b d r3.toNat random.toNat := by
    unfold stochasticMagnitude
    dsimp only
    rw [chosenValue, limitedValue, sumValue, bitValue, ← belowValue, ← partValue]
    split_ifs <;> omega
  rw [magnitudeValue, ← value]
  exact toNat_withSign target rfl signValue resultSmall h27

theorem computes_f32ToF16Stochastic :
    ComputesStochasticRounding .binary16 112 13 f32ToF16Stochastic :=
  computes_stochasticToNarrow .binary16 .binary16 13 narrows_binary16 (by decide) (by decide)
    (by decide) rfl rfl rfl rfl (by decide) (by decide)

theorem computes_f32ToE5m2Stochastic :
    ComputesStochasticRounding .float8E5M2 112 21 f32ToE5m2Stochastic :=
  computes_stochasticToNarrow .float8E5M2 .float8E5M2 21 narrows_float8E5M2 (by decide)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)

theorem computes_f32ToE4m3Stochastic :
    ComputesStochasticRounding .float8E4M3 120 20 f32ToE4m3Stochastic :=
  computes_stochasticToNarrow .float8E4M3 .float8E4M3 20 narrows_float8E4M3 (by decide)
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide)

theorem computes_f32ToBf16Stochastic :
    ComputesStochasticRounding .bfloat16 0 16 f32ToBf16Stochastic := by
  intro word random
  unfold f32ToBf16Stochastic
  list_instructions
  refine Program.run_one_of_executes rfl ?_
  execute_shift_right r1 h1 16 (by decide)
  execute r2 h2
  execute r3 h3
  execute_shift_right r4 h4 16 (by decide)
  execute_shift_left r5 h5 16 (by decide)
  execute r6 h6
  execute r7 h7
  execute r8 h8
  execute r9 h9
  refine ⟨r9, rfl, ?_⟩
  have magnitudeValue : FloatFormat.binary32.magnitudeOf word.toNat = r3.toNat := by
    have masked : r3 = word &&& 0x7fffffff := h3
    rw [masked, toNat_and_mask _ 31 _ rfl]; rfl
  have magnitudeSmall : r3.toNat < 2 ^ 31 := by
    rw [← magnitudeValue]; exact Nat.mod_lt _ (by norm_num)
  have belowShift : r4.toNat = r3.toNat / 2 ^ 16 :=
    toNat_shiftRight_lt (show r4 = r3 >>> 16 from h4) (by decide)
  have partShift : r5.toNat = r3.toNat % 2 ^ 16 * 2 ^ 32 / 2 ^ 16 :=
    toNat_shiftLeft_fraction (show r5 = r3 <<< 16 from h5) rfl (by decide) (by decide)
  have belowValue : r4.toNat = FloatFormat.bfloat16.roundMagnitude .down
      (FloatFormat.binary32.splitMagnitude r3.toNat).1
      (FloatFormat.binary32.splitMagnitude r3.toNat).2 := by
    rw [roundMagnitude_narrow_same_bias .binary32 .bfloat16 16 narrows_bfloat16.fraction
      (by simpa using narrows_bfloat16.minimum) narrows_bfloat16.positive, roundShift_eq]
    exact belowShift
  have partValue : r5.toNat = awayCount 0 16 r3.toNat := by
    have dropped : droppedBits 0 16 (r3.toNat / 2 ^ 23) = 16 := by
      unfold droppedBits; split_ifs <;> omega
    have low : (FloatFormat.binary32.splitMagnitude r3.toNat).1 % 2 ^ 16 = r3.toNat % 2 ^ 16 := by
      have fractionBits : FloatFormat.binary32.fractionBits = 23 := rfl
      unfold splitMagnitude
      dsimp only
      rw [fractionBits]
      split_ifs <;> dsimp only <;> omega
    unfold awayCount
    rw [dropped, low]
    exact partShift
  have bitValue : r6.toNat = if random.toNat < r5.toNat then 1 else 0 := toNat_bit h6
  have belowSmall : r4.toNat < 2 ^ 15 := by omega
  have sumValue : r7.toNat = r4.toNat + r6.toNat := by
    rw [h7, UInt32.toNat_add, Nat.mod_eq_of_lt (by rw [bitValue]; split_ifs <;> omega)]
  have chosenValue : r8.toNat = if 0x7f800000 < r3.toNat then 0x7fc0 else r7.toNat :=
    toNat_ite_lt h8
  have signValue : r2.toNat = if 2 ^ 31 ≤ word.toNat then 2 ^ 15 else 0 :=
    toNat_sign (a := 16) (sourceWidth := 32) (targetWidth := 16) rfl (by norm_num) rfl rfl
      word.toNat_lt (by norm_num) h1 h2
  have resultSmall : r8.toNat < 2 ^ 15 := by
    rw [chosenValue, sumValue, bitValue]
    split_ifs <;> omega
  have value : r8.toNat = stochasticMagnitude .bfloat16 0 16 r3.toNat random.toNat := by
    have nanMagnitude : FloatFormat.bfloat16.nanMagnitude = 0x7fc0 := rfl
    have largest : FloatFormat.bfloat16.maxFiniteMagnitude = 0x7f7f := rfl
    unfold stochasticMagnitude
    dsimp only
    rw [chosenValue, sumValue, bitValue, nanMagnitude, largest, ← belowValue, ← partValue]
    split_ifs <;> omega
  rw [magnitudeValue, ← value]
  exact toNat_withSign .bfloat16 rfl signValue resultSmall h9

end ArcModel.Workaround
