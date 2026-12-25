module

public import Workaround.Conversions
public import Workaround.Correctness
import ArcModel.FormatFields
import Workaround.Execution

@[expose] public section

open ArcModel Workaround

private theorem floor_mul_two_zpow (s : Nat) (e : Int) :
    ⌊(s : ℝ) * (2 : ℝ) ^ e⌋ = if 0 ≤ e then ((s * 2 ^ e.toNat : Nat) : Int)
      else ((s / 2 ^ (-e).toNat : Nat) : Int) := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [zpow_natCast, Int.toNat_natCast]
    have : (s : ℝ) * 2 ^ k = ((s * 2 ^ k : Nat) : ℝ) := by push_cast; ring
    rw [this, Int.floor_natCast]
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, e = -(k : Int) := ⟨(-e).toNat, by omega⟩
    rw [zpow_neg, zpow_natCast, neg_neg, Int.toNat_natCast, ← div_eq_mul_inv]
    have : ((2 : ℝ) ^ k) = ((2 ^ k : Nat) : ℝ) := by push_cast; ring
    rw [this, Int.floor_div_natCast, Int.floor_natCast, Int.natCast_ediv]

/-- The integer part of the `binary32` number with the magnitude bits `M`. -/
private def integerMagnitude (M : Nat) : Nat :=
  if 150 ≤ M / 2 ^ 23 then (2 ^ 23 + M % 2 ^ 23) * 2 ^ (M / 2 ^ 23 - 150)
  else (2 ^ 23 + M % 2 ^ 23) / 2 ^ (150 - M / 2 ^ 23)

private theorem floor_gridValue (M : Nat) :
    ⌊FloatFormat.binary32.gridValue M⌋ = (integerMagnitude M : Int) := by
  have fraction : M % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (Nat.two_pow_pos 23)
  have split : FloatFormat.binary32.gridValue M =
      (if M / 2 ^ 23 = 0 then M % 2 ^ 23 else 2 ^ 23 + M % 2 ^ 23 : Nat) *
        (2 : ℝ) ^ ((max (M / 2 ^ 23) 1 : Nat) - 150 : Int) := by
    unfold FloatFormat.gridValue FloatFormat.splitMagnitude
    dsimp only
    rw [show FloatFormat.binary32.fractionBits = 23 from rfl,
      show FloatFormat.binary32.minExponent = -149 from rfl]
    by_cases zero : M / 2 ^ 23 = 0
    · rw [ite_eq_left zero, ite_eq_left zero, zero]
      norm_num
    · rw [ite_eq_right zero, ite_eq_right zero]
      dsimp only
      congr 2
      omega
  unfold integerMagnitude
  rw [split, floor_mul_two_zpow]
  by_cases zero : M / 2 ^ 23 = 0
  · have negative : ¬(0 : Int) ≤ ((max 0 1 : Nat) : Int) - 150 := by norm_num
    have distance : (-(((max 0 1 : Nat) : Int) - 150)).toNat = 149 := by norm_num
    rw [zero, ite_eq_left rfl, ite_eq_right negative, distance, ite_eq_right (by norm_num),
      Nat.div_eq_of_lt (lt_trans fraction (by norm_num)),
      Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.add_lt_add_left fraction _) (by norm_num))]
  · rw [ite_eq_right zero, show max (M / 2 ^ 23) 1 = M / 2 ^ 23 by omega]
    by_cases large : 150 ≤ M / 2 ^ 23
    · rw [ite_eq_left (by omega), ite_eq_left large,
        show (((M / 2 ^ 23 : Nat) : Int) - 150).toNat = M / 2 ^ 23 - 150 by omega]
    · rw [ite_eq_right (by omega), ite_eq_right large,
        show (-(((M / 2 ^ 23 : Nat) : Int) - 150)).toNat = 150 - M / 2 ^ 23 by omega]

/-- The two words of a left shift of a 24-bit significand by 40 or less. -/
private theorem shiftLeft_words (significand distance : Nat) (small : significand < 2 ^ 24)
    (near : distance ≤ 40) :
    (if distance < 32 then significand * 2 ^ (distance % 2 ^ 5) % 2 ^ 32 else 0) +
      2 ^ 32 * (if distance < 32 then significand / 2 / 2 ^ (31 - distance % 2 ^ 5)
        else significand * 2 ^ (distance % 2 ^ 5) % 2 ^ 32) =
    significand * 2 ^ distance := by
  by_cases part : distance < 32
  · rw [ite_eq_left part, ite_eq_left part, Nat.mod_eq_of_lt (show distance < 2 ^ 5 from part)]
    have split : 2 ^ 32 = 2 ^ distance * 2 ^ (32 - distance) := by
      rw [← pow_add]; congr 1; omega
    have carry : significand / 2 / 2 ^ (31 - distance) = significand / 2 ^ (32 - distance) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']; congr 2; omega
    have low : significand * 2 ^ distance % 2 ^ 32 =
        significand % 2 ^ (32 - distance) * 2 ^ distance := by
      rw [split, Nat.mul_comm (2 ^ distance), Nat.mul_mod_mul_right]
    rw [carry, low]
    calc significand % 2 ^ (32 - distance) * 2 ^ distance +
          2 ^ 32 * (significand / 2 ^ (32 - distance))
        = (significand % 2 ^ (32 - distance) +
            2 ^ (32 - distance) * (significand / 2 ^ (32 - distance))) * 2 ^ distance := by
          conv_lhs => arg 2; rw [split]
          ring
      _ = significand * 2 ^ distance := by rw [Nat.mod_add_div]
  · have within : distance % 2 ^ 5 = distance - 32 := by omega
    have fits : significand * 2 ^ (distance - 32) < 2 ^ 32 :=
      calc significand * 2 ^ (distance - 32) < 2 ^ 24 * 2 ^ (distance - 32) :=
            Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _)
        _ ≤ 2 ^ 32 := by
          rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
    rw [ite_eq_right part, ite_eq_right part, within, Nat.zero_add, Nat.mod_eq_of_lt fits,
      Nat.mul_left_comm, ← pow_add]
    congr 2
    omega

/-- The program from `binary32` to `s64` always gives two words, and they hold the number with its
fraction dropped when a signed 64-bit integer can hold that. -/
theorem «R02-R6» : ∀ bits : UInt32, ∃ low high, f32ToS64.run [bits] = some [low, high] ∧
    ∀ negative value, FloatFormat.binary32.meaning bits.toNat = .number negative value →
      IsInRange true 64 (truncate negative value) →
      low.toNat + 2 ^ 32 * high.toNat = integerBits 64 (truncate negative value) := by
  intro word
  unfold f32ToS64
  list_instructions
  refine Program.run_two_of_executes rfl ?_
  execute r1 h1
  execute_shift_right r2 h2 23 (by decide)
  execute r3 h3
  execute r4 h4
  execute r5 h5
  execute r6 h6
  execute r7 h7
  have v7 : r7.toNat = min r6.toNat 31 := toNat_min h7
  execute_shift_right r8 h8 r7 (lt_32_of_toNat_lt (by
    have : (31 : UInt32).toNat = 31 := rfl; omega))
  execute r9 h9
  execute r10 h10
  have v10 : r10.toNat = r9.toNat % 2 ^ 5 := by rw [h10]; exact toNat_and_mask _ 5 _ rfl
  have within : r10.toNat < 32 := by rw [v10]; exact Nat.mod_lt _ (by norm_num)
  execute_shift_left r11 h11 r10 (lt_32_of_toNat_lt within)
  execute_shift_right r12 h12 1 (by decide)
  execute r13 h13
  have v13 : r13.toNat = 31 - r10.toNat := toNat_sub_le (a := 31) (b := r10) h13 (by
    have : (31 : UInt32).toNat = 31 := rfl; omega)
  execute_shift_right r14 h14 r13 (lt_32_of_toNat_lt (by omega))
  execute r15 h15
  execute r16 h16
  execute r17 h17
  execute r18 h18
  execute r19 h19
  execute r20 h20
  execute r21 h21
  execute r22 h22
  execute r23 h23
  execute r24 h24
  refine ⟨r23, r24, by
    simp only [List.mapM_cons, List.mapM_nil]
    rfl, ?_⟩
  intro negative value meaning range
  have magnitudeValue : FloatFormat.binary32.magnitudeOf word.toNat = r1.toNat := by
    rw [h1, toNat_and_mask word 31 _ rfl]; rfl
  have finite : negative = decide (2 ^ 31 ≤ word.toNat) ∧
      value = FloatFormat.binary32.gridValue r1.toNat := by
    have number := FloatFormat.binary32.meaning_of_hasInfinity word.toNat word.toNat_lt rfl
    rw [meaning, magnitudeValue] at number
    split_ifs at number with ones zero
    injection number with sign magnitude
    exact ⟨sign, magnitude⟩
  obtain ⟨sign, magnitude⟩ := finite
  set unsigned := integerMagnitude r1.toNat with unsignedValue
  have truncated : truncate negative value =
      if negative then -(unsigned : Int) else (unsigned : Int) := by
    unfold truncate; rw [magnitude, floor_gridValue]
  have bounded : unsigned ≤ 2 ^ 63 := by
    have low : integerMin true 64 = -(2 ^ 63 : Nat) := by
      unfold integerMin; norm_num
    have high : integerMax true 64 = (2 ^ 63 : Nat) - 1 := by
      unfold integerMax; norm_num
    obtain ⟨a, b⟩ := range
    rw [truncated] at a b
    rw [low] at a
    rw [high] at b
    split_ifs at a b <;> omega
  have v2 : r2.toNat = r1.toNat / 2 ^ 23 := toNat_shiftRight_lt h2 (by decide)
  have v4 : r4.toNat = 2 ^ 23 + r1.toNat % 2 ^ 23 := toNat_significand h3 h4
  have significandSmall : r4.toNat < 2 ^ 24 := by omega
  have small : r2.toNat ≤ 190 := by
    by_contra large
    have : 2 ^ 23 * 2 ^ 41 ≤ unsigned := by
      rw [unsignedValue, integerMagnitude, ← v2, ← v4, ite_eq_left (by omega)]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos (by omega))
    omega
  have parts : r17.toNat + 2 ^ 32 * r18.toNat = unsigned := by
    have v17 : r17.toNat = if r2.toNat < 151 then r8.toNat else r15.toNat := by
      rw [toNat_ite_lt h17]; rfl
    have v18 : r18.toNat = if r2.toNat < 151 then 0 else r16.toNat := by
      rw [toNat_ite_lt h18]; rfl
    rw [v17, v18, unsignedValue, integerMagnitude, ← v2, ← v4]
    by_cases short : r2.toNat < 151
    · rw [ite_eq_left short, ite_eq_left short, Nat.mul_zero, Nat.add_zero]
      have v5 : r5.toNat = min r2.toNat 150 := toNat_min h5
      have v6 : r6.toNat = 150 - r5.toNat := toNat_sub_le (a := 150) (b := r5) h6 (by
        have : (150 : UInt32).toNat = 150 := rfl; omega)
      have v8 : r8.toNat = r4.toNat / 2 ^ r7.toNat := toNat_shiftRight_lt h8 (by omega)
      rw [v8]
      by_cases whole : 150 ≤ r2.toNat
      · rw [ite_eq_left whole, show r7.toNat = 0 by omega, show r2.toNat - 150 = 0 by omega,
          pow_zero, Nat.div_one, Nat.mul_one]
      · rw [ite_eq_right whole]
        rcases le_or_gt (150 - r2.toNat) 31 with near | far
        · rw [show r7.toNat = 150 - r2.toNat by omega]
        · rw [show r7.toNat = 31 by omega,
            Nat.div_eq_of_lt (lt_trans significandSmall (by norm_num)),
            Nat.div_eq_of_lt (lt_of_lt_of_le significandSmall
              (Nat.pow_le_pow_right two_pos (by omega)))]
    · rw [ite_eq_right short, ite_eq_right short, ite_eq_left (by omega : 150 ≤ r2.toNat)]
      have v9 : r9.toNat = r2.toNat - 150 := toNat_sub_le (a := r2) (b := 150) h9 (by
        have : (150 : UInt32).toNat = 150 := rfl; omega)
      have v15 : r15.toNat = if r9.toNat < 32 then r11.toNat else 0 := by
        rw [toNat_ite_lt h15]; rfl
      have v16 : r16.toNat = if r9.toNat < 32 then r14.toNat else r11.toNat := by
        rw [toNat_ite_lt h16]; rfl
      have v11 : r11.toNat = r4.toNat * 2 ^ r10.toNat % 2 ^ 32 := by
        rw [h11, UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt within, Nat.shiftLeft_eq]
      have v12 : r12.toNat = r4.toNat / 2 := toNat_shiftRight_lt (b := 1) h12 (by decide)
      have v14 : r14.toNat = r4.toNat / 2 / 2 ^ (31 - r10.toNat) := by
        rw [toNat_shiftRight_lt h14 (by omega), v12, v13]
      rw [v15, v16, v14, v11, v10, ← v9]
      exact shiftLeft_words r4.toNat r9.toNat significandSmall (by omega)
  have v19 : r19.toNat = if r17.toNat = 0 then 0 else 1 := by
    have zero : (r17 = 0) ↔ r17.toNat = 0 := by rw [← UInt32.toNat_inj]; rfl
    rw [show r19 = if r17 = 0 then 0 else 1 from h19]
    simp only [zero]
    split_ifs <;> rfl
  have v20 : r20.toNat = (2 ^ 32 - r17.toNat + 0) % 2 ^ 32 := by
    rw [h20, UInt32.toNat_sub]; rfl
  have v21 : r21.toNat = (2 ^ 32 - r18.toNat + 0) % 2 ^ 32 := by
    rw [h21, UInt32.toNat_sub]; rfl
  have v22 : r22.toNat = (2 ^ 32 - r19.toNat + r21.toNat) % 2 ^ 32 := by
    rw [h22, UInt32.toNat_sub]
  have v23 : r23.toNat = if word.toNat < 2 ^ 31 then r17.toNat else r20.toNat := by
    rw [toNat_ite_lt h23]; rfl
  have v24 : r24.toNat = if word.toNat < 2 ^ 31 then r18.toNat else r22.toNat := by
    rw [toNat_ite_lt h24]; rfl
  have lowSmall : r17.toNat < 2 ^ 32 := r17.toNat_lt
  have highSmall : r18.toNat < 2 ^ 32 := r18.toNat_lt
  rw [truncated, sign, v23, v24]
  unfold integerBits
  by_cases positive : word.toNat < 2 ^ 31
  · have n : decide (2 ^ 31 ≤ word.toNat) = false := decide_eq_false (by omega)
    rw [n, ite_eq_left positive, ite_eq_left positive, ite_eq_right Bool.false_ne_true]
    omega
  · have n : decide (2 ^ 31 ≤ word.toNat) = true := decide_eq_true (by omega)
    rw [n, ite_eq_right positive, ite_eq_right positive, ite_eq_left rfl, v20, v22, v21, v19]
    split_ifs <;> omega
