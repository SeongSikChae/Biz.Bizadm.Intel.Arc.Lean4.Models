module

public import Workaround.Conversions
public import Workaround.Correctness
import ArcModel.FormatFields
import ArcModel.GridValue
import ArcModel.SignedMagnitude
import Workaround.Execution

@[expose] public section

open ArcModel Workaround

/-- The `bfloat16` magnitude of a finite `float8E5M2` magnitude. -/
private def widenedMagnitude (m : Nat) : Nat :=
  if m = 0 then 0 else if m = 1 then 0x3780 else if m = 2 then 0x3800
  else if m = 3 then 0x3840 else m * 32 + 0x3800

private theorem gridValue_widenedMagnitude (m : Nat) :
    FloatFormat.bfloat16.gridValue (widenedMagnitude m) = FloatFormat.float8E5M2.gridValue m := by
  have narrow : ∀ steps s : Nat, s ≤ 8 → (steps = 0 ∨ 4 ≤ s) →
      FloatFormat.float8E5M2.gridValue (steps * 4 + s) = s * (2 : ℝ) ^ (-16 + steps : Int) :=
    fun steps s a b => FloatFormat.float8E5M2.gridValue_add steps s a b
  have wide : ∀ steps s : Nat, s ≤ 256 → (steps = 0 ∨ 128 ≤ s) →
      FloatFormat.bfloat16.gridValue (steps * 128 + s) = s * (2 : ℝ) ^ (-133 + steps : Int) :=
    fun steps s a b => FloatFormat.bfloat16.gridValue_add steps s a b
  by_cases small : m < 4
  · interval_cases m
    · rw [show widenedMagnitude 0 = 0 from rfl, FloatFormat.gridValue_zero,
        FloatFormat.gridValue_zero]
    · refine (wide 110 128 (by norm_num) (by norm_num)).trans
        (Eq.trans ?_ (narrow 0 1 (by norm_num) (by norm_num)).symm)
      norm_num
    · refine (wide 111 128 (by norm_num) (by norm_num)).trans
        (Eq.trans ?_ (narrow 0 2 (by norm_num) (by norm_num)).symm)
      norm_num
    · refine (wide 111 192 (by norm_num) (by norm_num)).trans
        (Eq.trans ?_ (narrow 0 3 (by norm_num) (by norm_num)).symm)
      norm_num
  · obtain ⟨steps, s, rfl, low, high⟩ : ∃ steps s, m = steps * 4 + s ∧ 4 ≤ s ∧ s < 8 :=
      ⟨m / 4 - 1, 4 + m % 4, by omega, by omega, by omega⟩
    have image : widenedMagnitude (steps * 4 + s) = (steps + 112) * 128 + s * 32 := by
      unfold widenedMagnitude
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      omega
    rw [image, wide _ _ (by omega) (by omega), narrow _ _ (by omega) (by omega)]
    have e : (-133 + ((steps + 112 : Nat) : Int)) = (-16 + (steps : Int)) - 5 := by omega
    rw [e, zpow_sub₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
    push_cast
    ring

/-- The program from `float8E5M2` to `bfloat16` gives a pattern with the same meaning: the same
number, zero with the same sign, infinity of the same sign, or a NaN for a NaN. -/
theorem «R02-R4» : ∀ bits : UInt32, bits.toNat < 2 ^ FloatFormat.float8E5M2.width →
    ∃ result, e5m2ToBf16.run [bits] = some [result] ∧
      result.toNat < 2 ^ FloatFormat.bfloat16.width ∧
      FloatFormat.bfloat16.meaning result.toNat = FloatFormat.float8E5M2.meaning bits.toNat := by
  intro word inside
  have inside8 : word.toNat < 256 := inside
  unfold e5m2ToBf16
  list_instructions
  refine Program.run_one_of_executes rfl ?_
  execute r1 h1
  execute_shift_left r2 h2 8 (by decide)
  execute r3 h3
  execute_shift_left r4 h4 5 (by decide)
  execute r5 h5
  execute r6 h6
  execute r7 h7
  execute r8 h8
  execute r9 h9
  execute r10 h10
  execute r11 h11
  execute r12 h12
  refine ⟨r12, by read_operand, ?_⟩
  have h5 : r5 = r4 + 0x3800 := h5
  have h6 : r6 = if r3 = 1 then 0x3780 else 0 := h6
  have h7 : r7 = if r3 = 2 then 0x3800 else r6 := h7
  have h8 : r8 = if r3 = 3 then 0x3840 else r7 := h8
  have h9 : r9 = if r3 < 4 then r8 else r5 := h9
  have h10 : r10 = if r3 = 0x7c then 0x7f80 else 0x7fc0 := h10
  have h11 : r11 = if r3 < 0x7c then r9 else r10 := h11
  have mv : r3.toNat = word.toNat % 2 ^ 7 := by rw [h3]; exact toNat_and_mask _ 7 _ rfl
  have m7 : r3.toNat < 128 := by rw [mv]; exact Nat.mod_lt _ (by norm_num)
  have sv : r2.toNat = if 2 ^ 7 ≤ word.toNat then 2 ^ 15 else 0 := by
    have amount : (8 : UInt32).toNat = 8 := rfl
    rw [h2, UInt32.toNat_shiftLeft, amount, Nat.mod_eq_of_lt (by norm_num : 8 < 32),
      Nat.shiftLeft_eq, h1, toNat_and_bit word 7 _ rfl]
    by_cases h : 2 ^ 7 ≤ word.toNat
    · have : word.toNat / 2 ^ 7 % 2 = 1 := by omega
      rw [ite_eq_left h, this]; rfl
    · have : word.toNat / 2 ^ 7 % 2 = 0 := by omega
      rw [ite_eq_right h, this]; rfl
  have v5 : r5.toNat = r3.toNat * 32 + 0x3800 := by
    have amount : (5 : UInt32).toNat = 5 := rfl
    have offset : (0x3800 : UInt32).toNat = 0x3800 := rfl
    rw [h5, UInt32.toNat_add, offset, h4, UInt32.toNat_shiftLeft, amount,
      Nat.mod_eq_of_lt (by norm_num : 5 < 32), Nat.shiftLeft_eq]
    omega
  have equalOf : ∀ (x : UInt32) (n : Nat), n < 2 ^ 32 → (x = UInt32.ofNat n ↔ x.toNat = n) :=
    fun x n h => by rw [← UInt32.toNat_inj, toNat_ofNat_lt h]
  have number : r3.toNat < 0x7c → r11.toNat = widenedMagnitude r3.toNat := by
    intro finite
    have c4 : (r3 < 4) ↔ r3.toNat < 4 := UInt32.lt_iff_toNat_lt
    have c7c : (r3 < 0x7c) ↔ r3.toNat < 0x7c := UInt32.lt_iff_toNat_lt
    have e1 : (r3 = 1) ↔ r3.toNat = 1 := equalOf r3 1 (by norm_num)
    have e2 : (r3 = 2) ↔ r3.toNat = 2 := equalOf r3 2 (by norm_num)
    have e3 : (r3 = 3) ↔ r3.toNat = 3 := equalOf r3 3 (by norm_num)
    rw [h11, ite_eq_left (c7c.2 finite), h9, h8, h7, h6]
    unfold widenedMagnitude
    simp only [c4, e1, e2, e3]
    split_ifs <;> first | rfl | omega
  have special : ¬r3.toNat < 0x7c → r11.toNat = if r3.toNat = 0x7c then 0x7f80 else 0x7fc0 := by
    intro big
    have c7c : (r3 < 0x7c) ↔ r3.toNat < 0x7c := UInt32.lt_iff_toNat_lt
    have e : (r3 = 0x7c) ↔ r3.toNat = 0x7c := equalOf r3 0x7c (by norm_num)
    rw [h11, ite_eq_right (mt c7c.1 big), h10]
    simp only [e]
    split_ifs <;> rfl
  have largest : FloatFormat.bfloat16.maxFiniteMagnitude = 0x7f7f := rfl
  have finiteBound : r3.toNat < 0x7c →
      widenedMagnitude r3.toNat ≤ FloatFormat.bfloat16.maxFiniteMagnitude := by
    intro h
    rw [largest]; unfold widenedMagnitude; split_ifs <;> omega
  have magnitude : r11.toNat < 2 ^ 15 := by
    by_cases h : r3.toNat < 0x7c
    · rw [number h]
      have := finiteBound h
      omega
    · rw [special h]; split_ifs <;> omega
  have signed : r12.toNat =
      FloatFormat.bfloat16.withSign (decide (2 ^ 7 ≤ word.toNat)) r11.toNat :=
    toNat_withSign .bfloat16 (width := 16) rfl sv magnitude h12
  have source : FloatFormat.float8E5M2.magnitudeOf word.toNat = r3.toNat := by rw [mv]; rfl
  have field : word.toNat / 2 ^ 2 % 2 ^ 5 = r3.toNat / 4 := by omega
  have fraction : word.toNat % 2 ^ 2 = r3.toNat % 4 := by omega
  refine ⟨?_, ?_⟩
  · rw [signed]
    exact FloatFormat.bfloat16.withSign_lt _ _ magnitude
  rw [FloatFormat.float8E5M2.meaning_of_hasInfinity word.toNat inside rfl,
    show FloatFormat.float8E5M2.fractionBits = 2 from rfl,
    show FloatFormat.float8E5M2.core.exponentBits = 5 from rfl,
    show FloatFormat.float8E5M2.width = 8 from rfl, field, fraction, source, signed,
    show 8 - 1 = 7 from rfl]
  generalize decide (2 ^ 7 ≤ word.toNat) = negative
  by_cases finite : r3.toNat < 0x7c
  · rw [ite_eq_right (by omega), number finite,
      FloatFormat.bfloat16.meaning_withSign_of_le negative _ (finiteBound finite),
      gridValue_widenedMagnitude]
  · rw [ite_eq_left (by omega), special finite]
    by_cases infinite : r3.toNat = 0x7c
    · have zero : r3.toNat % 4 = 0 := by omega
      rw [ite_eq_left infinite, ite_eq_left zero]
      exact FloatFormat.bfloat16.meaning_withSign_infinity negative rfl
    · have nonzero : r3.toNat % 4 ≠ 0 := by omega
      rw [ite_eq_right infinite, ite_eq_right nonzero]
      cases negative <;> rfl
