module

public import ArcModel.Binary32

@[expose] public section

/-! Rounding error of the Lean core model of `binary32` arithmetic. -/

namespace F32Add

open Float.Model Float.Model.UnpackedFloat

/-- `em` describes `m` divided by `2 ^ n`: quotient, half bit, and remainder below the half bit. -/
structure Describes (em : ExtendedMantissa) (m n : Nat) : Prop where
  low : em.mantissa * 2 ^ n ≤ m
  high : m < (em.mantissa + 1) * 2 ^ n
  exact : em.roundBit = false → em.stickyBit = false → m = em.mantissa * 2 ^ n
  below : em.roundBit = false → em.stickyBit = true →
    em.mantissa * 2 ^ n < m ∧ 2 * (m - em.mantissa * 2 ^ n) < 2 ^ n
  half : em.roundBit = true → em.stickyBit = false → 2 * (m - em.mantissa * 2 ^ n) = 2 ^ n
  above : em.roundBit = true → em.stickyBit = true → 2 ^ n < 2 * (m - em.mantissa * 2 ^ n)

theorem describes_zero (m : Nat) : Describes ⟨m, false, false⟩ m 0 := by
  constructor <;> simp

theorem describes_shift {em : ExtendedMantissa} {m n : Nat} (h : Describes em m n) :
    Describes em.shiftRightOne m (n + 1) := by
  obtain ⟨q, r, s⟩ := em
  obtain ⟨low, high, hexact, hbelow, hhalf, habove⟩ := h
  simp only at *
  have hq : q = 2 * (q / 2) + q % 2 := by omega
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  have e1 : q * 2 ^ n = 2 * (q / 2 * 2 ^ n) + (q % 2) * 2 ^ n := by
    conv => lhs; rw [hq]
    rw [Nat.add_mul, Nat.mul_assoc]
  have e2 : (q + 1) * 2 ^ n = q * 2 ^ n + 2 ^ n := by rw [Nat.add_mul, Nat.one_mul]
  have e3 : q / 2 * (2 * 2 ^ n) = 2 * (q / 2 * 2 ^ n) := by ac_rfl
  have e4 : (q / 2 + 1) * (2 * 2 ^ n) = 2 * (q / 2 * 2 ^ n) + 2 * 2 ^ n := by
    rw [Nat.add_mul, e3]; omega
  have e5 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
  rcases Nat.mod_two_eq_zero_or_one q with hm | hm <;>
    cases r <;> cases s <;>
    simp only [ExtendedMantissa.shiftRightOne, hm, Nat.zero_mul, Nat.one_mul, Nat.add_zero] at * <;>
    (constructor <;> simp only [e5, e3, e4] <;> simp at * <;> omega)

theorem describes_shiftRight (m n : Nat) :
    Describes ((⟨m, false, false⟩ : ExtendedMantissa) >>> n) m n := by
  show Describes (n.repeat ExtendedMantissa.shiftRightOne _) m n
  induction n with
  | zero => exact describes_zero m
  | succ n ih => exact describes_shift ih

/-- The rounded quotient is within half a unit of `m / 2 ^ n`. -/
theorem rounded_half_ulp (m n : Nat) :
    let r := ((⟨m, false, false⟩ : ExtendedMantissa) >>> n).roundedMantissa
    2 * (r * 2 ^ n) ≤ 2 * m + 2 ^ n ∧ 2 * m ≤ 2 * (r * 2 ^ n) + 2 ^ n := by
  have h := describes_shiftRight m n
  generalize (⟨m, false, false⟩ : ExtendedMantissa) >>> n = em at h
  obtain ⟨q, r, s⟩ := em
  obtain ⟨low, high, hexact, hbelow, hhalf, habove⟩ := h
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  have e2 : (q + 1) * 2 ^ n = q * 2 ^ n + 2 ^ n := by rw [Nat.add_mul, Nat.one_mul]
  rcases Nat.mod_two_eq_zero_or_one q with hm | hm <;>
  cases r <;> cases s <;>
    simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
      Accuracy.roundToNearestEven, hm] at * <;>
    omega

theorem rounded_le (m n B : Nat) (h : m < 2 ^ (n + B)) :
    ((⟨m, false, false⟩ : ExtendedMantissa) >>> n).roundedMantissa ≤ 2 ^ B := by
  have h2 := (rounded_half_ulp m n).1
  generalize ((⟨m, false, false⟩ : ExtendedMantissa) >>> n).roundedMantissa = r at *
  by_contra hr
  have hr : 2 ^ B + 1 ≤ r := by omega
  have := Nat.mul_le_mul_right (2 ^ n) hr
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [Nat.pow_add, Nat.mul_comm (2 ^ n)] at h
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

noncomputable def val : UnpackedFloat → ℝ
  | .finite .positive m e _ => m * (2 : ℝ) ^ e
  | .finite .negative m e _ => -(m * (2 : ℝ) ^ e)
  | _ => 0

noncomputable def signed (s : Sign) (q : ℝ) : ℝ :=
  match s with
  | .positive => q
  | .negative => -q

theorem val_finite (s m e h) : val (.finite s m e h) = signed s (m * (2 : ℝ) ^ e) := by
  cases s <;> rfl

theorem exact_shift (r n : Nat) (h : n = 0 ∨ (n = 1 ∧ r % 2 = 0)) :
    ((⟨r, false, false⟩ : ExtendedMantissa) >>> n).mantissa * 2 ^ n = r := by
  rcases h with rfl | ⟨rfl, h⟩
  · show r * 2 ^ 0 = r; simp
  · show r / 2 * 2 ^ 1 = r; omega

abbrev binary32Format := Format.binary32

theorem minExponent_eq : binary32Format.minExponent = -149 := by decide
theorem mantissaBits_eq : binary32Format.mantissaBits = 24 := by decide

theorem target_eq (t : Int) : binary32Format.targetExponent t = max (t - 24) (-149) := by
  simp [Format.targetExponent, minExponent_eq, mantissaBits_eq]

theorem val_branch (s : Sign) (q : Nat) (e : Int) :
    val (if h : q = 0 then .zero s else .finite s q e (Nat.pos_of_ne_zero h)) = signed s (q * (2 : ℝ) ^ e) := by
  split
  · rename_i h; subst h; cases s <;> simp [val, signed]
  · exact val_finite ..

/-- Rounding a mantissa whose exponent is at most the target exponent moves the value by at most
half a unit. -/
theorem roundWithAccuracy_error (s : Sign) (m : Nat) (e : Int)
    (he : e ≤ binary32Format.targetExponent (totalExponent m e)) :
    |val (roundWithAccuracy binary32Format s m e .exact) - signed s (m * (2 : ℝ) ^ e)| ≤
      (2 : ℝ) ^ (binary32Format.targetExponent (totalExponent m e) - 1) := by
  set t := binary32Format.targetExponent (totalExponent m e) with ht
  obtain ⟨n, hn⟩ : ∃ n : Nat, t = e + n := ⟨(t - e).toNat, by omega⟩
  have hnt : (t - e).toNat = n := by omega
  have hlog : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
  have hb : m < 2 ^ (n + 24) := by
    refine lt_of_lt_of_le hlog (Nat.pow_le_pow_right (by norm_num) ?_)
    have := le_max_left (totalExponent m e - 24) (-149 : ℤ)
    rw [← target_eq, ← ht] at this
    unfold totalExponent at this; omega
  have hr := rounded_le m n 24 hb
  have hh := rounded_half_ulp m n
  simp only at hh
  unfold roundWithAccuracy
  simp only [shiftToTargetExponent, shiftToExponent, ExtendedMantissa.ofMantissaAndAccuracy, ← ht,
    hnt, ← hn, val_branch]
  generalize hrr : ((⟨m, false, false⟩ : ExtendedMantissa) >>> n).roundedMantissa = r at hr hh ⊢
  have ht149 : -149 ≤ t := by rw [ht, target_eq]; exact le_max_right _ _
  set n2 := (binary32Format.targetExponent (totalExponent r t) - t).toNat with hn2
  have hs : n2 = 0 ∨ (n2 = 1 ∧ r % 2 = 0) := by
    rw [target_eq] at hn2
    unfold totalExponent at hn2
    rcases Nat.lt_or_ge r (2 ^ 24) with hlt | hge
    · left
      have : r.log2 < 24 := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · subst h0; decide
        · exact (Nat.log2_lt (by omega)).2 hlt
      omega
    · right
      have : r = 2 ^ 24 := by omega
      subst this
      have : (2 ^ 24).log2 = 24 := by decide
      constructor
      · rw [hn2, this]; omega
      · decide
  have hx := exact_shift r n2 hs
  have h2 : (0 : ℝ) < 2 ^ e := by positivity
  have hv : ∀ q : Nat, q * 2 ^ n2 = r → (q : ℝ) * 2 ^ (t + n2) = r * 2 ^ n * 2 ^ e := by
    intro q hq
    rw [hn, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), ← hq]
    push_cast [zpow_natCast]; ring
  have key : |(r * 2 ^ n * 2 ^ e : ℝ) - m * 2 ^ e| ≤ 2 ^ (t - 1) := by
    have e1 : (2 : ℝ) ^ (t - 1) = 2 ^ n / 2 * 2 ^ e := by
      rw [hn, zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast]; ring
    rw [e1, ← sub_mul, abs_mul, abs_of_pos h2]
    refine mul_le_mul_of_nonneg_right ?_ h2.le
    have a1 : (2 * (r * 2 ^ n) : ℝ) ≤ 2 * m + 2 ^ n := by exact_mod_cast hh.1
    have a2 : (2 * m : ℝ) ≤ 2 * (r * 2 ^ n) + 2 ^ n := by exact_mod_cast hh.2
    rw [abs_le]; constructor <;> linarith
  have hq := hv _ hx
  rw [hq]
  cases s
  · simp only [signed]
    rw [neg_sub_neg, abs_sub_comm]; exact key
  · simpa only [signed] using key

theorem totalExponent_shift (m k : Nat) (e : Int) (hm : 0 < m) :
    totalExponent (m <<< k) (e - k) = totalExponent m e := by
  have : (m <<< k).log2 = m.log2 + k := by
    rw [Nat.shiftLeft_eq, Nat.log2_eq_iff (by positivity)]
    have h1 := Nat.log2_self_le (by omega : m ≠ 0)
    have h2 : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
    have hp : 0 < 2 ^ k := by positivity
    constructor
    · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h1
    · rw [Nat.add_right_comm, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right h2 hp
  unfold totalExponent; omega

theorem round_error (s : Sign) (m : Nat) (e : Int) (hm : 0 < m) :
    |val (UnpackedFloat.round binary32Format s m e) - signed s (m * (2 : ℝ) ^ e)| ≤
      (2 : ℝ) ^ (binary32Format.targetExponent (totalExponent m e) - 1) := by
  unfold UnpackedFloat.round decreaseExponent
  simp only
  set t := binary32Format.targetExponent (totalExponent m e) with ht
  set k := (e - t).toNat with hk
  have hte := totalExponent_shift m k e hm
  have h := roundWithAccuracy_error s (m <<< k) (e - k) (by rw [hte, ← ht]; omega)
  rw [hte, ← ht] at h
  have hv : ((m <<< k : Nat) : ℝ) * 2 ^ (e - (k : Int)) = m * 2 ^ e := by
    rw [Nat.shiftLeft_eq, zpow_sub₀ (by norm_num), zpow_natCast]
    push_cast
    have : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  rwa [hv] at h

end F32Add
