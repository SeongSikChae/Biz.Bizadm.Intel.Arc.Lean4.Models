module

public import F32Add.Encoding

@[expose] public section

/-! The sum of two finite `binary32` patterns is rounded from the exact sum. -/

namespace F32Add

open Float.Model Float.Model.UnpackedFloat ArcModel

theorem branch_canonical (s : Sign) (q : Nat) (e t : Int) (zero : q = 0 → t ≤ -149)
    (canonical : q ≠ 0 → e = binary32Format.targetExponent (totalExponent q e)) (le : t ≤ e) :
    let u := if h : q = 0 then .zero s else .finite s q e (Nat.pos_of_ne_zero h)
    Canonical u ∧ t ≤ lastPlaceExponent u := by
  simp only
  split
  · rename_i h; exact ⟨trivial, zero h⟩
  · rename_i h; exact ⟨canonical h, le⟩

theorem roundWithAccuracy_canonical (s : Sign) (m : Nat) (e : Int) (hm : 0 < m)
    (he : e ≤ binary32Format.targetExponent (totalExponent m e)) :
    Canonical (roundWithAccuracy binary32Format s m e .exact) ∧
      binary32Format.targetExponent (totalExponent m e) ≤
        lastPlaceExponent (roundWithAccuracy binary32Format s m e .exact) := by
  set t := binary32Format.targetExponent (totalExponent m e) with ht
  obtain ⟨n, hn⟩ : ∃ n : Nat, t = e + n := ⟨(t - e).toNat, by omega⟩
  have hnt : (t - e).toNat = n := by omega
  have hlog : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
  have hlow := Nat.log2_self_le (by omega : m ≠ 0)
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
    hnt, ← hn]
  have ht149 : -149 ≤ t := by rw [ht, target_eq]; exact le_max_right _ _
  have large : t ≠ -149 → 2 ^ n * 2 ^ 23 ≤ m := by
    intro hne
    have big : n + 23 = m.log2 := by
      rw [target_eq] at ht
      unfold totalExponent at ht; omega
    rwa [← big, Nat.pow_add] at hlow
  refine branch_canonical _ _ _ _ ?_ ?_ (by omega) <;>
    generalize ((⟨m, false, false⟩ : ExtendedMantissa) >>> n).roundedMantissa = r at hr hh ⊢
  all_goals
    have hp : 0 < 2 ^ n := Nat.two_pow_pos n
    have lower : t ≠ -149 → 2 ^ 23 ≤ r := by
      intro hne
      by_contra less
      have := Nat.mul_le_mul_right (2 ^ n) (by omega : r + 1 ≤ 2 ^ 23)
      rw [Nat.add_mul, Nat.one_mul] at this
      have := large hne
      omega
    set n2 := (binary32Format.targetExponent (totalExponent r t) - t).toNat with hn2
    have shift : r < 2 ^ 24 ∧ n2 = 0 ∨ r = 2 ^ 24 ∧ n2 = 1 := by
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
        have full : r = 2 ^ 24 := by omega
        have log : r.log2 = 24 := by rw [full]; decide
        rw [log] at hn2
        omega
  · intro h
    rcases shift with ⟨_, none⟩ | ⟨full, one⟩
    · rw [none] at h
      have h : r = 0 := h
      by_contra
      have := lower (by omega)
      omega
    · rw [full, one] at h
      exact absurd h (by decide)
  · intro h
    rcases shift with ⟨hlt, none⟩ | ⟨full, one⟩
    · rw [none] at h ⊢
      have same : ((⟨r, false, false⟩ : ExtendedMantissa) >>> 0).mantissa = r := rfl
      rw [same] at h ⊢
      have low := Nat.log2_lt h |>.2 hlt
      simp only [target_eq, totalExponent]
      by_cases small : t = -149
      · omega
      · have log : r.log2 = 23 := (Nat.log2_eq_iff h).2 ⟨lower small, hlt⟩
        omega
    · have half : ((⟨2 ^ 24, false, false⟩ : ExtendedMantissa) >>> 1).mantissa = 2 ^ 23 := by decide
      have log : (2 ^ 23).log2 = 23 := by decide
      rw [full, one, half]
      simp only [target_eq, totalExponent, log]
      omega

theorem round_spec (s : Sign) (m : Nat) (e : Int) (hm : 0 < m) :
    Canonical (UnpackedFloat.round binary32Format s m e) ∧
      |val (UnpackedFloat.round binary32Format s m e) - signed s (m * (2 : ℝ) ^ e)| ≤
        (2 : ℝ) ^ (lastPlaceExponent (UnpackedFloat.round binary32Format s m e) - 1) := by
  have error := round_error s m e hm
  have shifted := totalExponent_shift m
    (e - binary32Format.targetExponent (totalExponent m e)).toNat e hm
  have h := roundWithAccuracy_canonical s
    (m <<< (e - binary32Format.targetExponent (totalExponent m e)).toNat)
    (e - (e - binary32Format.targetExponent (totalExponent m e)).toNat)
    (by rw [Nat.shiftLeft_eq]; positivity) (by rw [shifted]; omega)
  rw [shifted] at h
  exact ⟨h.1, error.trans (zpow_le_zpow_right₀ (by norm_num) (by
    have := h.2
    unfold UnpackedFloat.round decreaseExponent
    simp only
    omega))⟩

theorem decreaseExponent_val (m : Nat) (e t : Int) (h : t ≤ e) :
    ((decreaseExponent m e t).1 : ℝ) * (2 : ℝ) ^ t = m * (2 : ℝ) ^ e := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, e = t + k := ⟨(e - t).toNat, by omega⟩
  have : (e - t).toNat = k := by omega
  simp only [decreaseExponent, this]
  rw [Nat.shiftLeft_eq, hk, zpow_add₀ (by norm_num), zpow_natCast]
  push_cast; ring

theorem apply_cast (s : Sign) (m : Nat) : ((s.apply m : Int) : ℝ) = signed s m := by
  cases s <;> simp [Sign.apply, signed]

theorem signed_mul (s : Sign) (p q : ℝ) : signed s p * q = signed s (p * q) := by
  cases s <;> simp [signed]

theorem normalize_spec (m e : Int) (s : Sign) :
    Canonical (UnpackedFloat.normalize binary32Format m e s) ∧
      |val (UnpackedFloat.normalize binary32Format m e s) - m * (2 : ℝ) ^ e| ≤
        (2 : ℝ) ^ (lastPlaceExponent (UnpackedFloat.normalize binary32Format m e s) - 1) := by
  unfold UnpackedFloat.normalize
  rcases lt_trichotomy m 0 with h | h | h
  · have cast : (((-m).toNat : Nat) : ℝ) = -m := by
      have : (((-m).toNat : Nat) : Int) = -m := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have := round_spec .negative (-m).toNat e (by omega)
    rw [show compare m 0 = .lt from compare_lt_iff_lt.2 h]
    simpa [signed, cast] using this
  · subst h
    rw [show compare (0 : Int) 0 = .eq from by decide]
    refine ⟨trivial, ?_⟩
    simp only [val, Int.cast_zero, zero_mul, sub_zero, abs_zero]
    positivity
  · have cast : ((m.toNat : Nat) : ℝ) = m := by
      have : ((m.toNat : Nat) : Int) = m := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have := round_spec .positive m.toNat e (by omega)
    rw [show compare m 0 = .gt from compare_gt_iff_gt.2 h]
    simpa [signed, cast] using this

theorem add_spec (u v : UnpackedFloat) (hu : u.isFinite = true) (hv : v.isFinite = true)
    (cu : Canonical u) (cv : Canonical v) :
    Canonical (UnpackedFloat.add binary32Format u v) ∧
      |val (UnpackedFloat.add binary32Format u v) - (val u + val v)| ≤
        (2 : ℝ) ^ (lastPlaceExponent (UnpackedFloat.add binary32Format u v) - 1) := by
  cases u with
  | infinity s => simp [UnpackedFloat.isFinite] at hu
  | notANumber => simp [UnpackedFloat.isFinite] at hu
  | zero s =>
    cases v with
    | infinity s => simp [UnpackedFloat.isFinite] at hv
    | notANumber => simp [UnpackedFloat.isFinite] at hv
    | zero s' =>
      cases s <;> cases s' <;> simp [UnpackedFloat.add, Canonical, val] <;> positivity
    | finite s' m e h =>
      refine ⟨cv, ?_⟩
      simp only [UnpackedFloat.add, show val (.zero s) = 0 from rfl, zero_add, sub_self, abs_zero]
      positivity
  | finite s m e h =>
    cases v with
    | infinity s => simp [UnpackedFloat.isFinite] at hv
    | notANumber => simp [UnpackedFloat.isFinite] at hv
    | zero s' =>
      refine ⟨cu, ?_⟩
      simp only [UnpackedFloat.add, show val (.zero s') = 0 from rfl, add_zero, sub_self, abs_zero]
      positivity
    | finite s' m' e' h' =>
      have spec := normalize_spec
        (s.apply (decreaseExponent m e (min e e')).1 + s'.apply (decreaseExponent m' e' (min e e')).1)
        (min e e') .positive
      have exact : ((s.apply (decreaseExponent m e (min e e')).1 +
          s'.apply (decreaseExponent m' e' (min e e')).1 : Int) : ℝ) * (2 : ℝ) ^ (min e e') =
          val (.finite s m e h) + val (.finite s' m' e' h') := by
        rw [Int.cast_add, add_mul, apply_cast, apply_cast, signed_mul, signed_mul,
          decreaseExponent_val _ _ _ (min_le_left _ _), decreaseExponent_val _ _ _ (min_le_right _ _),
          val_finite, val_finite]
      rw [exact] at spec
      exact spec

theorem lastPlaceExponent_unpack (bits : UInt32) (h : Binary32.IsFinite bits) :
    lastPlaceExponent (UnpackedFloat.unpack binary32Format bits.toBitVec) ≤ 104 := by
  have field := exponentField_eq bits
  have below : (unpackExponent (spec := binary32Format) bits.toBitVec).toNat < 2 ^ 8 :=
    (unpackExponent (spec := binary32Format) bits.toBitVec).isLt
  have bias : (binary32Format.exponentBias : Int) = 127 := by decide
  unfold Binary32.IsFinite at h
  unfold UnpackedFloat.unpack
  simp only
  split
  · split <;> simp [lastPlaceExponent]
  · split
    · split
      · simp [lastPlaceExponent]
      · rename_i zero _
        rw [zero]
        simp [lastPlaceExponent, bias]
    · simp only [lastPlaceExponent, bias]; omega

theorem isFinite_pack (u : UnpackedFloat) (finite : u.isFinite = true) (canonical : Canonical u)
    (h : lastPlaceExponent u ≤ 104) :
    Binary32.IsFinite (UInt32.ofBitVec (UnpackedFloat.pack binary32Format u)) := by
  unfold Binary32.IsFinite
  rw [exponentField_eq]
  cases u with
  | infinity s => simp [UnpackedFloat.isFinite] at finite
  | notANumber => simp [UnpackedFloat.isFinite] at finite
  | zero s => simp [UnpackedFloat.pack, packedZero]
  | finite s m e hm =>
    have bias : binary32Format.exponentBias = 127 := by decide
    simp only [lastPlaceExponent] at h
    simp only [Canonical, target_eq] at canonical
    have small : (e + (127 : Nat) + (23 : Nat)).toNat < 255 := by omega
    unfold UnpackedFloat.pack
    simp only [bias]
    split
    · rename_i big
      exact absurd (show 256 ≤ (e + (127 : Nat) + (23 : Nat)).toNat + 1 from big) (by omega)
    split
    · simp only [unpackExponent_packComponents, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · simp

/-- Reading a finite pattern into the model keeps its value. -/
theorem ofBits_spec (bits : UInt32) (h : Binary32.IsFinite bits) :
    (Float32.Model.ofBits bits).unpack.isFinite = true ∧
      Canonical (Float32.Model.ofBits bits).unpack ∧
      val (Float32.Model.ofBits bits).unpack = Binary32.toReal bits := by
  obtain ⟨finite, canonical, value⟩ := unpack_of_isFinite bits h
  have packed := isFinite_pack _ finite canonical (lastPlaceExponent_unpack bits h)
  have again := unpack_of_isFinite _ packed
  exact ⟨again.1, again.2.1, by
    rw [← value, ← (toReal_pack _ canonical packed).1]; exact again.2.2⟩

end F32Add

open ArcModel F32Add in
theorem «R01-R17» (left right : UInt32) (left_finite : Binary32.IsFinite left)
    (right_finite : Binary32.IsFinite right) (sum_finite : Binary32.IsFinite (addBits left right)) :
    |Binary32.toReal (addBits left right) - (Binary32.toReal left + Binary32.toReal right)| ≤
      Binary32.ulp (addBits left right) / 2 := by
  obtain ⟨leftFinite, leftCanonical, leftValue⟩ := ofBits_spec left left_finite
  obtain ⟨rightFinite, rightCanonical, rightValue⟩ := ofBits_spec right right_finite
  obtain ⟨canonical, error⟩ := add_spec _ _ leftFinite rightFinite leftCanonical rightCanonical
  obtain ⟨value, place⟩ := toReal_pack _ canonical sum_finite
  rw [leftValue, rightValue] at error
  have value' : Binary32.toReal (addBits left right) = _ := value
  have place' : Binary32.lastPlaceExponent (addBits left right) = _ := place
  rw [Binary32.ulp, value', place', show ∀ k : Int, (2 : ℝ) ^ k / 2 = 2 ^ (k - 1) from fun k => by
    rw [zpow_sub₀ (by norm_num), zpow_one]]
  exact error
