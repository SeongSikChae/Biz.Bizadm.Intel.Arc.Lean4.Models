module

public import F32Add.Definition
public import F32Add.Rounding

@[expose] public section

/-! Unpacking a finite `binary32` pattern keeps its value, and packing a canonical value keeps its
value and the exponent of its last place when the packed pattern is finite. -/

namespace F32Add

open Float.Model Float.Model.UnpackedFloat ArcModel

theorem unpackSign_packComponents {spec : Format} {sign exponent mantissa} :
    unpackSign (packComponents spec sign exponent mantissa) = sign.toBitVec := by
  ext i hi
  have zero : i = 0 := by omega
  subst zero
  simp only [unpackSign, packComponents, BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  simp [BitVec.getLsbD_eq_getElem]

theorem exponentField_eq (bits : UInt32) :
    Binary32.exponentField bits =
      (unpackExponent (spec := binary32Format) bits.toBitVec).toNat := by
  simp [Binary32.exponentField, unpackExponent, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem fractionField_eq (bits : UInt32) :
    Binary32.fractionField bits =
      (unpackMantissa (spec := binary32Format) bits.toBitVec).toNat := by
  simp [Binary32.fractionField, unpackMantissa, BitVec.extractLsb'_toNat]

theorem signField_eq (bits : UInt32) :
    Binary32.signField bits = (unpackSign (spec := binary32Format) bits.toBitVec).toNat := by
  have := bits.toNat_lt
  simp [Binary32.signField, unpackSign, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

/-- The exponent of a finite value is the one the format prescribes for its magnitude. -/
def Canonical : UnpackedFloat → Prop
  | .finite _ m e _ => e = binary32Format.targetExponent (totalExponent m e)
  | _ => True

theorem sign_factor (b : BitVec 1) (q : ℝ) :
    signed (Sign.ofBitVec b) q = (-1) ^ b.toNat * q := by
  rcases (by omega : b.toNat = 0 ∨ b.toNat = 1) with h | h
  · have : b = 0#1 := BitVec.eq_of_toNat_eq (by simpa using h)
    subst this; simp [Sign.ofBitVec, signed]
  · have : b = 1#1 := BitVec.eq_of_toNat_eq (by simpa using h)
    subst this; simp [Sign.ofBitVec, signed]

theorem unpack_of_isFinite (bits : UInt32) (h : Binary32.IsFinite bits) :
    (UnpackedFloat.unpack binary32Format bits.toBitVec).isFinite = true ∧
      Canonical (UnpackedFloat.unpack binary32Format bits.toBitVec) ∧
      val (UnpackedFloat.unpack binary32Format bits.toBitVec) = Binary32.toReal bits := by
  have hE := exponentField_eq bits
  have hM := fractionField_eq bits
  have hS := signField_eq bits
  have ltE : (unpackExponent (spec := binary32Format) bits.toBitVec).toNat < 2 ^ 8 :=
    (unpackExponent (spec := binary32Format) bits.toBitVec).isLt
  have ltM : (unpackMantissa (spec := binary32Format) bits.toBitVec).toNat < 2 ^ 23 :=
    (unpackMantissa (spec := binary32Format) bits.toBitVec).isLt
  unfold Binary32.IsFinite at h
  unfold Binary32.toReal Binary32.significand Binary32.lastPlaceExponent UnpackedFloat.unpack
  rw [hE] at h
  rw [hE, hM, hS]
  simp only
  split
  · rename_i hall; rw [hall] at h; exact absurd (by decide) h
  · split
    · rename_i hz; rw [hz]
      split
      · rename_i hm; rw [hm]
        simp [UnpackedFloat.isFinite, Canonical, val]
      · rename_i hm
        have pos : 0 < (unpackMantissa (spec := binary32Format) bits.toBitVec).toNat :=
          Nat.pos_of_ne_zero fun z => hm (BitVec.eq_of_toNat_eq (by simpa using z))
        have log : (unpackMantissa (spec := binary32Format) bits.toBitVec).toNat.log2 < 23 :=
          (Nat.log2_lt (by omega)).2 ltM
        refine ⟨rfl, ?_, ?_⟩
        · simp only [Canonical, target_eq, totalExponent]
          have : (binary32Format.exponentBias : Int) = 127 := by decide
          simp only [this]
          simp
          omega
        · rw [val_finite, sign_factor]
          have : (binary32Format.exponentBias : Int) = 127 := by decide
          simp only [this]
          norm_num [mul_assoc]
    · rename_i hz
      have pos : 0 < (unpackExponent (spec := binary32Format) bits.toBitVec).toNat :=
        Nat.pos_of_ne_zero fun z => hz (BitVec.eq_of_toNat_eq (by simpa using z))
      have joined : (1#1 ++ (unpackMantissa (spec := binary32Format) bits.toBitVec)).toNat =
          2 ^ 23 + (unpackMantissa (spec := binary32Format) bits.toBitVec).toNat := by
        rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt ltM]; rfl
      have log :
          (2 ^ 23 + (unpackMantissa (spec := binary32Format) bits.toBitVec).toNat).log2 = 23 := by
        rw [Nat.log2_eq_iff (by omega)]
        constructor <;> omega
      have bias : (binary32Format.exponentBias : Int) = 127 := by decide
      refine ⟨rfl, ?_, ?_⟩
      · simp only [Canonical, target_eq, totalExponent, joined, log, bias]
        omega
      · rw [val_finite, sign_factor, joined, ite_eq_right (by omega), bias]
        have : max ((unpackExponent (spec := binary32Format) bits.toBitVec).toNat : Int) 1 =
            (unpackExponent (spec := binary32Format) bits.toBitVec).toNat := by omega
        rw [this]
        push_cast
        norm_num [mul_assoc]

/-- Exponent of the last place of a value; zero is packed with the smallest one. -/
def lastPlaceExponent : UnpackedFloat → Int
  | .finite _ _ e _ => e
  | _ => -149

theorem isFinite_of_pack (u : UnpackedFloat)
    (h : Binary32.IsFinite (UInt32.ofBitVec (UnpackedFloat.pack binary32Format u))) :
    u.isFinite = true := by
  unfold Binary32.IsFinite at h
  rw [exponentField_eq] at h
  cases u with
  | infinity s =>
    exact absurd (by simp [UnpackedFloat.pack, packedInfinity]) h
  | notANumber =>
    exact absurd (by simp [UnpackedFloat.pack, packedNaN]) h
  | zero s => rfl
  | finite s m e hm => rfl

theorem toReal_pack (u : UnpackedFloat) (canonical : Canonical u)
    (h : Binary32.IsFinite (UInt32.ofBitVec (UnpackedFloat.pack binary32Format u))) :
    Binary32.toReal (UInt32.ofBitVec (UnpackedFloat.pack binary32Format u)) = val u ∧
      Binary32.lastPlaceExponent (UInt32.ofBitVec (UnpackedFloat.pack binary32Format u)) =
        lastPlaceExponent u := by
  have finite := isFinite_of_pack u h
  unfold Binary32.IsFinite at h
  unfold Binary32.toReal Binary32.significand Binary32.lastPlaceExponent
  rw [exponentField_eq] at h
  rw [exponentField_eq, fractionField_eq, signField_eq]
  cases u with
  | infinity s => simp [UnpackedFloat.isFinite] at finite
  | notANumber => simp [UnpackedFloat.isFinite] at finite
  | zero s =>
    simp [UnpackedFloat.pack, packedZero, val, lastPlaceExponent]
  | finite s m e hm =>
    have bias : binary32Format.exponentBias = 127 := by decide
    have sign : (-1 : ℝ) ^ s.toBitVec.toNat = signed s 1 := by cases s <;> simp [Sign.toBitVec, signed]
    have scale : ∀ q : ℝ, signed s 1 * q = signed s q := by intro q; cases s <;> simp [signed]
    simp only [Canonical, target_eq, totalExponent] at canonical
    have below : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
    have above := Nat.log2_self_le (by omega : m ≠ 0)
    have small : m < 2 ^ 24 := lt_of_lt_of_le below (Nat.pow_le_pow_right (by norm_num) (by omega))
    unfold UnpackedFloat.pack at *
    simp only [bias] at *
    split at h
    · exact absurd (by simp [packedInfinity]) h
    · rename_i fits
      rw [ite_eq_right fits]
      split
      · rename_i normal
        have log : m.log2 = 23 := by simpa [mantissaBits_eq] using normal
        rw [log] at above canonical
        have big : (e + (127 : Nat) + (23 : Nat)).toNat < 256 := by
          simp only [Nat.reducePow] at fits; omega
        simp only [unpackExponent_packComponents, unpackMantissa_packComponents,
          unpackSign_packComponents, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt big, ite_eq_right (by omega), sign, val_finite, mul_assoc, scale]
        have frac : 2 ^ 23 + m % 2 ^ 23 = m := by omega
        have last : max (((e + (127 : Nat) + (23 : Nat)).toNat : Nat) : Int) 1 - 150 = e := by omega
        rw [frac, last]
        exact ⟨rfl, rfl⟩
      · rename_i subnormal
        have log : m.log2 ≠ 23 := by simpa [mantissaBits_eq] using subnormal
        have e149 : e = -149 := by omega
        have less : m < 2 ^ 23 := lt_of_lt_of_le below (Nat.pow_le_pow_right (by norm_num) (by omega))
        subst e149
        simp only [unpackExponent_packComponents, unpackMantissa_packComponents,
          unpackSign_packComponents, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt less, sign, val_finite, mul_assoc, scale]
        simp [lastPlaceExponent]

end F32Add
