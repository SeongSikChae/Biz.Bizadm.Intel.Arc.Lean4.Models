module

public import ArcModel.FloatFormat

public section

/-! What the sign, exponent and fraction fields of a pattern stand for. -/

namespace ArcModel.FloatFormat

open Float.Model UnpackedFloat

variable (format : FloatFormat) (bits : Nat)

theorem width_sub_one : format.width - 1 = format.core.exponentBits + format.fractionBits := by
  unfold width fractionBits Format.numBits
  omega

theorem magnitudeOf_div :
    format.magnitudeOf bits / 2 ^ format.fractionBits =
      bits / 2 ^ format.fractionBits % 2 ^ format.core.exponentBits := by
  rw [magnitudeOf, width_sub_one, Nat.add_comm, Nat.pow_add, Nat.mod_mul_right_div_self]

theorem magnitudeOf_mod :
    format.magnitudeOf bits % 2 ^ format.fractionBits = bits % 2 ^ format.fractionBits := by
  rw [magnitudeOf, width_sub_one]
  exact Nat.mod_mod_of_dvd bits (Nat.pow_dvd_pow 2 (Nat.le_add_left _ _))

theorem isNegative_eq (h : bits < 2 ^ format.width) :
    format.isNegative bits = decide (2 ^ (format.width - 1) ≤ bits) := by
  have positiveWidth : format.width = format.width - 1 + 1 := by
    unfold width Format.numBits
    omega
  have below : bits < 2 ^ (format.width - 1) * 2 := by
    rw [← Nat.pow_succ, Nat.succ_eq_add_one, ← positiveWidth]
    exact h
  have small : bits / 2 ^ (format.width - 1) < 2 := Nat.div_lt_of_lt_mul below
  have one : 1 ≤ bits / 2 ^ (format.width - 1) ↔ 2 ^ (format.width - 1) ≤ bits :=
    Nat.one_le_div_iff (Nat.two_pow_pos _)
  rw [isNegative, Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  rw [← one, Nat.mod_eq_of_lt small]
  generalize bits / 2 ^ (format.width - 1) = top at small ⊢
  omega

theorem minExponent_eq :
    format.minExponent =
      1 - (2 ^ (format.core.exponentBits - 1) - 1 : Int) - (format.fractionBits : Int) := by
  unfold minExponent fractionBits Format.minExponent Format.mantissaBits
  push_cast
  omega

theorem splitMagnitude_magnitudeOf :
    format.splitMagnitude (format.magnitudeOf bits) =
      if bits / 2 ^ format.fractionBits % 2 ^ format.core.exponentBits = 0 then
        (bits % 2 ^ format.fractionBits, format.minExponent)
      else
        (2 ^ format.fractionBits + bits % 2 ^ format.fractionBits,
          format.minExponent +
            (bits / 2 ^ format.fractionBits % 2 ^ format.core.exponentBits - 1 : Nat)) := by
  unfold splitMagnitude
  dsimp only
  rw [magnitudeOf_div, magnitudeOf_mod]

theorem gridValue_magnitudeOf :
    let exponentField := bits / 2 ^ format.fractionBits % 2 ^ format.core.exponentBits
    let fraction := bits % 2 ^ format.fractionBits
    let bias : Int := 2 ^ (format.core.exponentBits - 1) - 1
    format.gridValue (format.magnitudeOf bits) =
      if exponentField = 0 then (fraction : ℝ) / 2 ^ format.fractionBits * (2 : ℝ) ^ (1 - bias)
      else (1 + (fraction : ℝ) / 2 ^ format.fractionBits) *
        (2 : ℝ) ^ ((exponentField : Int) - bias) := by
  intro exponentField fraction bias
  have two : (2 : ℝ) ≠ 0 := two_ne_zero
  have minimum : format.minExponent = 1 - bias - (format.fractionBits : Int) :=
    format.minExponent_eq
  rw [gridValue, splitMagnitude_magnitudeOf]
  change _ = if exponentField = 0 then _ else _
  split_ifs with zero
  · change (fraction : ℝ) * (2 : ℝ) ^ format.minExponent = _
    rw [minimum, zpow_sub₀ two, zpow_natCast]
    ring
  · change ((2 ^ format.fractionBits + fraction : Nat) : ℝ) *
      (2 : ℝ) ^ (format.minExponent + (exponentField - 1 : Nat)) = _
    have shifted : format.minExponent + (exponentField - 1 : Nat) =
        (exponentField : Int) - bias - (format.fractionBits : Int) := by
      change exponentField ≠ 0 at zero
      omega
    rw [shifted, zpow_sub₀ two ((exponentField : Int) - bias), zpow_natCast]
    push_cast
    field_simp

theorem meaning_of_hasInfinity (h : bits < 2 ^ format.width) (infinite : format.hasInfinity = true) :
    format.meaning bits =
      if bits / 2 ^ format.fractionBits % 2 ^ format.core.exponentBits =
          2 ^ format.core.exponentBits - 1 then
        if bits % 2 ^ format.fractionBits = 0 then
          .infinity (decide (2 ^ (format.width - 1) ≤ bits))
        else .nan
      else .number (decide (2 ^ (format.width - 1) ≤ bits))
        (format.gridValue (format.magnitudeOf bits)) := by
  set pattern : BitVec format.core.numBits := BitVec.ofNat _ bits with patternEq
  have patternValue : pattern.toNat = bits := by
    rw [patternEq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h
  have mantissaValue : (unpackMantissa pattern).toNat = bits % 2 ^ format.fractionBits := by
    rw [unpackMantissa, BitVec.extractLsb'_toNat, patternValue, Nat.shiftRight_zero]
    rfl
  have exponentValue : (unpackExponent pattern).toNat =
      bits / 2 ^ format.fractionBits % 2 ^ format.core.exponentBits := by
    rw [unpackExponent, BitVec.extractLsb'_toNat, patternValue, Nat.shiftRight_eq_div_pow]
    rfl
  have signValue : (Sign.ofBitVec (unpackSign pattern) == .negative) =
      decide (2 ^ (format.width - 1) ≤ bits) := by
    have top : (unpackSign pattern).toNat = bits / 2 ^ (format.width - 1) % 2 := by
      rw [unpackSign, BitVec.extractLsb'_toNat, patternValue, Nat.shiftRight_eq_div_pow,
        width_sub_one, Nat.add_comm format.core.exponentBits]
      rfl
    rw [← format.isNegative_eq bits h, isNegative, ← top, Sign.ofBitVec]
    generalize unpackSign pattern = sign
    revert sign
    decide
  have allOnes : unpackExponent pattern = -1#_ ↔
      bits / 2 ^ format.fractionBits % 2 ^ format.core.exponentBits =
        2 ^ format.core.exponentBits - 1 := by
    rw [← exponentValue, ← BitVec.toNat_inj, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
  have exponentZero : unpackExponent pattern = 0#_ ↔
      bits / 2 ^ format.fractionBits % 2 ^ format.core.exponentBits = 0 := by
    rw [← exponentValue, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.zero_mod]
  have mantissaZero : unpackMantissa pattern = 0#_ ↔ bits % 2 ^ format.fractionBits = 0 := by
    rw [← mantissaValue, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.zero_mod]
  have bias : (format.core.exponentBias : Int) = 2 ^ (format.core.exponentBits - 1) - 1 := by
    have positive : 1 ≤ 2 ^ (format.core.exponentBits - 1) := Nat.one_le_two_pow
    unfold Format.exponentBias
    push_cast [positive]
    rfl
  have minimum := format.minExponent_eq
  have split := format.splitMagnitude_magnitudeOf bits
  unfold meaning decode
  rw [ite_eq_left infinite, ← patternEq]
  unfold UnpackedFloat.unpack
  dsimp only
  by_cases ones : bits / 2 ^ format.fractionBits % 2 ^ format.core.exponentBits =
      2 ^ format.core.exponentBits - 1
  · rw [ite_eq_left (allOnes.2 ones), ite_eq_left ones]
    by_cases fraction : bits % 2 ^ format.fractionBits = 0
    · rw [ite_eq_left (mantissaZero.2 fraction), ite_eq_left fraction]
      exact congrArg Meaning.infinity signValue
    · rw [ite_eq_right (mt mantissaZero.1 fraction), ite_eq_right fraction]
  · rw [ite_eq_right (mt allOnes.1 ones), ite_eq_right ones]
    by_cases zero : bits / 2 ^ format.fractionBits % 2 ^ format.core.exponentBits = 0
    · rw [ite_eq_left (exponentZero.2 zero)]
      rw [ite_eq_left zero] at split
      by_cases fraction : bits % 2 ^ format.fractionBits = 0
      · rw [dite_eq_left (mantissaZero.2 fraction)]
        dsimp only
        rw [signValue, gridValue, split]
        dsimp only
        rw [fraction, Nat.cast_zero, zero_mul]
      · rw [dite_eq_right (mt mantissaZero.1 fraction)]
        dsimp only
        rw [signValue, gridValue, split, mantissaValue]
        dsimp only
        have exponent : ((unpackExponent pattern).toNat : Int) -
            ((format.core.exponentBias : Int) + format.core.mantissaBitsWithoutImplicit) + 1 =
              format.minExponent := by
          rw [exponentValue, zero, bias, minimum]
          unfold fractionBits
          omega
        rw [exponent]
    · rw [ite_eq_right (mt exponentZero.1 zero)]
      rw [ite_eq_right zero] at split
      dsimp only
      have mantissa : (1#1 ++ unpackMantissa pattern).toNat =
          2 ^ format.fractionBits + bits % 2 ^ format.fractionBits := by
        rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (unpackMantissa pattern).isLt,
          mantissaValue, Nat.shiftLeft_eq]
        exact congrArg (· + bits % 2 ^ format.fractionBits) (Nat.one_mul _)
      have exponent : ((unpackExponent pattern).toNat : Int) -
          ((format.core.exponentBias : Int) + format.core.mantissaBitsWithoutImplicit) =
            format.minExponent +
              (bits / 2 ^ format.fractionBits % 2 ^ format.core.exponentBits - 1 : Nat) := by
        rw [exponentValue, bias, minimum]
        unfold fractionBits at zero ⊢
        omega
      rw [signValue, gridValue, split, mantissa, exponent]

theorem magnitudeOf_eq_nanMagnitude_iff (finite : format.hasInfinity = false) :
    format.magnitudeOf bits = format.nanMagnitude ↔
      bits / 2 ^ format.fractionBits % 2 ^ format.core.exponentBits =
          2 ^ format.core.exponentBits - 1 ∧
        bits % 2 ^ format.fractionBits = 2 ^ format.fractionBits - 1 := by
  have nan : format.nanMagnitude =
      2 ^ format.fractionBits * 2 ^ format.core.exponentBits - 1 := by
    rw [nanMagnitude, ite_eq_right (by simp [finite]), width_sub_one, Nat.add_comm, Nat.pow_add]
  have parts := Nat.div_add_mod (format.magnitudeOf bits) (2 ^ format.fractionBits)
  rw [magnitudeOf_div, magnitudeOf_mod] at parts
  have fieldSmall : bits / 2 ^ format.fractionBits % 2 ^ format.core.exponentBits <
      2 ^ format.core.exponentBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have fractionSmall : bits % 2 ^ format.fractionBits < 2 ^ format.fractionBits :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [nan, ← parts]
  generalize bits / 2 ^ format.fractionBits % 2 ^ format.core.exponentBits = field at *
  generalize bits % 2 ^ format.fractionBits = fraction at *
  have positive : 0 < 2 ^ format.core.exponentBits := Nat.two_pow_pos _
  generalize 2 ^ format.core.exponentBits = fields at *
  generalize 2 ^ format.fractionBits = step at *
  have last : step * (fields - 1) + step = step * fields := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  constructor
  · intro equal
    have top : field = fields - 1 := by
      by_contra below
      have bounded : step * (field + 1) ≤ step * (fields - 1) :=
        Nat.mul_le_mul_left step (by omega)
      rw [Nat.mul_succ] at bounded
      omega
    rw [top] at equal
    omega
  · rintro ⟨top, full⟩
    rw [top]
    omega

theorem meaning_of_not_hasInfinity (h : bits < 2 ^ format.width)
    (finite : format.hasInfinity = false) :
    format.meaning bits =
      if bits / 2 ^ format.fractionBits % 2 ^ format.core.exponentBits =
            2 ^ format.core.exponentBits - 1 ∧
          bits % 2 ^ format.fractionBits = 2 ^ format.fractionBits - 1 then .nan
      else .number (decide (2 ^ (format.width - 1) ≤ bits))
        (format.gridValue (format.magnitudeOf bits)) := by
  have sign : ((if format.isNegative bits then Sign.negative else Sign.positive) == .negative) =
      decide (2 ^ (format.width - 1) ≤ bits) := by
    rw [← format.isNegative_eq bits h]
    cases format.isNegative bits <;> rfl
  have nan := format.magnitudeOf_eq_nanMagnitude_iff bits finite
  unfold meaning decode
  rw [ite_eq_right (by simp [finite])]
  dsimp only
  by_cases special : format.magnitudeOf bits = format.nanMagnitude
  · rw [ite_eq_left special, ite_eq_left (nan.1 special)]
  · rw [ite_eq_right special, ite_eq_right (mt nan.2 special), gridValue]
    rcases format.splitMagnitude (format.magnitudeOf bits) with ⟨significand, exponent⟩
    dsimp only
    by_cases positive : 0 < significand
    · rw [dite_eq_left positive]
      dsimp only
      rw [sign]
    · rw [dite_eq_right positive]
      dsimp only
      rw [sign, Nat.eq_zero_of_not_pos positive, Nat.cast_zero, zero_mul]

end ArcModel.FloatFormat
