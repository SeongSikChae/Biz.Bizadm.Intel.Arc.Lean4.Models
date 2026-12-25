module

public import ArcModel.GridValue

public section

/-! `FloatFormat.roundBits` gives the magnitude that `FloatFormat.IsRounded` describes. -/

namespace ArcModel

open Float.Model UnpackedFloat

theorem roundShift_eq (rounding : MagnitudeRounding) (mantissa shift : Nat) :
    roundShift rounding mantissa shift =
      match rounding with
      | .down => mantissa / 2 ^ shift
      | .up => if mantissa % 2 ^ shift = 0 then mantissa / 2 ^ shift
          else mantissa / 2 ^ shift + 1
      | .nearestEven =>
          if 2 * (mantissa % 2 ^ shift) < 2 ^ shift ∨
              (2 * (mantissa % 2 ^ shift) = 2 ^ shift ∧ mantissa / 2 ^ shift % 2 = 0) then
            mantissa / 2 ^ shift
          else mantissa / 2 ^ shift + 1 := by
  have remainder : mantissa - (mantissa >>> shift) <<< shift = mantissa % 2 ^ shift := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_comm]
    have parts := Nat.div_add_mod mantissa (2 ^ shift)
    omega
  unfold roundShift
  dsimp only
  rw [remainder, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft]
  cases rounding <;> simp

theorem roundShift_zero (rounding : MagnitudeRounding) (mantissa : Nat) :
    roundShift rounding mantissa 0 = mantissa := by
  rw [roundShift_eq]
  cases rounding <;> simp [Nat.mod_one]

namespace FloatFormat

variable (format : FloatFormat)

theorem targetExponent_eq (mantissa : Nat) (exponent : Int) :
    format.core.targetExponent (totalExponent mantissa exponent) =
      max (mantissa.log2 + exponent - format.fractionBits) format.minExponent := by
  unfold Format.targetExponent totalExponent Format.mantissaBits fractionBits minExponent
  congr 1
  omega

/-- The significand of the rounded number at the exponent that `targetExponent` gives it is at most
twice the implicit bit, and below the implicit bit only at the smallest exponent. -/
theorem significand_bounds (rounding : MagnitudeRounding) (mantissa : Nat) (exponent target : Int)
    (nonzero : mantissa ≠ 0)
    (targetValue : target =
      max (mantissa.log2 + exponent - format.fractionBits) format.minExponent) :
    let significand :=
      if target ≤ exponent then mantissa <<< (exponent - target).toNat
      else roundShift rounding mantissa (target - exponent).toNat
    significand ≤ 2 ^ (format.fractionBits + 1) ∧
      ((target - format.minExponent).toNat = 0 ∨ 2 ^ format.fractionBits ≤ significand) := by
  intro significand
  have below : mantissa < 2 ^ (mantissa.log2 + 1) := Nat.lt_log2_self
  have above : 2 ^ mantissa.log2 ≤ mantissa := Nat.log2_self_le nonzero
  by_cases exact : target ≤ exponent
  · have value : significand = mantissa * 2 ^ (exponent - target).toNat := by
      simp only [significand, ite_eq_left exact, Nat.shiftLeft_eq]
    constructor
    · rw [value]
      apply Nat.le_of_lt
      calc mantissa * 2 ^ (exponent - target).toNat
          < 2 ^ (mantissa.log2 + 1) * 2 ^ (exponent - target).toNat :=
            Nat.mul_lt_mul_of_pos_right below (Nat.two_pow_pos _)
        _ ≤ 2 ^ (format.fractionBits + 1) := by
            rw [← Nat.pow_add]
            exact Nat.pow_le_pow_right two_pos (by omega)
    · by_cases smallest : (target - format.minExponent).toNat = 0
      · exact Or.inl smallest
      · refine Or.inr ?_
        rw [value]
        calc 2 ^ format.fractionBits ≤ 2 ^ mantissa.log2 * 2 ^ (exponent - target).toNat := by
              rw [← Nat.pow_add]
              exact Nat.pow_le_pow_right two_pos (by omega)
          _ ≤ mantissa * 2 ^ (exponent - target).toNat := Nat.mul_le_mul_right _ above
  · have value : significand = roundShift rounding mantissa (target - exponent).toNat := by
      simp only [significand, ite_eq_right exact]
    have neighbour : significand = mantissa / 2 ^ (target - exponent).toNat ∨
        significand = mantissa / 2 ^ (target - exponent).toNat + 1 := by
      rw [value, roundShift_eq]
      cases rounding
      · dsimp only
        split_ifs <;> simp
      · exact Or.inl rfl
      · dsimp only
        split_ifs <;> simp
    have upper : mantissa / 2 ^ (target - exponent).toNat < 2 ^ (format.fractionBits + 1) := by
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add]
      exact below.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    constructor
    · omega
    · by_cases smallest : (target - format.minExponent).toNat = 0
      · exact Or.inl smallest
      · have lower : 2 ^ format.fractionBits ≤ mantissa / 2 ^ (target - exponent).toNat := by
          rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add]
          exact (Nat.pow_le_pow_right two_pos (by omega)).trans above
        exact Or.inr (by omega)

theorem roundMagnitude_of_ne_zero (rounding : MagnitudeRounding) (mantissa : Nat) (exponent : Int)
    (nonzero : mantissa ≠ 0) (target : Int)
    (targetValue : target =
      max (mantissa.log2 + exponent - format.fractionBits) format.minExponent) :
    format.roundMagnitude rounding mantissa exponent =
      (target - format.minExponent).toNat * 2 ^ format.fractionBits +
        (if target ≤ exponent then mantissa <<< (exponent - target).toNat
          else roundShift rounding mantissa (target - exponent).toNat) := by
  unfold roundMagnitude
  rw [ite_eq_right nonzero, format.targetExponent_eq, ← targetValue]

/-- Nothing is rounded away when the exponent of the last place is not above that of the number. -/
theorem gridValue_roundMagnitude_of_target_le (rounding : MagnitudeRounding) (mantissa : Nat)
    (exponent : Int) (nonzero : mantissa ≠ 0)
    (exact : max (mantissa.log2 + exponent - format.fractionBits) format.minExponent ≤ exponent) :
    format.gridValue (format.roundMagnitude rounding mantissa exponent) =
      mantissa * (2 : ℝ) ^ exponent := by
  set target := max (mantissa.log2 + exponent - format.fractionBits) format.minExponent
    with targetValue
  have bounds := format.significand_bounds rounding mantissa exponent target nonzero targetValue
  simp only [ite_eq_left exact] at bounds
  rw [format.roundMagnitude_of_ne_zero rounding mantissa exponent nonzero target targetValue,
    ite_eq_left exact, format.gridValue_add _ _ bounds.1 bounds.2]
  have steps : format.minExponent + ((target - format.minExponent).toNat : Int) = target := by
    omega
  have scale : (2 : ℝ) ^ exponent = (2 : ℝ) ^ (exponent - target).toNat * (2 : ℝ) ^ target := by
    rw [← zpow_natCast, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
    congr 1
    omega
  rw [steps, scale, Nat.shiftLeft_eq]
  push_cast
  ring

/-- A number whose significand fits and whose exponent is not too small is not changed. -/
theorem gridValue_roundMagnitude_of_exact (rounding : MagnitudeRounding) (mantissa : Nat)
    (exponent : Int) (fits : mantissa = 0 ∨ (mantissa.log2 ≤ format.fractionBits ∧
      format.minExponent ≤ exponent)) :
    format.gridValue (format.roundMagnitude rounding mantissa exponent) =
      mantissa * (2 : ℝ) ^ exponent := by
  by_cases nonzero : mantissa = 0
  · rw [roundMagnitude, ite_eq_left nonzero, format.gridValue_zero, nonzero, Nat.cast_zero,
      zero_mul]
  have small := fits.resolve_left nonzero
  exact format.gridValue_roundMagnitude_of_target_le rounding mantissa exponent nonzero (by omega)

theorem isRounded_roundMagnitude (rounding : MagnitudeRounding) (mantissa : Nat) (exponent : Int) :
    format.IsRounded rounding (mantissa * (2 : ℝ) ^ exponent)
      (format.roundMagnitude rounding mantissa exponent) := by
  by_cases nonzero : mantissa = 0
  · rw [roundMagnitude, ite_eq_left nonzero, nonzero, Nat.cast_zero, zero_mul,
      ← format.gridValue_zero]
    exact format.isRounded_gridValue rounding 0
  set target := max (mantissa.log2 + exponent - format.fractionBits) format.minExponent
    with targetValue
  have bounds := format.significand_bounds rounding mantissa exponent target nonzero targetValue
  have magnitude :=
    format.roundMagnitude_of_ne_zero rounding mantissa exponent nonzero target targetValue
  by_cases exact : target ≤ exponent
  · rw [← format.gridValue_roundMagnitude_of_target_le rounding mantissa exponent nonzero exact]
    exact format.isRounded_gridValue rounding _
  · simp only [ite_eq_right exact] at bounds magnitude
    set shift := (target - exponent).toNat with shiftValue
    set steps := (target - format.minExponent).toNat with stepsValue
    set quotient := mantissa / 2 ^ shift with quotientValue
    set remainder := mantissa % 2 ^ shift with remainderValue
    have downBounds := format.significand_bounds .down mantissa exponent target nonzero targetValue
    simp only [ite_eq_right exact, roundShift_eq, ← shiftValue, ← quotientValue, ← stepsValue]
      at downBounds
    have quotientSmall : quotient < 2 ^ (format.fractionBits + 1) := by
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add]
      exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    set below := steps * 2 ^ format.fractionBits + quotient with belowValue
    have low : format.gridValue below = quotient * (2 : ℝ) ^ target := by
      rw [belowValue, format.gridValue_add _ _ downBounds.1 downBounds.2]
      congr 2
      omega
    have high : format.gridValue (below + 1) = (quotient + 1) * (2 : ℝ) ^ target := by
      rw [belowValue, Nat.add_assoc, format.gridValue_add _ _ quotientSmall
        (downBounds.2.imp_right fun large => Nat.le_succ_of_le large), Nat.cast_succ]
      congr 2
      omega
    have unit : (0 : ℝ) < (2 : ℝ) ^ exponent := zpow_pos two_pos _
    have scale : (2 : ℝ) ^ target = (2 : ℝ) ^ shift * (2 : ℝ) ^ exponent := by
      rw [← zpow_natCast, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
      congr 1
      omega
    have parts : (mantissa : ℝ) = quotient * (2 : ℝ) ^ shift + remainder := by
      have split := Nat.div_add_mod mantissa (2 ^ shift)
      rw [← quotientValue, ← remainderValue, Nat.mul_comm] at split
      exact_mod_cast split.symm
    have remainderSmall : remainder < 2 ^ shift := Nat.mod_lt _ (Nat.two_pow_pos _)
    have lowDistance : (mantissa : ℝ) * 2 ^ exponent - format.gridValue below =
        remainder * (2 : ℝ) ^ exponent := by
      rw [low, scale, parts]
      ring
    have highDistance : format.gridValue (below + 1) - (mantissa : ℝ) * 2 ^ exponent =
        ((2 : ℝ) ^ shift - remainder) * (2 : ℝ) ^ exponent := by
      rw [high, scale, parts]
      ring
    have remainderReal : (remainder : ℝ) < (2 : ℝ) ^ shift := by exact_mod_cast remainderSmall
    have atLeast : format.gridValue below ≤ (mantissa : ℝ) * 2 ^ exponent := by
      rw [← sub_nonneg, lowDistance]
      exact mul_nonneg (Nat.cast_nonneg _) unit.le
    have strictlyBelow : (mantissa : ℝ) * 2 ^ exponent < format.gridValue (below + 1) := by
      rw [← sub_pos, highDistance]
      exact mul_pos (sub_pos.2 remainderReal) unit
    have nextMagnitude : steps * 2 ^ format.fractionBits + (quotient + 1) = below + 1 := by
      rw [belowValue, Nat.add_assoc]
    rw [magnitude, roundShift_eq, ← quotientValue, ← remainderValue]
    cases rounding with
    | down => exact ⟨atLeast, strictlyBelow⟩
    | up =>
      dsimp only
      by_cases whole : remainder = 0
      · rw [ite_eq_left whole, ← belowValue]
        have same : (mantissa : ℝ) * 2 ^ exponent = format.gridValue below := by
          rw [← sub_eq_zero, lowDistance, whole, Nat.cast_zero, zero_mul]
        rw [same]
        exact format.isRounded_gridValue .up below
      · rw [ite_eq_right whole, nextMagnitude]
        refine ⟨strictlyBelow.le, fun less order => ?_⟩
        have positive : (0 : ℝ) < remainder := by
          exact_mod_cast Nat.pos_of_ne_zero whole
        have under : format.gridValue below < (mantissa : ℝ) * 2 ^ exponent := by
          rw [← sub_pos, lowDistance]
          exact mul_pos positive unit
        exact (format.gridValue_strictMono.monotone (Nat.le_of_lt_succ order)).trans_lt under
    | nearestEven =>
      dsimp only
      have parity : Even below ↔ quotient % 2 = 0 := by
        have even : Even (2 ^ format.fractionBits) :=
          (Nat.even_pow.2 ⟨even_two, format.fractionBits_pos.ne'⟩)
        rw [belowValue, Nat.even_add, ← Nat.even_iff]
        simp [even.mul_left steps]
      have lowAbs : |(mantissa : ℝ) * 2 ^ exponent - format.gridValue below| =
          remainder * (2 : ℝ) ^ exponent := by
        rw [abs_of_nonneg (sub_nonneg.2 atLeast), lowDistance]
      have highAbs : |(mantissa : ℝ) * 2 ^ exponent - format.gridValue (below + 1)| =
          ((2 : ℝ) ^ shift - remainder) * (2 : ℝ) ^ exponent := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 strictlyBelow.le), highDistance]
      split_ifs with stays
      · rw [← belowValue]
        have twice : 2 * (remainder : ℝ) ≤ (2 : ℝ) ^ shift := by
          exact_mod_cast (show 2 * remainder ≤ 2 ^ shift by omega)
        refine format.isRounded_nearestEven_of_bracket _ below below atLeast strictlyBelow.le
          (Or.inl rfl) (by rw [lowAbs, lowDistance]) ?_ ?_
        · rw [lowAbs, highDistance]
          exact mul_le_mul_of_nonneg_right (by linarith) unit.le
        · intro tied
          rw [lowDistance, highDistance] at tied
          have equal : (remainder : ℝ) = (2 : ℝ) ^ shift - remainder :=
            mul_right_cancel₀ unit.ne' tied
          have halfway : 2 * remainder = 2 ^ shift := by
            exact_mod_cast (show 2 * (remainder : ℝ) = (2 : ℝ) ^ shift by linarith)
          exact parity.2 (by omega)
      · rw [nextMagnitude]
        have twice : (2 : ℝ) ^ shift ≤ 2 * (remainder : ℝ) := by
          exact_mod_cast (show 2 ^ shift ≤ 2 * remainder by omega)
        refine format.isRounded_nearestEven_of_bracket _ below (below + 1) atLeast
          strictlyBelow.le (Or.inr rfl) ?_ (by rw [highAbs, highDistance]) ?_
        · rw [highAbs, lowDistance]
          exact mul_le_mul_of_nonneg_right (by linarith) unit.le
        · intro tied
          rw [lowDistance, highDistance] at tied
          have equal : (remainder : ℝ) = (2 : ℝ) ^ shift - remainder :=
            mul_right_cancel₀ unit.ne' tied
          have halfway : 2 * remainder = 2 ^ shift := by
            exact_mod_cast (show 2 * (remainder : ℝ) = (2 : ℝ) ^ shift by linarith)
          have odd : ¬ Even below := by
            rw [parity]
            omega
          exact Nat.even_add_one.2 odd

/-! The core model rounds to nearest even as `roundShift` does. -/

private theorem repeat_shiftRightOne (mantissa shift : Nat) :
    Nat.repeat ExtendedMantissa.shiftRightOne shift
        (ExtendedMantissa.ofMantissaAndAccuracy mantissa .exact) =
      ⟨mantissa / 2 ^ shift, decide (2 ^ shift ≤ 2 * (mantissa % 2 ^ shift)),
        decide (2 * (mantissa % 2 ^ shift) % 2 ^ shift ≠ 0)⟩ := by
  induction shift with
  | zero => simp [Nat.repeat, ExtendedMantissa.ofMantissaAndAccuracy, Nat.mod_one]
  | succ shift ih =>
    have positive : 0 < 2 ^ shift := Nat.two_pow_pos _
    have quotient : mantissa / 2 ^ shift / 2 = mantissa / 2 ^ (shift + 1) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have remainder : mantissa % 2 ^ (shift + 1) =
        mantissa % 2 ^ shift + 2 ^ shift * (mantissa / 2 ^ shift % 2) := by
      rw [Nat.pow_succ, Nat.mod_mul]
    have small : mantissa % 2 ^ shift < 2 ^ shift := Nat.mod_lt _ positive
    have round : (mantissa / 2 ^ shift % 2 != 0) =
        decide (2 ^ (shift + 1) ≤ 2 * (mantissa % 2 ^ (shift + 1))) := by
      rw [remainder, Nat.pow_succ, Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
      rcases Nat.mod_two_eq_zero_or_one (mantissa / 2 ^ shift) with bit | bit
      · rw [bit]
        omega
      · rw [bit]
        omega
    have sticky : (decide (2 ^ shift ≤ 2 * (mantissa % 2 ^ shift)) ||
          decide (2 * (mantissa % 2 ^ shift) % 2 ^ shift ≠ 0)) =
        decide (2 * (mantissa % 2 ^ (shift + 1)) % 2 ^ (shift + 1) ≠ 0) := by
      have reduced : 2 * (mantissa % 2 ^ (shift + 1)) % 2 ^ (shift + 1) =
          2 * (mantissa % 2 ^ shift) := by
        have double : 2 * (mantissa % 2 ^ (shift + 1)) =
            2 * (mantissa % 2 ^ shift) + 2 ^ (shift + 1) * (mantissa / 2 ^ shift % 2) := by
          rw [remainder, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ']
        rw [double, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)]
      rw [reduced, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        decide_eq_true_eq]
      constructor
      · rintro (large | rest)
        · omega
        · intro zero
          apply rest
          have none : mantissa % 2 ^ shift = 0 := by omega
          rw [none, Nat.mul_zero, Nat.zero_mod]
      · intro nonzero
        by_cases large : 2 ^ shift ≤ 2 * (mantissa % 2 ^ shift)
        · exact Or.inl large
        · refine Or.inr ?_
          rw [Nat.mod_eq_of_lt (by omega)]
          exact nonzero
    rw [Nat.repeat, ih]
    unfold ExtendedMantissa.shiftRightOne
    dsimp only
    rw [quotient, round, sticky]

private theorem roundedMantissa_shiftRight (mantissa shift : Nat) :
    (ExtendedMantissa.ofMantissaAndAccuracy mantissa .exact >>> shift).roundedMantissa =
      roundShift .nearestEven mantissa shift := by
  change (Nat.repeat ExtendedMantissa.shiftRightOne shift _).roundedMantissa = _
  rw [repeat_shiftRightOne, roundShift_eq]
  dsimp only
  have positive : 0 < 2 ^ shift := Nat.two_pow_pos _
  have small : mantissa % 2 ^ shift < 2 ^ shift := Nat.mod_lt _ positive
  generalize mantissa / 2 ^ shift = quotient
  generalize mantissa % 2 ^ shift = remainder at *
  generalize 2 ^ shift = scale at *
  unfold ExtendedMantissa.roundedMantissa
  by_cases less : 2 * remainder < scale
  · rw [ite_eq_left (Or.inl less), decide_eq_false (show ¬scale ≤ 2 * remainder by omega)]
    cases decide (2 * remainder % scale ≠ 0) <;> rfl
  rw [decide_eq_true (show scale ≤ 2 * remainder by omega)]
  by_cases halfway : 2 * remainder = scale
  · rw [halfway, Nat.mod_self]
    change quotient + quotient % 2 = _
    rcases Nat.mod_two_eq_zero_or_one quotient with even | odd
    · rw [ite_eq_left (Or.inr ⟨rfl, even⟩), even, Nat.add_zero]
    · rw [ite_eq_right (by omega), odd]
  · have excess : 2 * remainder % scale = 2 * remainder - scale := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_right (by omega),
      decide_eq_true (show 2 * remainder % scale ≠ 0 by omega)]
    rfl

private theorem mantissa_shiftRight (mantissa shift : Nat) :
    (ExtendedMantissa.ofMantissaAndAccuracy mantissa .exact >>> shift).mantissa =
      mantissa / 2 ^ shift := by
  change (Nat.repeat ExtendedMantissa.shiftRightOne shift _).mantissa = _
  rw [repeat_shiftRightOne]

private theorem log2_shiftLeft (mantissa shift : Nat) (nonzero : mantissa ≠ 0) :
    (mantissa <<< shift).log2 = mantissa.log2 + shift := by
  have positive : 0 < 2 ^ shift := Nat.two_pow_pos _
  rw [Nat.shiftLeft_eq, Nat.log2_eq_iff (Nat.mul_ne_zero nonzero positive.ne'), Nat.pow_add,
    Nat.add_right_comm, Nat.pow_add _ _ shift]
  exact ⟨Nat.mul_le_mul_right _ (Nat.log2_self_le nonzero),
    Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self positive⟩

/-- What the core model makes of a nonzero number when the exponent has no limit. -/
private theorem core_round (sign : Sign) (mantissa : Nat) (exponent : Int) (nonzero : mantissa ≠ 0)
    (target : Int)
    (targetValue : target =
      max (mantissa.log2 + exponent - format.fractionBits) format.minExponent)
    (significand : Nat)
    (significandValue : significand =
      if target ≤ exponent then mantissa <<< (exponent - target).toNat
      else roundShift .nearestEven mantissa (target - exponent).toNat)
    (upper : significand ≤ 2 ^ (format.fractionBits + 1)) :
    UnpackedFloat.round format.core sign mantissa exponent =
      if zero : significand = 0 then .zero sign
      else if significand < 2 ^ (format.fractionBits + 1) then
        .finite sign significand target (Nat.pos_of_ne_zero zero)
      else .finite sign (2 ^ format.fractionBits) (target + 1) (Nat.two_pow_pos _) := by
  set drop := (exponent - target).toNat with dropValue
  set moved := mantissa <<< drop with movedValue
  set kept := exponent - (drop : Int) with keptValue
  have sameTotal : totalExponent moved kept = totalExponent mantissa exponent := by
    unfold totalExponent
    rw [movedValue, log2_shiftLeft mantissa drop nonzero]
    omega
  have first : format.core.targetExponent (totalExponent mantissa exponent) = target := by
    rw [format.targetExponent_eq, targetValue]
  have keptLe : kept ≤ target := by omega
  have reached : kept + ((target - kept).toNat : Int) = target := by omega
  have rounded : roundShift .nearestEven moved (target - kept).toNat = significand := by
    rw [significandValue]
    split_ifs with exact
    · have none : (target - kept).toNat = 0 := by omega
      rw [none, roundShift_zero]
    · have noDrop : drop = 0 := by omega
      have unmoved : moved = mantissa := by rw [movedValue, noDrop, Nat.shiftLeft_zero]
      have same : kept = exponent := by omega
      rw [unmoved, same]
  have final : ∀ (amount : Nat) (result : Int),
      format.core.targetExponent (totalExponent significand target) = result →
      (result - target).toNat = amount →
      (shiftToTargetExponent format.core significand target .exact) =
        (ExtendedMantissa.ofMantissaAndAccuracy significand .exact >>> amount,
          target + amount) := by
    intro amount result targetOf amountOf
    unfold shiftToTargetExponent shiftToExponent
    dsimp only
    rw [targetOf, amountOf]
  unfold UnpackedFloat.round
  rw [first]
  unfold decreaseExponent roundWithAccuracy shiftToTargetExponent shiftToExponent
  dsimp only
  rw [← dropValue, ← movedValue, ← keptValue, sameTotal, first, reached,
    roundedMantissa_shiftRight, rounded]
  have smallest : format.minExponent ≤ target := by omega
  by_cases carried : significand < 2 ^ (format.fractionBits + 1)
  · have small : format.core.targetExponent (totalExponent significand target) ≤ target := by
      rw [format.targetExponent_eq]
      have bounded : significand.log2 ≤ format.fractionBits := by
        by_cases zero : significand = 0
        · rw [zero, Nat.log2_zero]
          exact Nat.zero_le _
        · exact Nat.le_of_lt_succ ((Nat.log2_lt zero).2 carried)
      omega
    have none : (format.core.targetExponent (totalExponent significand target) - target).toNat =
        0 := by omega
    simp only [none, mantissa_shiftRight, Nat.pow_zero, Nat.div_one, Int.ofNat_zero,
      Int.add_zero, ite_eq_left carried]
  · have top : significand = 2 ^ (format.fractionBits + 1) := by omega
    have one : (format.core.targetExponent (totalExponent significand target) - target).toNat =
        1 := by
      rw [format.targetExponent_eq, top, Nat.log2_two_pow]
      omega
    have halved : significand / 2 ^ 1 = 2 ^ format.fractionBits := by
      rw [top, Nat.pow_succ, Nat.pow_one, Nat.mul_div_cancel _ two_pos]
    have nonzeroTop : significand ≠ 0 := top ▸ (Nat.two_pow_pos _).ne'
    simp only [one, mantissa_shiftRight, halved, dite_eq_right (Nat.two_pow_pos _).ne',
      dite_eq_right nonzeroTop, ite_eq_right carried, Nat.cast_one]

private theorem toNat_packComponents (sign : Sign) (exponent : BitVec format.core.exponentBits)
    (fraction : BitVec format.core.mantissaBitsWithoutImplicit) :
    (packComponents format.core sign exponent fraction).toNat =
      format.withSign (sign == .negative)
        (exponent.toNat * 2 ^ format.fractionBits + fraction.toNat) := by
  have signValue : sign.toBitVec.toNat = if sign == .negative then 1 else 0 := by
    cases sign <;> rfl
  have top : format.width - 1 = format.core.exponentBits + format.fractionBits := by
    unfold width fractionBits Format.numBits
    omega
  unfold packComponents withSign
  rw [BitVec.toNat_append, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt exponent.isLt, ← Nat.shiftLeft_add_eq_or_of_lt fraction.isLt,
    signValue, top]
  unfold fractionBits
  cases sign == .negative
  · simp [Nat.shiftLeft_eq]
  · simp [Nat.shiftLeft_eq, Nat.add_mul, Nat.pow_add, Nat.add_assoc]

/-- Packing a rounded number gives its magnitude, or infinity when it is beyond the largest finite
number. -/
private theorem toNat_pack_finite (sign : Sign) (steps significand : Nat) (exponent : Int)
    (positive : 0 < significand) (exponentValue : exponent = format.minExponent + steps)
    (upper : significand < 2 ^ (format.fractionBits + 1))
    (normal : steps = 0 ∨ 2 ^ format.fractionBits ≤ significand) :
    (UnpackedFloat.pack format.core (.finite sign significand exponent positive)).toNat =
      format.withSign (sign == .negative)
        (if steps * 2 ^ format.fractionBits + significand < format.infinityMagnitude then
          steps * 2 ^ format.fractionBits + significand
        else format.infinityMagnitude) := by
  have step : 0 < 2 ^ format.fractionBits := Nat.two_pow_pos _
  have twice := Nat.two_pow_succ format.fractionBits
  have fields : 4 ≤ 2 ^ format.core.exponentBits :=
    Nat.pow_le_pow_right two_pos format.core.he
  have biased : (exponent + format.core.exponentBias +
      format.core.mantissaBitsWithoutImplicit).toNat = steps + 1 := by
    have half : 1 ≤ 2 ^ (format.core.exponentBits - 1) := Nat.one_le_two_pow
    have minimum : format.minExponent =
        1 - (format.core.exponentBias : Int) - format.core.mantissaBitsWithoutImplicit := by
      unfold minExponent Format.minExponent Format.mantissaBits Format.exponentBias
      push_cast [half]
      omega
    rw [exponentValue, minimum]
    omega
  have packedInfinityValue : (packedInfinity format.core sign).toNat =
      format.withSign (sign == .negative) format.infinityMagnitude := by
    rw [packedInfinity, format.toNat_packComponents, BitVec.neg_one_eq_allOnes,
      BitVec.toNat_allOnes, show ∀ size, (0 : BitVec size).toNat = 0 from fun _ => rfl,
      Nat.add_zero]
    rfl
  have infinity : format.infinityMagnitude =
      (2 ^ format.core.exponentBits - 1) * 2 ^ format.fractionBits := rfl
  have implicit : significand.log2 + 1 = format.core.mantissaBits ↔
      2 ^ format.fractionBits ≤ significand := by
    have bits : format.core.mantissaBits = format.fractionBits + 1 := by
      unfold Format.mantissaBits fractionBits
      omega
    have nonzero : significand ≠ 0 := positive.ne'
    rw [bits, Nat.add_right_cancel_iff, Nat.log2_eq_iff nonzero]
    exact ⟨fun both => both.1, fun large => ⟨large, upper⟩⟩
  unfold UnpackedFloat.pack
  dsimp only
  rw [biased]
  by_cases beyond : 2 ^ format.core.exponentBits ≤ steps + 1 + 1
  · rw [ite_eq_left beyond, packedInfinityValue]
    have large : format.infinityMagnitude ≤
        steps * 2 ^ format.fractionBits + significand := by
      have normalSignificand : 2 ^ format.fractionBits ≤ significand :=
        normal.resolve_left (by omega)
      have enough : (2 ^ format.core.exponentBits - 1) * 2 ^ format.fractionBits ≤
          (steps + 1) * 2 ^ format.fractionBits := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at enough
      omega
    rw [ite_eq_right (Nat.not_lt.2 large)]
  rw [ite_eq_right beyond]
  by_cases leading : 2 ^ format.fractionBits ≤ significand
  · rw [ite_eq_left (implicit.2 leading), format.toNat_packComponents, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show steps + 1 < 2 ^ format.core.exponentBits by omega)]
    have fraction : significand % 2 ^ format.core.mantissaBitsWithoutImplicit =
        significand - 2 ^ format.fractionBits := by
      change significand % 2 ^ format.fractionBits = _
      rw [Nat.mod_eq_sub_mod leading, Nat.mod_eq_of_lt (by omega)]
    have magnitude : (steps + 1) * 2 ^ format.fractionBits +
        (significand - 2 ^ format.fractionBits) =
          steps * 2 ^ format.fractionBits + significand := by
      rw [Nat.succ_mul]
      omega
    have small : steps * 2 ^ format.fractionBits + significand < format.infinityMagnitude := by
      have enough : (steps + 2) * 2 ^ format.fractionBits ≤
          (2 ^ format.core.exponentBits - 1) * 2 ^ format.fractionBits :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at enough
      omega
    rw [fraction, magnitude, ite_eq_left small]
  · have zero : steps = 0 := normal.resolve_right leading
    rw [ite_eq_right (mt implicit.1 leading), format.toNat_packComponents, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add]
    have fraction : significand % 2 ^ format.core.mantissaBitsWithoutImplicit = significand :=
      Nat.mod_eq_of_lt (show significand < 2 ^ format.fractionBits by omega)
    have small : significand < format.infinityMagnitude := by
      have enough : 1 * 2 ^ format.fractionBits ≤
          (2 ^ format.core.exponentBits - 1) * 2 ^ format.fractionBits :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    rw [fraction, zero, Nat.zero_mul, Nat.zero_add, ite_eq_left small]

theorem roundBits_eq (mode : RoundingMode) (overflow : OverflowRule) (negative : Bool)
    (mantissa : Nat) (exponent : Int) :
    format.roundBits mode overflow negative mantissa exponent =
      format.withSign negative (format.limitMagnitude (mode.onMagnitude negative) overflow
        (format.roundMagnitude (mode.onMagnitude negative) mantissa exponent)) := by
  by_cases nonzero : mantissa = 0
  · rw [roundBits, ite_eq_left nonzero, roundMagnitude, ite_eq_left nonzero, limitMagnitude,
      ite_eq_left (Nat.zero_le _)]
  unfold roundBits
  rw [ite_eq_right nonzero]
  by_cases core : mode = .nearestEven ∧ overflow = .special ∧ format.hasInfinity
  swap
  · rw [ite_eq_right core]
  obtain ⟨nearest, special, infinite⟩ := core
  rw [ite_eq_left ⟨nearest, special, infinite⟩]
  dsimp only
  have rounding : mode.onMagnitude negative = .nearestEven := by rw [nearest]; rfl
  set sign : Sign := if negative then .negative else .positive with signValue
  have signBit : (sign == .negative) = negative := by
    rw [signValue]
    cases negative <;> rfl
  set target := max (mantissa.log2 + exponent - format.fractionBits) format.minExponent
    with targetValue
  set significand :=
    if target ≤ exponent then mantissa <<< (exponent - target).toNat
    else roundShift .nearestEven mantissa (target - exponent).toNat with significandValue
  have bounds := format.significand_bounds .nearestEven mantissa exponent target nonzero targetValue
  rw [← significandValue] at bounds
  set steps := (target - format.minExponent).toNat with stepsValue
  have exponentOf : target = format.minExponent + steps := by omega
  have limit : ∀ magnitude, format.limitMagnitude .nearestEven .special magnitude =
      if magnitude < format.infinityMagnitude then magnitude else format.infinityMagnitude := by
    intro magnitude
    have maximum : format.maxFiniteMagnitude = format.infinityMagnitude - 1 := by
      rw [maxFiniteMagnitude, ite_eq_left infinite]
    have specialValue : format.specialMagnitude = format.infinityMagnitude := by
      rw [specialMagnitude, ite_eq_left infinite]
    have positive : 0 < format.infinityMagnitude :=
      Nat.mul_pos (by
        have := Nat.pow_le_pow_right two_pos format.core.he
        omega) (Nat.two_pow_pos _)
    rw [limitMagnitude, maximum, specialValue]
    by_cases small : magnitude < format.infinityMagnitude
    · rw [ite_eq_left small, ite_eq_left (by omega)]
    · rw [ite_eq_right small, ite_eq_right (by omega), ite_eq_right (by decide)]
  have magnitude : format.roundMagnitude .nearestEven mantissa exponent =
      steps * 2 ^ format.fractionBits + significand :=
    format.roundMagnitude_of_ne_zero .nearestEven mantissa exponent nonzero target targetValue
  rw [rounding, special, limit, magnitude,
    format.core_round sign mantissa exponent nonzero target targetValue significand
      significandValue bounds.1]
  by_cases zero : significand = 0
  · have noSteps : steps = 0 := by
      have positive : 0 < 2 ^ format.fractionBits := Nat.two_pow_pos _
      exact bounds.2.resolve_right (by omega)
    have positive : 0 < format.infinityMagnitude :=
      Nat.mul_pos (by
        have := Nat.pow_le_pow_right two_pos format.core.he
        omega) (Nat.two_pow_pos _)
    rw [dite_eq_left zero, noSteps, zero, Nat.zero_mul, Nat.add_zero, ite_eq_left positive]
    unfold UnpackedFloat.pack packedZero
    rw [format.toNat_packComponents, signBit,
      show ∀ size, (0 : BitVec size).toNat = 0 from fun _ => rfl,
      show ∀ size, (0 : BitVec size).toNat = 0 from fun _ => rfl, Nat.zero_mul]
  rw [dite_eq_right zero]
  by_cases carried : significand < 2 ^ (format.fractionBits + 1)
  · rw [ite_eq_left carried, format.toNat_pack_finite sign steps significand target
      (Nat.pos_of_ne_zero zero) exponentOf carried bounds.2, signBit]
  · have top : significand = 2 ^ (format.fractionBits + 1) := by omega
    have implicit : 2 ^ format.fractionBits < 2 ^ (format.fractionBits + 1) :=
      Nat.pow_lt_pow_succ one_lt_two
    have next : target + 1 = format.minExponent + (steps + 1 : Nat) := by omega
    have same : (steps + 1) * 2 ^ format.fractionBits + 2 ^ format.fractionBits =
        steps * 2 ^ format.fractionBits + significand := by
      rw [top, Nat.pow_succ, Nat.succ_mul]
      omega
    rw [ite_eq_right carried, format.toNat_pack_finite sign (steps + 1)
      (2 ^ format.fractionBits) (target + 1) (Nat.two_pow_pos _) next implicit
      (Or.inr le_rfl), signBit, same]

end FloatFormat

end ArcModel
