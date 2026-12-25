module

public import ArcModel.Rounding

public section

/-! The sequence `FloatFormat.gridValue` and what `FloatFormat.IsRounded` says about it. -/

namespace ArcModel.FloatFormat

open Float.Model

variable (format : FloatFormat)

theorem fractionBits_pos : 0 < format.fractionBits := format.core.hm

theorem splitMagnitude_parts (field fraction : Nat) (small : fraction < 2 ^ format.fractionBits) :
    format.splitMagnitude (field * 2 ^ format.fractionBits + fraction) =
      if field = 0 then (fraction, format.minExponent)
      else (2 ^ format.fractionBits + fraction, format.minExponent + (field - 1 : Nat)) := by
  have quotient : (field * 2 ^ format.fractionBits + fraction) / 2 ^ format.fractionBits =
      field := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt small, Nat.add_zero]
  have remainder : (field * 2 ^ format.fractionBits + fraction) % 2 ^ format.fractionBits =
      fraction := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt small]
  unfold splitMagnitude
  dsimp only
  rw [quotient, remainder]

theorem splitMagnitude_exponent (magnitude : Nat) :
    (format.splitMagnitude magnitude).2 =
      format.minExponent + (magnitude / 2 ^ format.fractionBits - 1 : Nat) := by
  unfold splitMagnitude
  dsimp only
  split_ifs with zero
  · rw [zero]
    exact (Int.add_zero _).symm
  · rfl

/-- The significand `significand` at `steps` binades above the smallest exponent. The significand
may be twice the implicit bit, which is the first number of the next binade. -/
theorem gridValue_add (steps significand : Nat)
    (upper : significand ≤ 2 ^ (format.fractionBits + 1))
    (normal : steps = 0 ∨ 2 ^ format.fractionBits ≤ significand) :
    format.gridValue (steps * 2 ^ format.fractionBits + significand) =
      significand * (2 : ℝ) ^ (format.minExponent + steps) := by
  have positive : 0 < 2 ^ format.fractionBits := Nat.two_pow_pos _
  have twice := Nat.two_pow_succ format.fractionBits
  unfold gridValue
  by_cases low : significand < 2 ^ format.fractionBits
  · have zero : steps = 0 := by omega
    have split := format.splitMagnitude_parts 0 significand low
    rw [ite_eq_left rfl] at split
    rw [zero, split]
    dsimp only
    rw [Nat.cast_zero, Int.add_zero]
  by_cases high : significand < 2 ^ (format.fractionBits + 1)
  · have magnitude : steps * 2 ^ format.fractionBits + significand =
        (steps + 1) * 2 ^ format.fractionBits + (significand - 2 ^ format.fractionBits) := by
      rw [Nat.succ_mul]
      omega
    have split := format.splitMagnitude_parts (steps + 1) (significand - 2 ^ format.fractionBits)
      (by omega)
    rw [ite_eq_right (by omega)] at split
    have significandValue :
        2 ^ format.fractionBits + (significand - 2 ^ format.fractionBits) = significand := by
      omega
    rw [magnitude, split, significandValue, Nat.add_sub_cancel]
  · have top : significand = 2 ^ (format.fractionBits + 1) := by omega
    have magnitude : steps * 2 ^ format.fractionBits + significand =
        (steps + 2) * 2 ^ format.fractionBits + 0 := by
      rw [Nat.add_mul]
      omega
    have split := format.splitMagnitude_parts (steps + 2) 0 positive
    rw [ite_eq_right (by omega)] at split
    have exponent : format.minExponent + ((steps + 2 - 1 : Nat) : Int) =
        format.minExponent + steps + 1 := by
      omega
    rw [magnitude, split, top]
    dsimp only
    rw [exponent, Nat.add_zero, zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0), Nat.pow_succ,
      Nat.cast_mul, Nat.cast_ofNat]
    ring

theorem magnitude_decomposition (magnitude : Nat) :
    ∃ steps significand, magnitude = steps * 2 ^ format.fractionBits + significand ∧
      significand < 2 ^ (format.fractionBits + 1) ∧
      (steps = 0 ∨ 2 ^ format.fractionBits ≤ significand) ∧
      format.splitMagnitude magnitude = (significand, format.minExponent + steps) := by
  have positive : 0 < 2 ^ format.fractionBits := Nat.two_pow_pos _
  have twice := Nat.two_pow_succ format.fractionBits
  have small : magnitude % 2 ^ format.fractionBits < 2 ^ format.fractionBits :=
    Nat.mod_lt _ positive
  have parts : magnitude / 2 ^ format.fractionBits * 2 ^ format.fractionBits +
      magnitude % 2 ^ format.fractionBits = magnitude := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have split := format.splitMagnitude_parts (magnitude / 2 ^ format.fractionBits) _ small
  rw [parts] at split
  by_cases zero : magnitude / 2 ^ format.fractionBits = 0
  · refine ⟨0, magnitude % 2 ^ format.fractionBits, ?_, by omega, Or.inl rfl, ?_⟩
    · rw [zero] at parts
      exact parts.symm
    · rw [split, ite_eq_left zero, Nat.cast_zero, Int.add_zero]
  · obtain ⟨steps, field⟩ := Nat.exists_eq_succ_of_ne_zero zero
    refine ⟨steps, 2 ^ format.fractionBits + magnitude % 2 ^ format.fractionBits, ?_,
      by omega, Or.inr (by omega), ?_⟩
    · rw [field, Nat.succ_mul] at parts
      omega
    · rw [split, ite_eq_right zero, field, Nat.succ_eq_add_one, Nat.add_sub_cancel]

theorem gridValue_succ (magnitude : Nat) :
    format.gridValue (magnitude + 1) =
      format.gridValue magnitude + (2 : ℝ) ^ (format.splitMagnitude magnitude).2 := by
  obtain ⟨steps, significand, equal, upper, normal, split⟩ :=
    format.magnitude_decomposition magnitude
  have here := format.gridValue_add steps significand (Nat.le_of_lt upper) normal
  have next := format.gridValue_add steps (significand + 1) upper
    (normal.imp_right fun above => Nat.le_succ_of_le above)
  rw [← equal] at here
  rw [← Nat.add_assoc, ← equal] at next
  rw [here, next, split]
  push_cast
  ring

theorem gridValue_strictMono : StrictMono format.gridValue :=
  strictMono_nat_of_lt_succ fun magnitude => by
    rw [format.gridValue_succ]
    exact lt_add_of_pos_right _ (zpow_pos two_pos _)

@[simp]
theorem gridValue_zero : format.gridValue 0 = 0 := by
  have split := format.splitMagnitude_parts 0 0 (Nat.two_pow_pos _)
  rw [ite_eq_left rfl, Nat.zero_mul, Nat.zero_add] at split
  rw [gridValue, split, Nat.cast_zero, zero_mul]

theorem exists_lt_gridValue (x : ℝ) : ∃ magnitude, x < format.gridValue magnitude := by
  have step : (0 : ℝ) < (2 : ℝ) ^ format.minExponent := zpow_pos two_pos _
  have linear : ∀ magnitude : Nat,
      (magnitude : ℝ) * (2 : ℝ) ^ format.minExponent ≤ format.gridValue magnitude := by
    intro magnitude
    induction magnitude with
    | zero => simp
    | succ magnitude ih =>
      have larger : (2 : ℝ) ^ format.minExponent ≤
          (2 : ℝ) ^ (format.splitMagnitude magnitude).2 := by
        rw [format.splitMagnitude_exponent]
        exact zpow_le_zpow_right₀ one_le_two (by omega)
      rw [format.gridValue_succ, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih larger
  obtain ⟨magnitude, above⟩ := exists_nat_gt (x / (2 : ℝ) ^ format.minExponent)
  exact ⟨magnitude, lt_of_lt_of_le ((div_lt_iff₀ step).1 above) (linear magnitude)⟩

theorem isRounded_gridValue (rounding : MagnitudeRounding) (magnitude : Nat) :
    format.IsRounded rounding (format.gridValue magnitude) magnitude := by
  have mono := format.gridValue_strictMono
  cases rounding with
  | nearestEven =>
    intro other
    rw [sub_self, abs_zero]
    refine ⟨abs_nonneg _, fun equal => Or.inl (mono.injective ?_)⟩
    exact (sub_eq_zero.1 (abs_eq_zero.1 equal.symm)).symm
  | down => exact ⟨le_rfl, mono (Nat.lt_succ_self _)⟩
  | up => exact ⟨le_rfl, fun less below => mono below⟩

/-- The nearest of the two magnitudes around `x` is the nearest of all. -/
theorem isRounded_nearestEven_of_bracket (x : ℝ) (below chosen : Nat)
    (low : format.gridValue below ≤ x) (high : x ≤ format.gridValue (below + 1))
    (either : chosen = below ∨ chosen = below + 1)
    (nearBelow : |x - format.gridValue chosen| ≤ x - format.gridValue below)
    (nearAbove : |x - format.gridValue chosen| ≤ format.gridValue (below + 1) - x)
    (tie : x - format.gridValue below = format.gridValue (below + 1) - x → Even chosen) :
    format.IsRounded .nearestEven x chosen := by
  have mono := format.gridValue_strictMono
  intro other
  rcases Nat.lt_or_ge below other with above | atMost
  · have far : format.gridValue (below + 1) ≤ format.gridValue other :=
      mono.monotone above
    have distance : |x - format.gridValue other| = format.gridValue other - x := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (by linarith)
    rw [distance]
    refine ⟨by linarith, fun equal => ?_⟩
    have same : other = below + 1 := mono.injective (by linarith)
    rcases either with lower | upper
    · rw [lower] at equal nearAbove ⊢
      rw [abs_of_nonneg (sub_nonneg.2 low)] at equal nearAbove
      exact Or.inr (lower ▸ tie (by linarith))
    · exact Or.inl (same.trans upper.symm)
  · have far : format.gridValue other ≤ format.gridValue below := mono.monotone atMost
    have distance : |x - format.gridValue other| = x - format.gridValue other :=
      abs_of_nonneg (by linarith)
    rw [distance]
    refine ⟨by linarith, fun equal => ?_⟩
    have same : other = below := mono.injective (by linarith)
    rcases either with lower | upper
    · exact Or.inl (same.trans lower.symm)
    · rw [upper] at equal nearBelow ⊢
      have flipped : |x - format.gridValue (below + 1)| = format.gridValue (below + 1) - x := by
        rw [abs_sub_comm]
        exact abs_of_nonneg (sub_nonneg.2 high)
      rw [flipped] at equal nearBelow
      exact Or.inr (upper ▸ tie (by linarith))

theorem exists_isRounded_down (x : ℝ) (nonneg : 0 ≤ x) :
    ∃ magnitude, format.IsRounded .down x magnitude := by
  classical
  have above : ∃ magnitude, x < format.gridValue (magnitude + 1) := by
    obtain ⟨magnitude, larger⟩ := format.exists_lt_gridValue x
    exact ⟨magnitude, larger.trans (format.gridValue_strictMono (Nat.lt_succ_self _))⟩
  refine ⟨Nat.find above, ?_, Nat.find_spec above⟩
  rcases Nat.eq_zero_or_pos (Nat.find above) with zero | positive
  · rw [zero, format.gridValue_zero]
    exact nonneg
  · have least := Nat.find_min above (Nat.sub_lt positive Nat.one_pos)
    rw [Nat.sub_add_cancel positive] at least
    exact le_of_not_gt least

theorem exists_isRounded_up (x : ℝ) : ∃ magnitude, format.IsRounded .up x magnitude := by
  classical
  have above : ∃ magnitude, x ≤ format.gridValue magnitude := by
    obtain ⟨magnitude, larger⟩ := format.exists_lt_gridValue x
    exact ⟨magnitude, larger.le⟩
  exact ⟨Nat.find above, Nat.find_spec above,
    fun less below => lt_of_not_ge (Nat.find_min above below)⟩

theorem exists_isRounded_nearestEven (x : ℝ) (nonneg : 0 ≤ x) :
    ∃ magnitude, format.IsRounded .nearestEven x magnitude := by
  obtain ⟨below, low, high⟩ := format.exists_isRounded_down x nonneg
  have lowDistance : |x - format.gridValue below| = x - format.gridValue below :=
    abs_of_nonneg (sub_nonneg.2 low)
  have highDistance :
      |x - format.gridValue (below + 1)| = format.gridValue (below + 1) - x := by
    rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.2 high.le)
  rcases lt_trichotomy (x - format.gridValue below) (format.gridValue (below + 1) - x) with
    closer | equal | farther
  · exact ⟨below, format.isRounded_nearestEven_of_bracket x below below low high.le
      (Or.inl rfl) (by rw [lowDistance]) (by rw [lowDistance]; exact closer.le)
      (fun tied => absurd tied closer.ne)⟩
  · rcases Nat.even_or_odd below with even | odd
    · exact ⟨below, format.isRounded_nearestEven_of_bracket x below below low high.le
        (Or.inl rfl) (by rw [lowDistance]) (by rw [lowDistance]; exact equal.le) fun _ => even⟩
    · exact ⟨below + 1, format.isRounded_nearestEven_of_bracket x below (below + 1) low high.le
        (Or.inr rfl) (by rw [highDistance]; exact equal.ge) (by rw [highDistance])
        fun _ => odd.add_one⟩
  · exact ⟨below + 1, format.isRounded_nearestEven_of_bracket x below (below + 1) low high.le
      (Or.inr rfl) (by rw [highDistance]; exact farther.le) (by rw [highDistance])
      (fun tied => absurd tied farther.ne')⟩

theorem isRounded_nearestEven_unique (x : ℝ) (first second : Nat)
    (firstRounded : format.IsRounded .nearestEven x first)
    (secondRounded : format.IsRounded .nearestEven x second) : first = second := by
  have mono := format.gridValue_strictMono
  have equal : |x - format.gridValue first| = |x - format.gridValue second| :=
    le_antisymm (firstRounded second).1 (secondRounded first).1
  by_contra different
  have firstEven : Even first :=
    ((firstRounded second).2 equal).resolve_left (Ne.symm different)
  have secondEven : Even second := ((secondRounded first).2 equal.symm).resolve_left different
  have apart : ∀ lower upper : Nat, lower < upper → Even lower → Even upper →
      |x - format.gridValue lower| = |x - format.gridValue upper| →
      |x - format.gridValue lower| ≤ |x - format.gridValue (lower + 1)| → False := by
    intro lower upper order lowerEven upperEven same nearest
    have gap : lower + 1 < upper := by
      rcases lowerEven with ⟨half, lowerValue⟩
      rcases upperEven with ⟨other, upperValue⟩
      omega
    have first := mono (Nat.lt_succ_self lower)
    have second := mono gap
    rw [Nat.succ_eq_add_one] at first
    rcases abs_cases (x - format.gridValue lower) with ⟨lowerDistance, _⟩ | ⟨lowerDistance, _⟩ <;>
      rcases abs_cases (x - format.gridValue upper) with ⟨upperDistance, _⟩ | ⟨upperDistance, _⟩ <;>
      rcases abs_cases (x - format.gridValue (lower + 1)) with ⟨middle, _⟩ | ⟨middle, _⟩ <;>
      linarith
  rcases Nat.lt_or_gt_of_ne different with order | order
  · exact apart first second order firstEven secondEven equal (firstRounded (first + 1)).1
  · exact apart second first order secondEven firstEven equal.symm (secondRounded (second + 1)).1

theorem isRounded_down_le (x : ℝ) (first second : Nat)
    (low : format.gridValue first ≤ x) (high : x < format.gridValue (second + 1)) :
    first ≤ second :=
  Nat.le_of_lt_succ (format.gridValue_strictMono.lt_iff_lt.1 (low.trans_lt high))

theorem existsUnique_isRounded (rounding : MagnitudeRounding) (x : ℝ) (nonneg : 0 ≤ x) :
    ∃! magnitude, format.IsRounded rounding x magnitude := by
  cases rounding with
  | nearestEven =>
    obtain ⟨magnitude, rounded⟩ := format.exists_isRounded_nearestEven x nonneg
    exact ⟨magnitude, rounded,
      fun other also => format.isRounded_nearestEven_unique x other magnitude also rounded⟩
  | down =>
    obtain ⟨magnitude, rounded⟩ := format.exists_isRounded_down x nonneg
    exact ⟨magnitude, rounded, fun other also => le_antisymm
      (format.isRounded_down_le x other magnitude also.1 rounded.2)
      (format.isRounded_down_le x magnitude other rounded.1 also.2)⟩
  | up =>
    obtain ⟨magnitude, rounded⟩ := format.exists_isRounded_up x
    refine ⟨magnitude, rounded, fun other also => ?_⟩
    rcases lt_trichotomy other magnitude with below | same | above
    · exact absurd also.1 (not_le.2 (rounded.2 other below))
    · exact same
    · exact absurd rounded.1 (not_le.2 (also.2 magnitude above))

/-- Rounding to nearest does not carry a number across a number of the format. -/
theorem nearestEven_le (x : ℝ) (nearest bound : Nat)
    (rounded : format.IsRounded .nearestEven x nearest) (below : x ≤ format.gridValue bound) :
    nearest ≤ bound := by
  by_contra above
  have larger := format.gridValue_strictMono (Nat.lt_of_not_le above)
  have closest := (rounded bound).1
  rw [abs_sub_comm x, abs_sub_comm x, abs_of_nonneg (by linarith),
    abs_of_nonneg (sub_nonneg.2 below)] at closest
  linarith

theorem le_nearestEven (x : ℝ) (nearest bound : Nat)
    (rounded : format.IsRounded .nearestEven x nearest) (above : format.gridValue bound ≤ x) :
    bound ≤ nearest := by
  by_contra below
  have smaller := format.gridValue_strictMono (Nat.lt_of_not_le below)
  have closest := (rounded bound).1
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.2 above)] at closest
  linarith

/-- The error of rounding to nearest, in the last place of the result and relative to the number. -/
theorem nearestEven_error (x : ℝ) (magnitude : Nat) (nonneg : 0 ≤ x)
    (rounded : format.IsRounded .nearestEven x magnitude) :
    |format.gridValue magnitude - x| ≤ (2 : ℝ) ^ (format.splitMagnitude magnitude).2 / 2 ∧
      (format.gridValue format.minNormalMagnitude ≤ x →
        |format.gridValue magnitude - x| ≤ x / 2 ^ (format.fractionBits + 1)) := by
  have mono := format.gridValue_strictMono
  have half : |format.gridValue magnitude - x| ≤
      (2 : ℝ) ^ (format.splitMagnitude magnitude).2 / 2 ∧
      (x < format.gridValue magnitude → ∃ previous, magnitude = previous + 1 ∧
        format.gridValue magnitude - x ≤ (2 : ℝ) ^ (format.splitMagnitude previous).2 / 2) := by
    rcases le_or_gt (format.gridValue magnitude) x with under | beyond
    · refine ⟨?_, fun below => absurd below (not_lt.2 under)⟩
      have step := format.gridValue_succ magnitude
      have closest := (rounded (magnitude + 1)).1
      rw [abs_of_nonneg (sub_nonneg.2 under)] at closest
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 under)]
      rcases abs_cases (x - format.gridValue (magnitude + 1)) with ⟨next, _⟩ | ⟨next, _⟩
      · have larger := mono (Nat.lt_succ_self magnitude)
        rw [Nat.succ_eq_add_one] at larger
        linarith
      · linarith
    · have positive : magnitude ≠ 0 := by
        intro zero
        rw [zero, format.gridValue_zero] at beyond
        linarith
      obtain ⟨previous, equal⟩ := Nat.exists_eq_succ_of_ne_zero positive
      rw [Nat.succ_eq_add_one] at equal
      have step := format.gridValue_succ previous
      rw [← equal] at step
      have closest := (rounded previous).1
      rw [abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 beyond.le)] at closest
      have smaller : format.gridValue previous < format.gridValue magnitude := mono (by omega)
      have error : format.gridValue magnitude - x ≤
          (2 : ℝ) ^ (format.splitMagnitude previous).2 / 2 := by
        rcases abs_cases (x - format.gridValue previous) with ⟨last, _⟩ | ⟨last, _⟩ <;> linarith
      refine ⟨?_, fun _ => ⟨previous, equal, error⟩⟩
      rw [abs_of_nonneg (sub_nonneg.2 beyond.le)]
      refine error.trans (div_le_div_of_nonneg_right
        (zpow_le_zpow_right₀ one_le_two ?_) zero_le_two)
      rw [format.splitMagnitude_exponent, format.splitMagnitude_exponent]
      have order : previous / 2 ^ format.fractionBits ≤ magnitude / 2 ^ format.fractionBits :=
        Nat.div_le_div_right (by omega)
      omega
  refine ⟨half.1, fun normal => ?_⟩
  have two : (2 : ℝ) ≠ 0 := two_ne_zero
  have scale : (0 : ℝ) < 2 ^ (format.fractionBits + 1) := pow_pos two_pos _
  rw [le_div_iff₀ scale]
  obtain ⟨steps, significand, equal, upper, leading, split⟩ :=
    format.magnitude_decomposition magnitude
  have value : format.gridValue magnitude =
      significand * (2 : ℝ) ^ (format.minExponent + steps) := by
    rw [gridValue, split]
  have unit : (0 : ℝ) < (2 : ℝ) ^ (format.minExponent + steps) := zpow_pos two_pos _
  have smallest : format.minNormalMagnitude ≤ magnitude :=
    format.le_nearestEven x magnitude _ rounded normal
  unfold minNormalMagnitude at smallest
  have implicit : 2 ^ format.fractionBits ≤ significand := by
    rcases leading with zero | above
    · rw [zero, Nat.zero_mul, Nat.zero_add] at equal
      omega
    · exact above
  have half_scale : (2 : ℝ) ^ (format.fractionBits + 1) = 2 ^ format.fractionBits * 2 :=
    pow_succ _ _
  have implicitReal : (2 : ℝ) ^ format.fractionBits ≤ significand := by
    exact_mod_cast implicit
  have firstOfBinade : (2 : ℝ) ^ format.fractionBits * (2 : ℝ) ^ (format.minExponent + steps) ≤
      format.gridValue magnitude := by
    rw [value]
    exact mul_le_mul_of_nonneg_right implicitReal unit.le
  rcases le_or_gt (format.gridValue magnitude) x with under | beyond
  · have error := half.1
    rw [split] at error
    dsimp only at error
    calc |format.gridValue magnitude - x| * 2 ^ (format.fractionBits + 1)
        ≤ (2 : ℝ) ^ (format.minExponent + steps) / 2 * 2 ^ (format.fractionBits + 1) :=
          mul_le_mul_of_nonneg_right error scale.le
      _ = 2 ^ format.fractionBits * (2 : ℝ) ^ (format.minExponent + steps) := by
          rw [half_scale]
          ring
      _ ≤ x := firstOfBinade.trans under
  · obtain ⟨previous, previousEqual, error⟩ := half.2 beyond
    have positiveError : (0 : ℝ) ≤ format.gridValue magnitude - x := sub_nonneg.2 beyond.le
    rw [abs_of_nonneg positiveError]
    have step := format.gridValue_succ previous
    rw [← previousEqual] at step
    rcases Nat.eq_or_lt_of_le implicit with first | inside
    · -- The result is the first number of its binade, so the gap below it is half as wide.
      have positiveSteps : steps ≠ 0 := by
        intro zero
        rw [zero, Nat.zero_mul, Nat.zero_add, ← first] at equal
        have atLeast : format.gridValue magnitude ≤ x := by
          rw [equal]
          exact normal
        linarith
      obtain ⟨lower, stepsValue⟩ := Nat.exists_eq_succ_of_ne_zero positiveSteps
      rw [Nat.succ_eq_add_one] at stepsValue
      have twice := Nat.two_pow_succ format.fractionBits
      have positivePower : 0 < 2 ^ format.fractionBits := Nat.two_pow_pos _
      have previousParts : previous = lower * 2 ^ format.fractionBits +
          (2 ^ (format.fractionBits + 1) - 1) := by
        rw [stepsValue, Nat.succ_mul] at equal
        omega
      have exponent : (format.splitMagnitude previous).2 = format.minExponent + lower := by
        have below := format.splitMagnitude_parts (lower + 1) (2 ^ format.fractionBits - 1)
          (by omega)
        rw [ite_eq_right (by omega)] at below
        have same : (lower + 1) * 2 ^ format.fractionBits + (2 ^ format.fractionBits - 1) =
            previous := by
          rw [Nat.succ_mul]
          omega
        rw [same] at below
        rw [below]
        dsimp only
        rw [Nat.add_sub_cancel]
      have unitValue : (2 : ℝ) ^ (format.minExponent + steps) =
          (2 : ℝ) ^ (format.minExponent + lower) * 2 := by
        rw [stepsValue, ← zpow_add_one₀ two]
        congr 1
        omega
      rw [exponent] at error
      have lowerUnit : (0 : ℝ) < (2 : ℝ) ^ (format.minExponent + lower) := zpow_pos two_pos _
      have one : (1 : ℝ) ≤ 2 ^ format.fractionBits := one_le_pow₀ one_le_two
      have exact : format.gridValue magnitude =
          2 ^ format.fractionBits * ((2 : ℝ) ^ (format.minExponent + lower) * 2) := by
        rw [value, ← first, unitValue]
        push_cast
        ring
      have bounded : (format.gridValue magnitude - x) * 2 ^ (format.fractionBits + 1) ≤
          (2 : ℝ) ^ (format.minExponent + lower) / 2 * 2 ^ (format.fractionBits + 1) :=
        mul_le_mul_of_nonneg_right error scale.le
      have product : (2 : ℝ) ^ (format.minExponent + lower) ≤
          2 ^ format.fractionBits * (2 : ℝ) ^ (format.minExponent + lower) :=
        le_mul_of_one_le_left lowerUnit.le one
      rw [half_scale] at bounded ⊢
      nlinarith
    · -- The number below the result is in the same binade.
      have below := format.gridValue_add steps (significand - 1) (by omega)
        (Or.inr (by omega))
      have same : steps * 2 ^ format.fractionBits + (significand - 1) = previous := by omega
      rw [same] at below
      have gap : (2 : ℝ) ^ (format.splitMagnitude previous).2 =
          (2 : ℝ) ^ (format.minExponent + steps) := by
        have difference : format.gridValue magnitude - format.gridValue previous =
            (2 : ℝ) ^ (format.minExponent + steps) := by
          rw [value, below, Nat.cast_sub (by omega), Nat.cast_one]
          ring
        linarith
      rw [gap] at error
      have previousLarge : (2 : ℝ) ^ format.fractionBits *
          (2 : ℝ) ^ (format.minExponent + steps) ≤ format.gridValue previous := by
        rw [below]
        refine mul_le_mul_of_nonneg_right ?_ unit.le
        exact_mod_cast (show 2 ^ format.fractionBits ≤ significand - 1 by omega)
      have closest := (rounded previous).1
      rw [abs_sub_comm x, abs_of_nonneg positiveError] at closest
      have aboveLower : format.gridValue previous ≤ x := by
        rcases abs_cases (x - format.gridValue previous) with ⟨last, _⟩ | ⟨last, _⟩ <;> linarith
      calc (format.gridValue magnitude - x) * 2 ^ (format.fractionBits + 1)
          ≤ (2 : ℝ) ^ (format.minExponent + steps) / 2 * 2 ^ (format.fractionBits + 1) :=
            mul_le_mul_of_nonneg_right error scale.le
        _ = 2 ^ format.fractionBits * (2 : ℝ) ^ (format.minExponent + steps) := by
            rw [half_scale]
            ring
        _ ≤ x := previousLarge.trans aboveLower

end ArcModel.FloatFormat
