module

public import ArcModel.Widening

@[expose] public section

open ArcModel

/-- Rounding to nearest twice, first to a format that has every number of the target, gives one of
the two neighbours of the exact number. -/
theorem «R01-R7» : ∀ source ∈ FloatFormat.all, ∀ middle ∈ FloatFormat.all,
    ∀ target ∈ FloatFormat.all, target.IsWidening middle → ∀ bits < 2 ^ source.width,
    ∀ negative value, source.meaning bits = .number negative value →
    ∃ magnitude, (target.IsRounded .down value magnitude ∨ target.IsRounded .up value magnitude) ∧
      middle.convert target .nearestEven .special
          (source.convert middle .nearestEven .special bits) =
        target.withSign negative (target.limitMagnitude .nearestEven .special magnitude) := by
  intro source _ middle _ target _ widening bits _ negative value means
  have infinite : middle.hasInfinity = true := widening.2.1
  obtain ⟨mantissa, exponent, reading, rfl⟩ :=
    source.read_of_meaning_number bits negative value means
  set value := (mantissa : ℝ) * (2 : ℝ) ^ exponent
  have nonneg : 0 ≤ value := mul_nonneg (Nat.cast_nonneg _) (zpow_pos two_pos _).le
  set first := middle.roundMagnitude .nearestEven mantissa exponent
  have firstRounded : middle.IsRounded .nearestEven value first :=
    middle.isRounded_roundMagnitude .nearestEven mantissa exponent
  have firstBits : source.convert middle .nearestEven .special bits =
      middle.withSign negative (middle.limitMagnitude .nearestEven .special first) := by
    unfold FloatFormat.convert
    rw [reading]
    exact middle.roundBits_eq .nearestEven .special negative mantissa exponent
  rw [firstBits]
  by_cases finite : first ≤ middle.maxFiniteMagnitude
  swap
  · have special : middle.specialMagnitude = middle.infinityMagnitude := by
      rw [FloatFormat.specialMagnitude, ite_eq_left infinite]
    have overflowed : middle.limitMagnitude .nearestEven .special first =
        middle.infinityMagnitude := by
      rw [FloatFormat.limitMagnitude, ite_eq_right finite, ite_eq_right (by decide), special]
    have secondRead := middle.read_of_meaning_infinity _ negative
      (middle.meaning_withSign_infinity negative infinite)
    obtain ⟨larger, largerRounded⟩ := target.exists_isRounded_up value
    have beyond : ¬ larger ≤ target.maxFiniteMagnitude := by
      intro inside
      obtain ⟨same, sameInside, equal⟩ :=
        FloatFormat.exists_finite_gridValue_eq target middle widening larger inside
      exact finite ((middle.nearestEven_le value first same firstRounded
        (equal.symm ▸ largerRounded.1)).trans sameInside)
    refine ⟨larger, Or.inr largerRounded, ?_⟩
    rw [overflowed]
    unfold FloatFormat.convert
    rw [secondRead]
    dsimp only
    rw [ite_eq_right (show OverflowRule.special ≠ .saturate by decide),
      FloatFormat.limitMagnitude, ite_eq_right beyond, ite_eq_right (by decide)]
  have kept : middle.limitMagnitude .nearestEven .special first = first := by
    rw [FloatFormat.limitMagnitude, ite_eq_left finite]
  obtain ⟨movedMantissa, movedExponent, secondRead, movedValue⟩ :=
    middle.read_of_meaning_number _ negative _ (middle.meaning_withSign_of_le negative first finite)
  set second := target.roundMagnitude .nearestEven movedMantissa movedExponent
  have secondRounded : target.IsRounded .nearestEven (middle.gridValue first) second :=
    movedValue ▸ target.isRounded_roundMagnitude .nearestEven movedMantissa movedExponent
  have secondBits : middle.convert target .nearestEven .special (middle.withSign negative first) =
      target.withSign negative (target.limitMagnitude .nearestEven .special second) := by
    unfold FloatFormat.convert
    rw [secondRead]
    exact target.roundBits_eq .nearestEven .special negative movedMantissa movedExponent
  rw [kept, secondBits]
  refine ⟨second, ?_, rfl⟩
  obtain ⟨below, low, high⟩ := target.exists_isRounded_down value nonneg
  obtain ⟨lower, lowerEqual⟩ :=
    FloatFormat.exists_gridValue_eq target middle widening.1 widening.2.2.1 below
  obtain ⟨upper, upperEqual⟩ :=
    FloatFormat.exists_gridValue_eq target middle widening.1 widening.2.2.1 (below + 1)
  have atLeast : target.gridValue below ≤ middle.gridValue first :=
    lowerEqual ▸ middle.gridValue_strictMono.monotone
      (middle.le_nearestEven value first lower firstRounded (lowerEqual.symm ▸ low))
  have atMost : middle.gridValue first ≤ target.gridValue (below + 1) :=
    upperEqual ▸ middle.gridValue_strictMono.monotone
      (middle.nearestEven_le value first upper firstRounded (upperEqual.symm ▸ high.le))
  have atLeastBelow : below ≤ second :=
    target.le_nearestEven _ second below secondRounded atLeast
  have atMostNext : second ≤ below + 1 :=
    target.nearestEven_le _ second (below + 1) secondRounded atMost
  rcases Nat.eq_or_lt_of_le atLeastBelow with same | above
  · exact Or.inl (same ▸ ⟨low, high⟩)
  have next : second = below + 1 := by omega
  refine Or.inr (next ▸ ⟨high.le, fun less order => ?_⟩)
  have strict : target.gridValue below < value := by
    refine lt_of_le_of_ne low fun exactValue => ?_
    have stays : middle.gridValue first ≤ target.gridValue below :=
      lowerEqual ▸ middle.gridValue_strictMono.monotone
        (middle.nearestEven_le value first lower firstRounded
          (le_of_eq (exactValue.symm.trans lowerEqual.symm)))
    have : second ≤ below := target.nearestEven_le _ second below secondRounded stays
    omega
  exact (target.gridValue_strictMono.monotone (Nat.le_of_lt_succ order)).trans_lt strict
