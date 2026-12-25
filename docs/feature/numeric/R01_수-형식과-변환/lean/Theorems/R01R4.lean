module

public import ArcModel.GridValue
public import ArcModel.SignedMagnitude

@[expose] public section

open ArcModel

/-- A finite result of rounding a real number to nearest is at most half a unit in its last place
away from the number, and at most `2 ^ -(fractionBits + 1)` of the number when that is not below the
smallest normal number. -/
theorem «R01-R4» : ∀ format ∈ FloatFormat.all,
    ∀ (negative : Bool) (x : ℝ) (magnitude : Nat), 0 ≤ x →
    format.IsRounded .nearestEven x magnitude → magnitude ≤ format.maxFiniteMagnitude →
      ∃ rounded, format.meaning (format.withSign negative magnitude) = .number negative rounded ∧
        |rounded - x| ≤ (2 : ℝ) ^ (format.splitMagnitude magnitude).2 / 2 ∧
        (format.gridValue format.minNormalMagnitude ≤ x →
          |rounded - x| ≤ x / 2 ^ (format.fractionBits + 1)) := by
  intro format _ negative x magnitude nonneg rounded finite
  exact ⟨format.gridValue magnitude, format.meaning_withSign_of_le negative magnitude finite,
    format.nearestEven_error x magnitude nonneg rounded⟩
