module

public import ArcModel.FormatFields

@[expose] public section

open ArcModel

/-- Every pattern of the seven formats means the number, infinity or NaN given by its sign, exponent
and fraction fields. -/
theorem «R01-R1» : ∀ format ∈ FloatFormat.all, ∀ bits : Nat, bits < 2 ^ format.width →
    let fractionBits := format.fractionBits
    let exponentBits := format.core.exponentBits
    let negative := decide (2 ^ (format.width - 1) ≤ bits)
    let exponentField := bits / 2 ^ fractionBits % 2 ^ exponentBits
    let fraction := bits % 2 ^ fractionBits
    let bias : Int := 2 ^ (exponentBits - 1) - 1
    format.meaning bits =
      if exponentField = 2 ^ exponentBits - 1 ∧ format.hasInfinity = true then
        if fraction = 0 then .infinity negative else .nan
      else if exponentField = 2 ^ exponentBits - 1 ∧ fraction = 2 ^ fractionBits - 1 then .nan
      else if exponentField = 0 then
        .number negative ((fraction : ℝ) / 2 ^ fractionBits * (2 : ℝ) ^ (1 - bias))
      else
        .number negative
          ((1 + (fraction : ℝ) / 2 ^ fractionBits) * (2 : ℝ) ^ ((exponentField : Int) - bias)) := by
  intro format _ bits h
  dsimp only
  have grid := format.gridValue_magnitudeOf bits
  dsimp only at grid
  cases infinite : format.hasInfinity
  · rw [format.meaning_of_not_hasInfinity bits h infinite, grid]
    simp only [Bool.false_eq_true, and_false, ite_false]
    split_ifs <;> rfl
  · rw [format.meaning_of_hasInfinity bits h infinite, grid]
    simp only [and_true]
    split_ifs <;> first | rfl | omega
