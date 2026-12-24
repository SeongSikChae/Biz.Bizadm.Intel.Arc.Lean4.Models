module

public import Numeric.FloatFormat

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
  sorry
