import ArcModel.Conversion

open ArcModel

/-! Compares `NumberType.read` on integer and boolean patterns with the value the bits stand for. -/

/-- Signedness, width and pattern at the boundaries of the eight integer types. -/
def integerCases : List (Bool × Nat × Nat) :=
  [false, true].flatMap fun signed =>
    [8, 16, 32, 64].flatMap fun width =>
      [0, 1, 2 ^ (width - 1) - 1, 2 ^ (width - 1), 2 ^ width - 1].map fun bits =>
        (signed, width, bits)

def expectedInteger (signed : Bool) (width bits : Nat) : Int :=
  if signed ∧ 2 ^ (width - 1) ≤ bits then -((2 ^ width - bits : Nat) : Int) else bits

def isWholeNumber (reading : Reading) (value : Int) : Bool :=
  match reading with
  | .number negative mantissa exponent =>
    negative == decide (value < 0) && mantissa == value.natAbs && exponent == 0
  | _ => false

def main : IO UInt32 := do
  let integerMismatches := integerCases.countP fun (signed, width, bits) =>
    !isWholeNumber ((NumberType.integer signed width).read bits) (expectedInteger signed width bits)
  let booleanPatterns := List.range 256
  let booleanMismatches := booleanPatterns.countP fun bits =>
    !isWholeNumber (NumberType.boolean.read bits) (if bits = 0 then 0 else 1)
  let mismatches := integerMismatches + booleanMismatches
  IO.println s!"checked={integerCases.length + booleanPatterns.length} mismatches={mismatches}"
  return if mismatches = 0 then 0 else 1
