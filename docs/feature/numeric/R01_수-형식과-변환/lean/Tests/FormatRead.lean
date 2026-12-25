import ArcModel.Conversion

open ArcModel

/-! Compares `FloatFormat.read` with the number that the sign, exponent and fraction fields of a
pattern give. -/

inductive Expected where
  | nan
  | infinity (negative : Bool)
  | number (negative : Bool) (magnitude : Rat)
deriving DecidableEq

/-- A format under test with its field widths written out. -/
structure Subject where
  format : FloatFormat
  exponentBits : Nat
  fractionBits : Nat
  hasInfinity : Bool

def everyPatternSubjects : List Subject :=
  [{ format := .float8E5M2, exponentBits := 5, fractionBits := 2, hasInfinity := true },
    { format := .float8E4M3, exponentBits := 4, fractionBits := 3, hasInfinity := false },
    { format := .binary16, exponentBits := 5, fractionBits := 10, hasInfinity := true },
    { format := .bfloat16, exponentBits := 8, fractionBits := 7, hasInfinity := true }]

def boundarySubjects : List Subject :=
  [{ format := .tensorFloat32, exponentBits := 8, fractionBits := 10, hasInfinity := true },
    { format := .binary32, exponentBits := 8, fractionBits := 23, hasInfinity := true },
    { format := .binary64, exponentBits := 11, fractionBits := 52, hasInfinity := true }]

def powerOfTwo (exponent : Int) : Rat :=
  if 0 ≤ exponent then (2 ^ exponent.toNat : Nat) else 1 / (2 ^ (-exponent).toNat : Nat)

def expected (subject : Subject) (bits : Nat) : Expected :=
  let exponentBits := subject.exponentBits
  let fractionBits := subject.fractionBits
  let negative := decide (2 ^ (exponentBits + fractionBits) ≤ bits)
  let exponentField := bits / 2 ^ fractionBits % 2 ^ exponentBits
  let fraction := bits % 2 ^ fractionBits
  let bias : Int := 2 ^ (exponentBits - 1) - 1
  if exponentField = 2 ^ exponentBits - 1 ∧ subject.hasInfinity = true then
    if fraction = 0 then .infinity negative else .nan
  else if exponentField = 2 ^ exponentBits - 1 ∧ fraction = 2 ^ fractionBits - 1 then .nan
  else if exponentField = 0 then
    .number negative ((fraction : Rat) / (2 ^ fractionBits : Nat) * powerOfTwo (1 - bias))
  else
    .number negative
      ((1 + (fraction : Rat) / (2 ^ fractionBits : Nat)) * powerOfTwo (exponentField - bias))

def observed : Reading → Expected
  | .nan => .nan
  | .infinity negative => .infinity negative
  | .number negative mantissa exponent => .number negative (mantissa * powerOfTwo exponent)

def everyPattern (subject : Subject) : List Nat :=
  List.range (2 ^ (1 + subject.exponentBits + subject.fractionBits))

/-- Both signs of zero, the smallest and largest subnormal numbers, the smallest normal number, one,
the largest finite number, infinity, the quiet NaN and the NaN with significand one. -/
def boundaryPatterns (subject : Subject) : List Nat :=
  let exponentBits := subject.exponentBits
  let fractionBits := subject.fractionBits
  let top := 2 ^ exponentBits - 1
  let full := 2 ^ fractionBits - 1
  let magnitudes : List (Nat × Nat) :=
    [(0, 0), (0, 1), (0, full), (1, 0), (2 ^ (exponentBits - 1) - 1, 0), (top - 1, full), (top, 0),
      (top, 2 ^ (fractionBits - 1)), (top, 1)]
  [0, 2 ^ (exponentBits + fractionBits)].flatMap fun sign =>
    magnitudes.map fun (exponentField, fraction) =>
      sign + exponentField * 2 ^ fractionBits + fraction

def main : IO UInt32 := do
  let cases :=
    everyPatternSubjects.flatMap (fun subject => (everyPattern subject).map (subject, ·)) ++
      boundarySubjects.flatMap (fun subject => (boundaryPatterns subject).map (subject, ·))
  let mismatches := cases.countP fun (subject, bits) =>
    observed (subject.format.read bits) != expected subject bits
  IO.println s!"checked={cases.length} mismatches={mismatches}"
  return if mismatches = 0 then 0 else 1
