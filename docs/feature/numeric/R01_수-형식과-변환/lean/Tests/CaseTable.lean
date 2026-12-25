import Numeric.Cases
import Tests.ExpectedCases

open ArcModel ExpectedCases

/-! Compares the case lists of `Numeric/Cases.lean` with the rows of `Tests/ExpectedCases.lean`, in
any order. -/

def casesOfRequirement : List (String × Array Case) :=
  [("R01-R10", Cases.OpenCL.cases), ("R01-R11", Cases.OneDNN.cases),
    ("R01-R12", Cases.DirectML.cases), ("R01-R13", Cases.OnnxRuntime.cases),
    ("R01-R14", Cases.Vulkan.cases), ("R01-R15", Cases.OpenVINO.cases),
    ("R01-R16", Cases.OneDNN.stochasticCases), ("R01-R17", Cases.OneDNN.fpmathCases)]

def sameRounding : RoundingRule → RoundingRule → Bool
  | .to left, .to right => left = right
  | .neighbours, .neighbours => true
  | .stochastic, .stochastic => true
  | _, _ => false

/-- Boundary values of the exponent and fraction fields of `binary32`, with both signs. -/
def floatBoundaryPatterns : List Nat :=
  [0, 2 ^ 31].flatMap fun sign =>
    [0, 1, 126, 127, 128, 157, 158, 189, 190, 254, 255].flatMap fun exponent =>
      [0, 1, 0x0fffff, 0x100000, 0x200000, 0x300000, 0x3fffff, 0x400000, 0x700000, 0x7fffff].map
        fun fraction => sign + exponent * 2 ^ 23 + fraction

/-- The ends of the integer types and their neighbours, with both signs, in `width` bits. -/
def integerBoundaryPatterns (width : Nat) : List Nat :=
  let ends : List Int :=
    [0, 2 ^ 7, 2 ^ 8, 2 ^ 15, 2 ^ 16, 2 ^ 31, 2 ^ 32, 2 ^ 63, 2 ^ 64]
  let near := ends.flatMap fun value => [value - 2, value - 1, value, value + 1, value + 2]
  (near ++ near.map (- ·)).map fun value => (value % 2 ^ width).toNat

/-- Every pattern of a source of up to 16 bits, and the boundary patterns of a wider one. -/
def checkedPatterns (source : NumberType) : Option (List Nat) :=
  if source.storageWidth ≤ 16 then some (List.range (2 ^ source.storageWidth))
  else match source with
    | .float .binary32 => some floatBoundaryPatterns
    | .integer _ width => some (integerBoundaryPatterns width)
    | _ => none

/-- The first pattern on which the known defect of the case and the expected inputs differ. -/
def defectDifference (actual : Case) (expected : Expected) : Option String :=
  match checkedPatterns actual.source with
  | none => some "no boundary patterns for the source"
  | some patterns =>
    (patterns.find? fun bits =>
      decide (actual.knownDefect.Covers actual.source actual.target bits)
        != expected.isDefectInput bits).map
      fun bits => s!"defect inputs differ at {String.ofList (Nat.toDigits 16 bits)}"

def differences (actual : Case) (expected : Expected) : List String :=
  let wanted := expected.case
  let fields : List (String × Bool) :=
    [("source", decide (actual.source = wanted.source)),
      ("target", decide (actual.target = wanted.target)),
      ("rounding",
        expected.anyRounding || sameRounding actual.rule.rounding wanted.rule.rounding),
      ("through", decide (actual.rule.through = wanted.rule.through)),
      ("narrowings", decide (actual.rule.narrowings = wanted.rule.narrowings)),
      ("subnormalOperand",
        decide (actual.rule.subnormalOperand = wanted.rule.subnormalOperand)),
      ("subnormalResult", decide (actual.rule.subnormalResult = wanted.rule.subnormalResult)),
      ("outOfRange", decide (actual.rule.outOfRange = wanted.rule.outOfRange)),
      ("nanIsZero", actual.rule.nanIsZero == wanted.rule.nanIsZero),
      ("addsZero", actual.rule.addsZero == wanted.rule.addsZero),
      ("overflowIsSpecial", actual.rule.overflowIsSpecial == wanted.rule.overflowIsSpecial),
      ("anyZeroSign", actual.rule.anyZeroSign == wanted.rule.anyZeroSign),
      ("shape", decide (actual.shape = wanted.shape)),
      ("knownDefect", decide (actual.knownDefect = wanted.knownDefect))]
  (fields.filter (!·.2)).map (·.1) ++
    (if actual.source = wanted.source then (defectDifference actual expected).toList else [])

/-- One line for each case name that is missing, repeated, not expected or different. -/
def mismatchesOfPath (actual : Array Case) (expected : List Expected) : List String :=
  let ofRow := expected.filterMap fun row =>
    let name := row.case.name
    match (actual.filter (·.name == name)).toList with
    | [] => some s!"{name}: missing"
    | [case] =>
      match differences case row with
      | [] => none
      | found => some s!"{name}: {", ".intercalate found}"
    | _ => some s!"{name}: repeated"
  let unexpected := actual.toList.filterMap fun case =>
    if expected.any (·.case.name == case.name) then none else some s!"{case.name}: not expected"
  ofRow ++ unexpected

def main : IO UInt32 := do
  let mut cases := 0
  let mut mismatches := 0
  for (requirement, actual) in casesOfRequirement do
    match paths.lookup requirement with
    | none =>
      mismatches := mismatches + 1
      IO.println s!"mismatch {requirement}: no expected rows"
    | some expected =>
      for mismatch in mismatchesOfPath actual expected do
        mismatches := mismatches + 1
        IO.println s!"mismatch {requirement} {mismatch}"
    cases := cases + actual.size
    IO.println s!"{requirement} cases={actual.size}"
  IO.println s!"cases={cases} mismatches={mismatches}"
  return if mismatches = 0 then 0 else 1
