import Numeric.Cases

open ArcModel

/-! Compares `allowedResults` with output patterns that a case must accept or reject. Each line of
the vector file is `<path> <case> <input> <accepted> <rejected>`, with patterns in hexadecimal,
separated by commas, and `-` for none. -/

def casesOfPath : String → Option (Array Case)
  | "R10" => some Cases.OpenCL.cases
  | "R11" => some Cases.OneDNN.cases
  | "R12" => some Cases.DirectML.cases
  | "R13" => some Cases.OnnxRuntime.cases
  | "R14" => some Cases.Vulkan.cases
  | "R15" => some Cases.OpenVINO.cases
  | "R16" => some Cases.OneDNN.stochasticCases
  | "R17" => some Cases.OneDNN.fpmathCases
  | _ => none

def parseHexWord (text : String) : Option Nat :=
  if text.isEmpty then none
  else text.toList.foldlM (init := 0) fun value digit =>
    if digit.isDigit then some (16 * value + (digit.toNat - '0'.toNat))
    else if 'a' ≤ digit ∧ digit ≤ 'f' then some (16 * value + (digit.toNat - 'a'.toNat + 10))
    else none

def parsePatterns (text : String) : Option (List Nat) :=
  if text == "-" then some [] else (text.splitOn ",").mapM parseHexWord

structure Expectation where
  case : Case
  input : Nat
  accepted : List Nat
  rejected : List Nat

def parseExpectation (line : String) : Option Expectation :=
  match line.splitOn " " with
  | [path, name, input, accepted, rejected] => do
    let case ← (← casesOfPath path).find? (·.name == name)
    some
      { case, input := ← parseHexWord input,
        accepted := ← parsePatterns accepted, rejected := ← parsePatterns rejected }
  | _ => none

/-- The output patterns on which the rule of the case disagrees with the expectation. -/
def disagreements (expectation : Expectation) : List (String × Nat) :=
  let case := expectation.case
  let allowed := allowedResults case.rule case.source case.target expectation.input
  let accepts (output : Nat) : Bool := decide (allowed.Accepts (UInt64.ofNat output))
  (expectation.accepted.filter (!accepts ·)).map (("not accepted", ·)) ++
    (expectation.rejected.filter accepts).map (("not rejected", ·))

def checkExpectations (lines : Array String) : IO UInt32 := do
  let mut checked := 0
  let mut failures := 0
  for (line, row) in lines.zipIdx do
    let some expectation := parseExpectation line
      | IO.eprintln s!"line {row + 1} cannot be read: {line}"
        return 2
    checked := checked + expectation.accepted.length + expectation.rejected.length
    for (problem, output) in disagreements expectation do
      failures := failures + 1
      IO.println s!"line {row + 1} {problem} {String.ofList (Nat.toDigits 16 output)}: {line}"
  IO.println s!"checked={checked} failures={failures}"
  return if failures = 0 then 0 else 1

def main : List String → IO UInt32
  | [vectorFile] => do
    let lines ← IO.FS.lines vectorFile
    if lines.isEmpty then
      IO.eprintln s!"no vectors: {vectorFile} has no lines"
      return 2
    checkExpectations lines
  | _ => do
    IO.eprintln "usage: <vector-file>"
    return 2
