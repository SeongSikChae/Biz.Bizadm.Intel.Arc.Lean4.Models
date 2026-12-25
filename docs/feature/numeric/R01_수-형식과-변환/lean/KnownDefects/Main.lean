import Conformance.Oracle
import Numeric.Cases
import Numeric.Generator

open ArcModel

/-! Writes, for each case of a requirement that has a known defect, one input line that holds only
inputs the defect is on. -/

def casesWithDefects : List (String × Array Case) :=
  [("R01-R11", Cases.OneDNN.cases), ("R01-R13", Cases.OnnxRuntime.cases),
    ("R01-R14", Cases.Vulkan.cases), ("R01-R15", Cases.OpenVINO.cases)]

def fail (reason : String) : IO UInt32 := do
  IO.eprintln s!"{reason}\nusage: generate-known-defects <requirement> <seed> <max-size>"
  return 2

def main : List String → IO UInt32
  | [requirement, seedArg, sizeArg] =>
    match casesWithDefects.lookup requirement, Conformance.parseNatArg seedArg,
        Conformance.parseNatArg sizeArg with
    | none, _, _ => fail s!"no known defects are listed for requirement {requirement}"
    | _, none, _ => fail s!"the seed is not a decimal number: {seedArg}"
    | _, _, none => fail s!"the size is not a decimal number: {sizeArg}"
    | some cases, some seed, some size => do
      let stdout ← IO.getStdout
      for input in Generator.generateDefects cases seed size do
        stdout.putStr (input.toText ++ "\n")
      stdout.flush
      return 0
  | _ => fail "expected three arguments"
