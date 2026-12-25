module

import ArcModel.Conversion
import ArcModel.Diagnose
import Workaround.Stochastic

/-! `check-stochastic <seed> <input-file> <output-file> <max-reports>` judges the output of a
stochastic rounding of `binary32` numbers: every element has to be the result of the program for the
random word that the seed and the position of the element give. -/

open ArcModel Workaround

structure Line where
  target : FloatFormat
  program : Program
  elements : Tensor UInt64

def targets : List (String × FloatFormat × Program) :=
  [("f16", .binary16, f32ToF16Stochastic), ("bf16", .bfloat16, f32ToBf16Stochastic),
   ("e5m2", .float8E5M2, f32ToE5m2Stochastic), ("e4m3", .float8E4M3, f32ToE4m3Stochastic)]

def cases : List (String × FloatFormat × Program) :=
  targets.flatMap fun (name, rounding) =>
    ["reorder", "matmul"].map fun path => (s!"f32-{name}-{path}", rounding)

def parseLine (line : String) : Option Line :=
  match line.splitOn " " with
  | [name, text] => do
    let (target, program) ← cases.lookup name
    let elements ← parseTensorOfWidth 32 text
    some ⟨target, program, elements⟩
  | _ => none

def singleOutput (program : Program) (inputs : List UInt32) : Option UInt32 :=
  match program.run inputs with
  | some [output] => some output
  | _ => none

/-- The position counts the elements of the whole tensor of one line. -/
def judge (seed : UInt32) (line : Line) (position : Nat) (output : UInt64) : Verdict :=
  let number := (line.elements.words.getD position 0).toUInt32
  let expected := (singleOutput randomWord [seed, position.toUInt32]).bind fun random =>
    singleOutput line.program [number, random]
  match expected with
  | some value =>
    if value.toUInt64 = output ∨
        (line.target.IsNaN value.toNat ∧ line.target.IsNaN output.toNat)
    then .pass else .mismatch
  | none => .mismatch

def diagnosis (seed : UInt32) : WidthDiagnosis Line where
  parseInput := parseLine
  outputShape line := line.elements.shape
  outputWidth line := line.target.width
  inputBits line position := [showBits 32 (line.elements.words.getD position 0)]
  verdict := judge seed

public def main (args : List String) : IO UInt32 := do
  let usage := "usage: <seed> <input-file> <output-file> <max-reports>"
  match args with
  | [seedArg, inputFile, outputFile, limitArg] =>
    match (TensorText.parseSize seedArg).filter (· < 2 ^ 32), TensorText.parseSize limitArg with
    | some seed, some _ =>
      diagnoseWidthMain (diagnosis seed.toUInt32) [inputFile, outputFile, limitArg]
    | _, _ =>
      IO.eprintln usage
      return 2
  | _ =>
    IO.eprintln usage
    return 2
