module

import ArcModel.Conversion
import ArcModel.Diagnose
import Workaround.Conversions

/-! `check-e5m2`: judges a conversion to `e5m2` that was made elsewhere, element by element,
against the result of the program in `Workaround.Conversions`. -/

open ArcModel Workaround

/-- How one kind of input line is converted. -/
structure ConversionCase where
  sourceWidth : Nat
  program : Program
  /-- How far an element is moved to the left to make the input word of `program`. -/
  shift : UInt64

/-- A `bf16` pattern moved up by 16 bits is the `f32` pattern of the same number. -/
def conversionCases : List (String × ConversionCase) :=
  [("f32-e5m2", ⟨32, f32ToE5m2, 0⟩),
   ("f16-e5m2", ⟨16, f16ToE5m2, 0⟩),
   ("bf16-e5m2", ⟨16, f32ToE5m2, 16⟩)]

structure InputLine where
  conversion : ConversionCase
  elements : Tensor UInt64

def parseInputLine (line : String) : Option InputLine :=
  match line.splitOn " " with
  | [name, text] => do
    let conversion ← conversionCases.lookup name
    let elements ← parseTensorOfWidth conversion.sourceWidth text
    some ⟨conversion, elements⟩
  | _ => none

def ConversionCase.expected (conversion : ConversionCase) (element : UInt64) : Option UInt64 :=
  match conversion.program.run [(element <<< conversion.shift).toUInt32] with
  | some [result] => some result.toUInt64
  | _ => none

/-- Any NaN stands for any other one. -/
def isSameResult (expected output : UInt64) : Bool :=
  expected == output ||
    (FloatFormat.float8E5M2.IsNaN expected.toNat && FloatFormat.float8E5M2.IsNaN output.toNat)

def diagnosis : WidthDiagnosis InputLine where
  parseInput := parseInputLine
  outputShape line := line.elements.shape
  outputWidth _ := 8
  inputBits line position :=
    [showBits line.conversion.sourceWidth (line.elements.words.getD position 0)]
  verdict line position output :=
    match line.conversion.expected (line.elements.words.getD position 0) with
    | some expected => if isSameResult expected output then .pass else .mismatch
    | none => .mismatch

public def main (args : List String) : IO UInt32 := diagnoseWidthMain diagnosis args
