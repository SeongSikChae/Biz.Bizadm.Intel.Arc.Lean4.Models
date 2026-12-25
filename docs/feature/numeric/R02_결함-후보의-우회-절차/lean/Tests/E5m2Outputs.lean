module

import ArcModel.Conversion
import ArcModel.Diagnose
import Workaround.Conversions

/-! `test-e5m2-outputs <kind> <input-file> <output-file>`: writes an output file for `check-e5m2`,
right or wrong in the way `<kind>` names. Standard output gets the lines that `check-e5m2` must
print for that file, and standard error the number of wrong elements of each case. -/

open ArcModel Workaround

def target : FloatFormat := .float8E5M2

def runProgram (program : Program) (word : UInt64) : Option UInt64 :=
  match program.run [word.toUInt32] with
  | some [result] => some result.toUInt64
  | _ => none

structure SourceCase where
  width : Nat
  format : FloatFormat
  convertByProgram : UInt64 → Option UInt64

def sourceCases : List (String × SourceCase) :=
  [("f32-e5m2", ⟨32, .binary32, runProgram f32ToE5m2⟩),
   ("f16-e5m2", ⟨16, .binary16, runProgram f16ToE5m2⟩),
   ("bf16-e5m2", ⟨16, .bfloat16, fun word => runProgram f32ToE5m2 (word <<< 16)⟩)]

/-- One input element and the result of the program for it. -/
structure Element where
  source : FloatFormat
  word : UInt64
  result : UInt64

namespace Element

def isNegative (element : Element) : Bool := element.source.isNegative element.word.toNat

def signBit (element : Element) : UInt64 := element.isNegative.toUInt64 <<< 7

def isNaN (element : Element) : Bool := element.source.IsNaN element.word.toNat

def isInfinite (element : Element) : Bool :=
  !element.isNaN &&
    element.source.magnitudeOf element.word.toNat == element.source.infinityMagnitude

def convert (element : Element) (mode : RoundingMode) : UInt64 :=
  (element.source.convert target mode .special element.word.toNat).toUInt64

def towardZero (element : Element) : UInt64 := element.convert .towardZero

def awayFromZero (element : Element) : UInt64 :=
  element.convert (if element.isNegative then .towardNegative else .towardPositive)

def otherNeighbor (element : Element) : UInt64 :=
  if element.result == element.towardZero then element.awayFromZero else element.towardZero

/-- `mantissa * 2 ^ exponent` in units of the smallest `binary32` number, so that every value of the
sources and of the target is a natural number. -/
def inSmallestUnits (mantissa : Nat) (exponent : Int) : Nat :=
  mantissa * 2 ^ (exponent - FloatFormat.binary32.minExponent).toNat

/-- The number with these magnitude bits in the target, without a limit on the exponent. -/
def targetValue (magnitude : Nat) : Nat :=
  let (mantissa, exponent) := target.splitMagnitude magnitude
  inSmallestUnits mantissa exponent

/-- The exact value lies halfway between its two neighbors. -/
def isTie (element : Element) : Bool :=
  match element.source.read element.word.toNat with
  | .number _ mantissa exponent =>
    let lower := target.magnitudeOf element.towardZero.toNat
    2 * inSmallestUnits mantissa exponent == targetValue lower + targetValue (lower + 1)
  | _ => false

def resultMagnitude (element : Element) : Nat := target.magnitudeOf element.result.toNat

end Element

/-- What each `<kind>` writes for one element. -/
def alterations : List (String × (Element → UInt64)) :=
  [("right", fun element => element.result),
   ("other-nan", fun element =>
     if element.isNaN then (if element.result == 0x7e then 0xfd else 0x7e) else element.result),
   ("other-neighbor", fun element =>
     if element.isNaN || element.isInfinite || element.towardZero == element.awayFromZero then
       element.result
     else element.otherNeighbor),
   ("tie", fun element => if element.isTie then element.otherNeighbor else element.result),
   ("nan-input", fun element => if element.isNaN then 0 else element.result),
   ("infinity-input", fun element =>
     if element.isInfinite then element.signBit ||| 0x7b else element.result),
   ("overflow", fun element =>
     if !element.isInfinite && element.resultMagnitude == target.infinityMagnitude then
       element.signBit ||| 0x7b
     else element.result),
   ("subnormal", fun element =>
     if 0 < element.resultMagnitude && element.resultMagnitude < target.minNormalMagnitude then
       element.signBit
     else element.result),
   ("zero-sign", fun element =>
     if element.resultMagnitude == 0 then element.result ^^^ 0x80 else element.result),
   ("number-to-nan", fun element =>
     if target.IsNaN element.result.toNat then element.result else element.signBit ||| 0x7e)]

def differs (result output : UInt64) : Bool :=
  result != output && !(target.IsNaN result.toNat && target.IsNaN output.toNat)

def writeOutputs (alter : Element → UInt64) (inputFile outputFile : String) : IO UInt32 := do
  let handle ← IO.FS.Handle.mk outputFile .write
  let mut changed : Std.HashMap String Nat := {}
  let mut row := 0
  for line in ← IO.FS.lines inputFile do
    row := row + 1
    let [name, text] := line.splitOn " " | return 2
    let some sourceCase := sourceCases.lookup name | return 2
    let some elements := parseTensorOfWidth sourceCase.width text | return 2
    let mut digits := ""
    for h : position in [0:elements.words.size] do
      let word := elements.words[position]
      let some result := sourceCase.convertByProgram word | return 2
      let output := alter ⟨sourceCase.format, word, result⟩
      digits := digits ++ showBits 8 output
      if differs result output then
        changed := changed.insert name (changed.getD name 0 + 1)
        let index := TensorText.showShape (denseIndex elements.shape position)
        IO.println <| s!"mismatch line {row} index {index} " ++
          s!"inputs {showBits sourceCase.width word} output {showBits 8 output}"
    handle.putStr s!"8{TensorText.showShape elements.shape}:{digits}\n"
  let total := changed.fold (fun total _ count => total + count) 0
  IO.println s!"mismatchedLines=0 mismatch={total} undecided=0 hidden=0"
  for (name, _) in sourceCases do
    IO.eprintln s!"{name} changed={changed.getD name 0}"
  return 0

public def main : List String → IO UInt32
  | [kind, inputFile, outputFile] => do
    let some alter := alterations.lookup kind
      | IO.eprintln s!"unknown kind: {kind}"
        return 2
    writeOutputs alter inputFile outputFile
  | _ => do
    IO.eprintln "usage: <kind> <input-file> <output-file>"
    return 2
