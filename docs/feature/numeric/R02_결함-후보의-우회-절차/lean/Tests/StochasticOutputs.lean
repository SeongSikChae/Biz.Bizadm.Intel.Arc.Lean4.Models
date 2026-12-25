module

import ArcModel.Conversion
import ArcModel.Diagnose
import Workaround.Stochastic

/-! `test-stochastic-outputs <kind> <seed> <input-file> <output-file>` writes an output line for
each input line of `check-stochastic`: the results of the programs, except for the elements that
`<kind>` makes different. Standard output gets what `check-stochastic <seed>` then has to print, and
standard error the number of different elements of each result format. -/

open ArcModel Workaround

inductive Kind where
  | right
  | otherNaN
  | down
  | nearest
  | otherSeed
  | constantWord
  | rowPosition
  | saturate
  | infinityFinite
  | nanNumber
  | subnormal
  | zeroSign
  | numberToNaN

def kinds : List (String × Kind) :=
  [("right", .right), ("other-nan", .otherNaN), ("down", .down), ("nearest", .nearest),
   ("other-seed", .otherSeed), ("constant-word", .constantWord), ("row-position", .rowPosition),
   ("saturate", .saturate), ("infinity-finite", .infinityFinite), ("nan-number", .nanNumber),
   ("subnormal", .subnormal), ("zero-sign", .zeroSign), ("number-to-nan", .numberToNaN)]

structure Rounding where
  format : String
  target : FloatFormat
  program : Program

def roundings : List Rounding :=
  [⟨"f16", .binary16, f32ToF16Stochastic⟩, ⟨"bf16", .bfloat16, f32ToBf16Stochastic⟩,
   ⟨"e5m2", .float8E5M2, f32ToE5m2Stochastic⟩, ⟨"e4m3", .float8E4M3, f32ToE4m3Stochastic⟩]

def roundingOfCase (name : String) : Option Rounding :=
  match name.splitOn "-" with
  | ["f32", format, "reorder"] | ["f32", format, "matmul"] =>
    roundings.find? (·.format == format)
  | _ => none

/-- The result for the element at `position`, which counts the elements of the whole tensor. -/
def programResult (rounding : Rounding) (seed : UInt32) (position : Nat) (input : UInt64) :
    Option UInt64 := do
  let some [random] := randomWord.run [seed, position.toUInt32] | none
  let some [result] := rounding.program.run [input.toUInt32, random] | none
  return result.toUInt64

def isSubnormal (format : FloatFormat) (bits : Nat) : Bool :=
  0 < format.magnitudeOf bits && format.magnitudeOf bits < format.minNormalMagnitude

/-- The word to write for one element, whose program result is `result`. `columns` is the size of
the last dimension of the tensor. -/
def writtenWord (kind : Kind) (rounding : Rounding) (seed : UInt32) (columns position : Nat)
    (input result : UInt64) : Option UInt64 :=
  let source := FloatFormat.binary32
  let target := rounding.target
  let signBit : UInt64 := 1 <<< (target.width - 1).toUInt64
  let sign := if source.isNegative input.toNat then signBit else 0
  let largestFinite := sign ||| target.maxFiniteMagnitude.toUInt64
  let inputNaN : Bool := source.IsNaN input.toNat
  let inputInfinite := source.magnitudeOf input.toNat == source.infinityMagnitude
  let magnitude := target.magnitudeOf result.toNat
  let overflows := target.maxFiniteMagnitude < magnitude
  let converted (mode : RoundingMode) : UInt64 :=
    (source.convert target mode .special input.toNat).toUInt64
  match kind with
  | .right => some result
  | .otherNaN => some (if target.IsNaN result.toNat then result ^^^ signBit else result)
  | .down => some (if !inputNaN && !inputInfinite && !overflows then converted .towardZero
      else result)
  | .nearest => some (if inputNaN then result else converted .nearestEven)
  | .otherSeed => programResult rounding (seed + 1) position input
  | .constantWord => programResult rounding seed 0 input
  | .rowPosition => programResult rounding seed (position % columns) input
  | .saturate => some (if !inputNaN && !inputInfinite && overflows then largestFinite else result)
  | .infinityFinite => some (if inputInfinite then largestFinite else result)
  | .nanNumber => some (if inputNaN then 0 else result)
  | .subnormal => some (if isSubnormal source input.toNat || isSubnormal target result.toNat
      then sign else result)
  | .zeroSign => some (if magnitude == 0 then result ^^^ signBit else result)
  | .numberToNaN => some (if target.IsNaN result.toNat then result
      else sign ||| target.nanMagnitude.toUInt64)

/-- Writes the output line of one input line, prints the line that `check-stochastic` has to print
for each element that differs from its program result, and gives the number of those elements. -/
def writeLine (kind : Kind) (seed : UInt32) (output : IO.FS.Handle) (row : Nat)
    (rounding : Rounding) (elements : Tensor UInt64) : IO (Option Nat) := do
  let target := rounding.target
  let columns := elements.shape.getLastD 1
  let mut digits := ""
  let mut different := 0
  for h : position in [0:elements.words.size] do
    let input := elements.words[position]
    let some result := programResult rounding seed position input | return none
    let some word := writtenWord kind rounding seed columns position input result | return none
    digits := digits ++ showBits target.width word
    if word != result && !(target.IsNaN word.toNat && target.IsNaN result.toNat) then
      different := different + 1
      let index := TensorText.showShape (denseIndex elements.shape position)
      let bits := s!"inputs {showBits 32 input} output {showBits target.width word}"
      IO.println s!"mismatch line {row} index {index} {bits}"
  output.putStr s!"{target.width}{TensorText.showShape elements.shape}:{digits}\n"
  return some different

def writeOutputs (kind : Kind) (seed : UInt32) (inputFile outputFile : String) : IO UInt32 := do
  let output ← IO.FS.Handle.mk outputFile .write
  let mut differences : Array (String × Nat) := #[]
  for (line, index) in (← IO.FS.lines inputFile).zipIdx do
    let row := index + 1
    let [name, text] := line.splitOn " "
      | IO.eprintln s!"input line {row} is not a case name and a tensor"; return 2
    let some rounding := roundingOfCase name
      | IO.eprintln s!"input line {row} has an unknown case"; return 2
    let some elements := parseTensorOfWidth 32 text
      | IO.eprintln s!"input line {row} has no readable tensor"; return 2
    let some different ← writeLine kind seed output row rounding elements
      | IO.eprintln s!"input line {row}: a program has no result"; return 2
    differences := differences.push (rounding.format, different)
  let total := differences.foldl (fun sum (_, count) => sum + count) 0
  IO.println s!"mismatchedLines=0 mismatch={total} undecided=0 hidden=0"
  for rounding in roundings do
    let changed := differences.foldl
      (fun sum (format, count) => if format == rounding.format then sum + count else sum) 0
    IO.eprintln s!"{rounding.format} changed={changed}"
  return 0

public def main (args : List String) : IO UInt32 := do
  let usage := "usage: <kind> <seed> <input-file> <output-file>"
  match args with
  | [kindArg, seedArg, inputFile, outputFile] =>
    match kinds.lookup kindArg, (TensorText.parseSize seedArg).filter (· < 2 ^ 32) with
    | some kind, some seed => writeOutputs kind seed.toUInt32 inputFile outputFile
    | _, _ =>
      IO.eprintln usage
      return 2
  | _ =>
    IO.eprintln usage
    return 2
