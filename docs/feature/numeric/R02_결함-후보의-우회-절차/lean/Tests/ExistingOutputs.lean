module

import ArcModel.Conversion
import ArcModel.Diagnose
import ArcModel.TensorText
import Workaround.Conversions

open ArcModel Workaround

/-! `test-existing-outputs <kind> <input-file> <output-file>` writes an output tensor for each
input line of a conversion case: the results of the conversion's program for `<kind>` `right`, and
otherwise those results with some elements made wrong. It prints how many elements differ from the
program's result. -/

/-- The bits written for one element, from its input bits and the result of the program. -/
abbrev Mutation := (input result : UInt64) → UInt64

structure ConversionCase where
  sourceWidth : Nat
  targetWidth : Nat
  program : Program
  /-- The kinds of output other than `right`. -/
  wrongKinds : List (String × Mutation)

def kindNames : List String :=
  ["right", "defect", "truncate", "tie", "overflow", "zero-sign", "negative", "subnormal",
    "infinity", "nan", "true-byte", "low-bits", "low-word", "upper-end", "out-of-range"]

/-- A program with two inputs takes a 64-bit value, the lower word first. -/
def inputWords (program : Program) (input : UInt64) : List UInt32 :=
  if program.inputCount = 2 then [input.toUInt32, (input >>> 32).toUInt32] else [input.toUInt32]

def outputValue : List UInt32 → Option UInt64
  | [word] => some word.toUInt64
  | [low, high] => some (low.toUInt64 ||| (high.toUInt64 <<< 32))
  | _ => none

def programResult (program : Program) (input : UInt64) : Option UInt64 := do
  outputValue (← program.run (inputWords program input))

def toBf16Case (source : FloatFormat) (program : Program) : ConversionCase :=
  let signBit : UInt64 := 1 <<< (source.width - 1).toUInt64
  let negative (input : UInt64) := input &&& signBit != 0
  let magnitude (input : UInt64) := source.magnitudeOf input.toNat
  let zero (input : UInt64) := magnitude input == 0
  let subnormal (input : UInt64) :=
    0 < magnitude input && magnitude input < source.minNormalMagnitude
  let nan (input : UInt64) := source.IsNaN input.toNat
  let infinite (input : UInt64) := !nan input && magnitude input == source.infinityMagnitude
  let ownKinds : List (String × Mutation) :=
    if source.width == 32 then
      [("defect", fun _ _ => 0),
       ("truncate", fun input result => if nan input then result else input >>> 16),
       ("tie", fun input result => if nan input then result
          else ((input >>> 31) <<< 15) ||| (((input &&& 0x7fffffff) + 0x8000) >>> 16)),
       ("overflow", fun input result =>
          if !nan input && !infinite input && result &&& 0x7fff == 0x7f80
          then (result &&& 0x8000) ||| 0x7f7f else result)]
    else
      -- An `e5m2` infinity or NaN widened as if its exponent field were that of a finite number.
      [("defect", fun input result => if input &&& 0x7c == 0x7c
          then ((input &&& 0x80) <<< 8) ||| (((input &&& 0x7f) <<< 5) + 0x3800) else result)]
  let commonKinds : List (String × Mutation) :=
    [("zero-sign", fun input result => if zero input then result ^^^ 0x8000 else result),
     ("negative", fun input result =>
        if negative input && !zero input && !nan input then result &&& 0x7fff else result),
     ("subnormal", fun input result => if subnormal input then result &&& 0x8000 else result),
     ("infinity", fun input result =>
        if infinite input then (result &&& 0x8000) ||| 0x7f7f else result),
     ("nan", fun input result => if nan input then 0x7f80 else result)]
  { sourceWidth := source.width, targetWidth := 16, program, wrongKinds := ownKinds ++ commonKinds }

def trueByte : String × Mutation := ("true-byte", fun _ result => if result == 0 then 0 else 255)

def floatToBoolCase (source : FloatFormat) (one : UInt64) (program : Program) : ConversionCase :=
  let signBit : UInt64 := 1 <<< (source.width - 1).toUInt64
  let magnitude (input : UInt64) := source.magnitudeOf input.toNat
  { sourceWidth := source.width, targetWidth := 8, program,
    wrongKinds :=
      [("defect", fun input result => if input &&& (signBit - 1) < one then 0 else result),
       ("zero-sign", fun input result => if input == signBit then 1 else result),
       ("subnormal", fun input result =>
          if 0 < magnitude input && magnitude input < source.minNormalMagnitude then 0 else result),
       ("negative", fun input result => if input &&& signBit != 0 then 0 else result),
       ("infinity", fun input result =>
          if magnitude input == source.infinityMagnitude then 0 else result),
       ("nan", fun input result => if source.IsNaN input.toNat then 0 else result),
       trueByte] }

def integerToBoolCase (width : Nat) : ConversionCase :=
  let signBit : UInt64 := 1 <<< (width - 1).toUInt64
  let lowBits : List (String × Mutation) :=
    if width == 8 then []
    else [("low-bits", fun input _ => if input &&& 0xff == 0 then 0 else 1)]
  let lowWord : List (String × Mutation) :=
    if width == 64 then [("low-word", fun input _ => if input &&& 0xffffffff == 0 then 0 else 1)]
    else []
  { sourceWidth := width, targetWidth := 8,
    program := if width == 64 then integer64ToBool else integerToBool,
    wrongKinds :=
      [("defect", fun input result => if input == 1 then result else 0),
       ("negative", fun input result => if input &&& signBit != 0 then 0 else result),
       trueByte] ++ lowBits ++ lowWord }

/-- A conversion between integer types, whose wrong outputs differ from the program's where the
value is out of the range of the target type or negative. -/
def integerToIntegerCase (sourceSigned : Bool) (sourceWidth : Nat) (targetSigned : Bool)
    (targetWidth : Nat) (program : Program) : ConversionCase :=
  let value (input : UInt64) := integerValue sourceSigned sourceWidth input.toNat
  let bits (number : Int) : UInt64 := (integerBits targetWidth number).toUInt64
  let inside (input : UInt64) : Bool := decide (IsInRange targetSigned targetWidth (value input))
  let outOfRangeKinds : List (String × Mutation) :=
    [("defect", fun input result => if inside input then result
        -- The defect of `s8` to `u16` writes all ones for a negative value, not the nearer end, 0.
        else if targetWidth == 16 then 0xffff
        else bits (clamp targetSigned targetWidth (value input))),
     ("upper-end", fun input result =>
        if inside input then result else bits (integerMax targetSigned targetWidth)),
     ("out-of-range", fun input result => if inside input then result else 0)]
  let signedKinds : List (String × Mutation) :=
    if sourceSigned then
      [("negative", fun input result => if value input < 0 then bits (-value input) else result)]
    else []
  { sourceWidth, targetWidth, program, wrongKinds := outOfRangeKinds ++ signedKinds }

/-- Every wrong kind leaves the result of a NaN or an infinity as it is. -/
def f32ToS64Case : ConversionCase :=
  let source := FloatFormat.binary32
  let rounded (mode : RoundingMode) (change : Int → Int) : Mutation := fun input result =>
    match source.read input.toNat with
    | .number negative mantissa exponent =>
      (integerBits 64 (change (roundToInteger mode negative mantissa exponent))).toUInt64
    | _ => result
  { sourceWidth := 32, targetWidth := 64, program := f32ToS64,
    wrongKinds :=
      [("defect", fun input result =>
          match source.read input.toNat with
          | .number .. =>
            let low := result &&& 0xffffffff
            if low < 0x80000000 then low else low ||| 0xffffffff00000000
          | _ => result),
       ("tie", rounded .nearestEven id),
       ("truncate", rounded .towardNegative id),
       ("negative", rounded .towardZero fun number => number.natAbs),
       ("subnormal", fun input result =>
          if 0 < source.magnitudeOf input.toNat &&
              source.magnitudeOf input.toNat < source.minNormalMagnitude
          then 1 else result),
       ("out-of-range", rounded .towardZero (clamp true 32))] }

/-- Whether an integer type is signed, and its width. -/
def integerType (name : String) : Option (Bool × Nat) :=
  [("s8", true, 8), ("s16", true, 16), ("s32", true, 32), ("s64", true, 64),
    ("u8", false, 8), ("u16", false, 16), ("u32", false, 32), ("u64", false, 64)].lookup name

def conversionCase (name : String) : Option ConversionCase :=
  match name.splitOn "-" with
  | ["f32", "bf16"] => some (toBf16Case .binary32 f32ToBf16)
  | ["e5m2", "bf16"] => some (toBf16Case .float8E5M2 e5m2ToBf16)
  | ["f32", "bool"] => some (floatToBoolCase .binary32 0x3f800000 f32ToBool)
  | ["f16", "bool"] => some (floatToBoolCase .binary16 0x3c00 f16ToBool)
  | [source, "bool"] => do
    let (_, width) ← integerType source
    return integerToBoolCase width
  | ["f32", "s64"] => some f32ToS64Case
  | ["s8", "u16"] => some (integerToIntegerCase true 8 false 16 s8ToU16)
  | [source, target] => do
    let (sourceSigned, sourceWidth) ← integerType source
    let (targetSigned, targetWidth) ← integerType target
    guard (targetWidth == 8 && source != target)
    return integerToIntegerCase sourceSigned sourceWidth targetSigned targetWidth
      (if sourceWidth == 64 then integer64ToByte else integerToByte)
  | _ => none

/-- The text of the output tensor of one input line, and how many of its elements differ from
the result of the program. Nothing when the line cannot be read, names no case, or names a case
that does not have the kind. -/
def writeLine (kind line : String) : Option (String × Nat) := do
  let [name, text] := line.splitOn " " | none
  let conversion ← conversionCase name
  let mutate ← if kind == "right" then some fun _ result => result
    else conversion.wrongKinds.lookup kind
  let elements ← parseTensorOfWidth conversion.sourceWidth text
  let digitCount := conversion.targetWidth / 4
  let mut digits := ByteArray.emptyWithCapacity (elements.words.size * digitCount)
  let mut changed := 0
  for input in elements.words do
    let result ← programResult conversion.program input
    let written := mutate input result
    digits := TensorText.pushHex written digits digitCount
    if written != result then changed := changed + 1
  return (s!"{conversion.targetWidth}{TensorText.showShape elements.shape}:\
    {String.fromUTF8! digits}", changed)

def writeOutputs (kind inputFile outputFile : String) : IO UInt32 := do
  let lines ← IO.FS.lines inputFile
  let output ← IO.FS.Handle.mk outputFile .write
  let mut changed := 0
  for (line, row) in lines.zipIdx do
    let some (text, changedInLine) := writeLine kind line |
      IO.eprintln s!"input line {row + 1} cannot be converted with kind {kind}"
      return 2
    output.putStr (text ++ "\n")
    changed := changed + changedInLine
  output.flush
  IO.println s!"changed={changed}"
  return 0

public def main : List String → IO UInt32
  | [kind, inputFile, outputFile] => do
    unless kindNames.contains kind do
      IO.eprintln s!"unknown kind {kind}"
      return 2
    try
      writeOutputs kind inputFile outputFile
    catch error =>
      IO.eprintln s!"test-existing-outputs failed: {error}"
      return 2
  | _ => do
    IO.eprintln "usage: test-existing-outputs <kind> <input-file> <output-file>"
    return 2
