module

public import ArcModel.TensorText
public import ArcModel.Verdict

@[expose] public section

/-! The body of a `diagnose` executable: it judges every output element of one operation and shows
those that do not pass. -/

namespace ArcModel

/-- What differs from one operation to another. A `Nat` argument is the position of an element,
counted from 0. -/
structure Diagnosis (Input Word : Type) where
  parseInput : String → Option Input
  outputShape : Input → Shape
  inputBits : Input → Nat → List String
  verdict : Input → Nat → Word → Verdict

/-- The hexadecimal digits of one word, as they appear in the text of a tensor. -/
def showWord {Word : Type} [HexWord Word] (word : Word) : String :=
  String.fromUTF8! (TensorText.pushHex (HexWord.toUInt64 word) ByteArray.empty (HexWord.digits Word))

def Verdict.label : Verdict → String
  | .pass => "pass"
  | .mismatch => "mismatch"
  | .undecided => "undecided"

/-- Judges each input against the output line of the same number. A line that is not a tensor of the
expected shape is a mismatch as a whole, and its elements are neither judged nor counted. -/
def diagnoseLines {Input Word : Type} [HexWord Word] (diagnosis : Diagnosis Input Word)
    (inputs : Array Input) (outputLines : Array String) (maxReports : Nat) : IO UInt32 := do
  let mut mismatchedLines := 0
  let mut mismatches := 0
  let mut undecided := 0
  for ((input, outputLine), row) in (inputs.zip outputLines).zipIdx do
    let shape := diagnosis.outputShape input
    let parsed : Option (Tensor Word) := TensorText.parseTensor outputLine
    match parsed.filter (·.shape == shape) with
    | none =>
      mismatchedLines := mismatchedLines + 1
      let got := parsed.elim "unreadable" (TensorText.showShape ·.shape)
      IO.println s!"mismatch line {row + 1} expected {TensorText.showShape shape} got {got}"
    | some output =>
      for h : position in [0:output.words.size] do
        let word := output.words[position]
        let verdict := diagnosis.verdict input position word
        if verdict != .pass then
          if mismatches + undecided < maxReports then
            let index := TensorText.showShape (denseIndex shape position)
            let inputBits := " ".intercalate (diagnosis.inputBits input position)
            IO.println
              s!"{verdict.label} line {row + 1} index {index} inputs {inputBits} output {showWord word}"
          if verdict == .mismatch then mismatches := mismatches + 1
          else undecided := undecided + 1
  let hidden := mismatches + undecided - maxReports
  IO.println
    s!"mismatchedLines={mismatchedLines} mismatch={mismatches} undecided={undecided} hidden={hidden}"
  if mismatchedLines > 0 || mismatches > 0 then return 1
  return if undecided > 0 then 2 else 0

/-- Reads both files and judges them. Nothing is judged unless every input line can be read and the
two files have the same number of lines. -/
def diagnoseFiles {Input Word : Type} [HexWord Word] (diagnosis : Diagnosis Input Word)
    (inputFile outputFile : String) (maxReports : Nat) : IO UInt32 := do
  let inputLines ← IO.FS.lines inputFile
  let outputLines ← IO.FS.lines outputFile
  if inputLines.isEmpty then
    IO.eprintln s!"no cases: input file {inputFile} has no lines"
    return 2
  let mut inputs : Array Input := Array.mkEmpty inputLines.size
  for (line, row) in inputLines.zipIdx do
    match diagnosis.parseInput line with
    | some input => inputs := inputs.push input
    | none =>
      IO.eprintln s!"input line {row + 1} cannot be parsed"
      return 2
  if outputLines.size != inputs.size then
    IO.println
      s!"line count differs: input has {inputs.size} lines, output has {outputLines.size} lines"
    return 1
  diagnoseLines diagnosis inputs outputLines maxReports

/-- Entry point of `<input-file> <output-file> <max-reports>`. Exit codes: 0 every element passes,
1 mismatch, 2 cannot judge or only undecided elements do not pass. -/
def diagnoseMain {Input Word : Type} [HexWord Word] (diagnosis : Diagnosis Input Word)
    (args : List String) : IO UInt32 := do
  let usage := "usage: <input-file> <output-file> <max-reports>"
  match args with
  | [inputFile, outputFile, limitArg] =>
    match TensorText.parseSize limitArg with
    | some maxReports =>
      try
        let exitCode ← diagnoseFiles diagnosis inputFile outputFile maxReports
        (← IO.getStdout).flush
        return exitCode
      catch error =>
        -- Lean ends with exit 1 on an uncaught exception, which would read as a mismatch.
        IO.eprintln s!"diagnose failed: {error}"
        return 2
    | none =>
      IO.eprintln usage
      return 2
  | _ =>
    IO.eprintln usage
    return 2

/-- An operation whose lines may differ in the bit width of their elements. Elements are held in
64-bit words. -/
structure WidthDiagnosis (Input : Type) where
  parseInput : String → Option Input
  outputShape : Input → Shape
  outputWidth : Input → Nat
  inputBits : Input → Nat → List String
  verdict : Input → Nat → UInt64 → Verdict

/-- The hexadecimal digits of the lowest `width` bits of a word. -/
def showBits (width : Nat) (word : UInt64) : String :=
  String.fromUTF8! (TensorText.pushHex word ByteArray.empty (width / 4))

def widenTensor {Word : Type} [HexWord Word] (tensor : Tensor Word) : Tensor UInt64 where
  shape := tensor.shape
  words := tensor.words.map HexWord.toUInt64
  size_eq := by simp [tensor.size_eq]

/-- Reads the text of a tensor whose elements have `width` bits. A text of another width is not
readable. -/
def parseTensorOfWidth (width : Nat) (text : String) : Option (Tensor UInt64) :=
  match width with
  | 8 => (TensorText.parseTensor (Word := UInt8) text).map widenTensor
  | 16 => (TensorText.parseTensor (Word := UInt16) text).map widenTensor
  | 32 => (TensorText.parseTensor (Word := UInt32) text).map widenTensor
  | 64 => TensorText.parseTensor (Word := UInt64) text
  | _ => none

/-- `diagnoseLines` for lines of differing widths. -/
def diagnoseWidthLines {Input : Type} (diagnosis : WidthDiagnosis Input)
    (inputs : Array Input) (outputLines : Array String) (maxReports : Nat) : IO UInt32 := do
  let mut mismatchedLines := 0
  let mut mismatches := 0
  let mut undecided := 0
  for ((input, outputLine), row) in (inputs.zip outputLines).zipIdx do
    let shape := diagnosis.outputShape input
    let width := diagnosis.outputWidth input
    let parsed := parseTensorOfWidth width outputLine
    match parsed.filter (·.shape == shape) with
    | none =>
      mismatchedLines := mismatchedLines + 1
      let got := parsed.elim "unreadable" (TensorText.showShape ·.shape)
      IO.println s!"mismatch line {row + 1} expected {TensorText.showShape shape} got {got}"
    | some output =>
      for h : position in [0:output.words.size] do
        let word := output.words[position]
        let verdict := diagnosis.verdict input position word
        if verdict != .pass then
          if mismatches + undecided < maxReports then
            let index := TensorText.showShape (denseIndex shape position)
            let inputBits := " ".intercalate (diagnosis.inputBits input position)
            let outputBits := showBits width word
            IO.println
              s!"{verdict.label} line {row + 1} index {index} inputs {inputBits} output {outputBits}"
          if verdict == .mismatch then mismatches := mismatches + 1
          else undecided := undecided + 1
  let hidden := mismatches + undecided - maxReports
  IO.println
    s!"mismatchedLines={mismatchedLines} mismatch={mismatches} undecided={undecided} hidden={hidden}"
  if mismatchedLines > 0 || mismatches > 0 then return 1
  return if undecided > 0 then 2 else 0

/-- `diagnoseFiles` for lines of differing widths. -/
def diagnoseWidthFiles {Input : Type} (diagnosis : WidthDiagnosis Input)
    (inputFile outputFile : String) (maxReports : Nat) : IO UInt32 := do
  let inputLines ← IO.FS.lines inputFile
  let outputLines ← IO.FS.lines outputFile
  if inputLines.isEmpty then
    IO.eprintln s!"no cases: input file {inputFile} has no lines"
    return 2
  let mut inputs : Array Input := Array.mkEmpty inputLines.size
  for (line, row) in inputLines.zipIdx do
    match diagnosis.parseInput line with
    | some input => inputs := inputs.push input
    | none =>
      IO.eprintln s!"input line {row + 1} cannot be parsed"
      return 2
  if outputLines.size != inputs.size then
    IO.println
      s!"line count differs: input has {inputs.size} lines, output has {outputLines.size} lines"
    return 1
  diagnoseWidthLines diagnosis inputs outputLines maxReports

/-- `diagnoseMain` for lines of differing widths, with the same arguments and exit codes. -/
def diagnoseWidthMain {Input : Type} (diagnosis : WidthDiagnosis Input)
    (args : List String) : IO UInt32 := do
  let usage := "usage: <input-file> <output-file> <max-reports>"
  match args with
  | [inputFile, outputFile, limitArg] =>
    match TensorText.parseSize limitArg with
    | some maxReports =>
      try
        let exitCode ← diagnoseWidthFiles diagnosis inputFile outputFile maxReports
        (← IO.getStdout).flush
        return exitCode
      catch error =>
        -- Lean ends with exit 1 on an uncaught exception, which would read as a mismatch.
        IO.eprintln s!"diagnose failed: {error}"
        return 2
    | none =>
      IO.eprintln usage
      return 2
  | _ =>
    IO.eprintln usage
    return 2

end ArcModel
