namespace Conformance

/-- How an oracle executable turns inputs into lines and lines back into values. -/
structure Codec (I O : Type) where
  showInput : I → String
  parseInput : String → Option I
  parseOutput : String → Option O

/-- One step of a 64-bit linear congruential sequence; every case of `gen` gets its own seed from it.
The constants differ from the common 6364136223846793005 / 1442695040888963407 pair so that a
generator using that pair does not replay the next case's seed stream. -/
def nextSeed (s : Nat) : Nat := (s * 2862933555777941757 + 3037000493) % 2 ^ 64

def usageText : String :=
  "usage:\n  gen <seed> <count> <max-size>\n  check <input-file> <output-file>"

/-- Digits only, so that signs and separators are not accepted as numbers. -/
def parseNatArg (s : String) : Option Nat :=
  if s.isEmpty || !s.all Char.isDigit then none else s.toNat?

def usageFailure : IO UInt32 := do
  IO.eprintln usageText
  return 2

def runGen {I O : Type} (codec : Codec I O) (gen : Nat → Nat → I)
    (seed count size : Nat) : IO UInt32 := do
  let stdout ← IO.getStdout
  let mut caseSeed := seed
  for _ in [0:count] do
    caseSeed := nextSeed caseSeed
    stdout.putStr (codec.showInput (gen caseSeed size) ++ "\n")
  stdout.flush
  return 0

def runCheck {I O : Type} (codec : Codec I O) (R : I → O → Prop)
    [∀ i o, Decidable (R i o)] (inFile outFile : String) : IO UInt32 := do
  let inLines ← IO.FS.lines inFile
  let outLines ← IO.FS.lines outFile
  if inLines.isEmpty then
    IO.eprintln s!"no cases: input file {inFile} has no lines"
    return 2
  let mut inputs : Array I := Array.mkEmpty inLines.size
  for (line, idx) in inLines.zipIdx do
    match codec.parseInput line with
    | some x => inputs := inputs.push x
    | none =>
      IO.eprintln s!"input line {idx + 1} cannot be parsed: {line}"
      return 2
  if outLines.size != inputs.size then
    IO.println s!"line count differs: input has {inputs.size} lines, output has {outLines.size} lines"
    return 1
  let mut mismatches := 0
  for (x, idx) in inputs.zipIdx do
    let outLine := outLines[idx]!
    let ok :=
      match codec.parseOutput outLine with
      | some o => decide (R x o)
      | none => false
    if !ok then
      mismatches := mismatches + 1
      IO.println s!"mismatch at line {idx + 1}: input=[{inLines[idx]!}] output=[{outLine}]"
  IO.println s!"cases={inputs.size} mismatches={mismatches}"
  return if mismatches == 0 then 0 else 1

/-- Oracle entry point: `gen` writes inputs, `check` judges outputs by `R`.
Exit codes: 0 passed, 1 mismatch, 2 cannot judge. -/
def oracleMain {I O : Type} (codec : Codec I O) (gen : Nat → Nat → I) (R : I → O → Prop)
    [∀ i o, Decidable (R i o)] (args : List String) : IO UInt32 :=
  match args with
  | ["gen", seedArg, countArg, sizeArg] =>
    match parseNatArg seedArg, parseNatArg countArg, parseNatArg sizeArg with
    | some seed, some count, some size => runGen codec gen seed count size
    | _, _, _ => usageFailure
  | ["check", inFile, outFile] =>
    try
      runCheck codec R inFile outFile
    catch e =>
      -- Lean ends with exit 1 on an uncaught exception, which would read as a mismatch.
      IO.eprintln s!"check failed: {e}"
      return 2
  | _ => usageFailure

end Conformance