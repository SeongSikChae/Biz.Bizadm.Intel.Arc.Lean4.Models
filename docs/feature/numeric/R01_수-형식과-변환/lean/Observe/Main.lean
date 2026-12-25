import ArcModel.Diagnose
import Numeric.Cases
import Std.Data.HashMap

open ArcModel

/-! `<requirement> <input-file> <output-file> <case|line>`: counts, without judging, which results
came out for the elements whose rule allows more than one result or any result. -/

def casesOfRequirement : String → Option (Array Case)
  | "R01-R10" => some Cases.OpenCL.cases
  | "R01-R11" => some Cases.OneDNN.cases
  | "R01-R12" => some Cases.DirectML.cases
  | "R01-R13" => some Cases.OnnxRuntime.cases
  | "R01-R14" => some Cases.Vulkan.cases
  | "R01-R15" => some Cases.OpenVINO.cases
  | "R01-R16" => some Cases.OneDNN.stochasticCases
  | "R01-R17" => some Cases.OneDNN.fpmathCases
  | _ => none

def allowsSeveral (allowed : Allowed) : Bool :=
  allowed.anything || allowed.nan.isSome ||
    match allowed.bits with
    | [] => false
    | first :: others => others.any (· != first)

/-- What an output is. The first kind that fits, in this order, is the one counted. -/
inductive Kind where
  | same
  | narrowed (formats : List FloatName)
  | down
  | away
  | zero
  | nan (output : UInt64)
  | rangeEnd
  | lowBits
  | other (output : UInt64)

def formatText : FloatName → String
  | .binary16 => "f16"
  | .bfloat16 => "bf16"
  | .tensorFloat32 => "tf32"
  | .float8E5M2 => "e5m2"
  | .float8E4M3 => "e4m3"
  | .binary32 => "f32"
  | .binary64 => "f64"

def Kind.rank : Kind → Nat
  | .same => 0
  | .narrowed _ => 1
  | .down => 2
  | .away => 3
  | .zero => 4
  | .nan _ => 5
  | .rangeEnd => 6
  | .lowBits => 7
  | .other _ => 8

def Kind.label (width : Nat) : Kind → String
  | .same => "same"
  | .narrowed formats => "narrowed-" ++ "+".intercalate (formats.map formatText)
  | .down => "down"
  | .away => "away"
  | .zero => "zero"
  | .nan output => "nan:" ++ showBits width output
  | .rangeEnd => "range-end"
  | .lowBits => "low-bits"
  | .other output => "other:" ++ showBits width output

/-- The patterns of the target that hold the two neighbours of a finite exact value in the format it
is rounded to, toward zero first. A neighbour that the target cannot hold is left out. -/
def neighbourPatterns (case : Case) (negative : Bool) (mantissa : Nat) (exponent : Int) :
    Option Nat × Option Nat :=
  match case.target with
  | .float target =>
    let rounded := case.rule.through.getD target
    let negative := negative && !(case.rule.addsZero && mantissa == 0)
    let held (mode : RoundingMode) : Option Nat :=
      let bits := rounded.format.roundBits mode .special negative mantissa exponent
      let inTarget :=
        if rounded = target then bits
        else rounded.format.convert target.format .nearestEven .special bits
      if target.format.IsNaN inTarget then none else some inTarget
    (held .towardZero, held (FloatFormat.awayFromZero negative))
  | .integer signed width =>
    let held (mode : RoundingMode) : Option Nat :=
      let value := roundToInteger mode negative mantissa exponent
      if IsInRange signed width value then some (integerBits width value) else none
    (held .towardZero, held (FloatFormat.awayFromZero negative))
  | .boolean => (none, none)

/-- The listed narrower formats in which the value, rounded to nearest even, is the output. -/
def narrowingsGiving (case : Case) (negative : Bool) (mantissa : Nat) (exponent : Int)
    (output : Nat) : List FloatName :=
  match case.target with
  | .float target =>
    case.rule.narrowings.filter fun narrow =>
      let bits := narrow.format.roundBits .nearestEven .special negative mantissa exponent
      narrow.format.convert target.format .nearestEven .special bits == output
  | .integer _ _ | .boolean => []

def isZeroPattern : NumberType → Nat → Bool
  | .float name, bits => name.format.magnitudeOf bits == 0
  | .integer _ _, bits => bits == 0
  | .boolean, bits => bits == 0

def isRangeEnd : NumberType → Nat → Bool
  | .integer signed width, bits =>
    bits == integerBits width (integerMin signed width) ||
      bits == integerBits width (integerMax signed width)
  | .float _, _ => false
  | .boolean, _ => false

/-- Whether the output is the lowest bits of one of the integers next to the value. -/
def isLowBits (target : NumberType) (negative : Bool) (mantissa : Nat) (exponent : Int)
    (output : Nat) : Bool :=
  match target with
  | .integer _ width =>
    [RoundingMode.towardZero, FloatFormat.awayFromZero negative].any fun mode =>
      integerBits width (roundToInteger mode negative mantissa exponent) == output
  | .float _ => false
  | .boolean => false

def kindOf (case : Case) (input : Nat) (output : UInt64) : Kind :=
  let bits := output.toNat
  let reading := case.source.read input
  let narrowed := match reading with
    | .number negative mantissa exponent =>
      narrowingsGiving case negative mantissa exponent bits
    | .nan | .infinity _ => []
  let neighbours := match reading with
    | .number negative mantissa exponent => neighbourPatterns case negative mantissa exponent
    | .nan | .infinity _ => (none, none)
  let isNaN := match case.target with
    | .float name => decide (name.format.IsNaN bits)
    | .integer _ _ | .boolean => false
  let lowBits := match reading with
    | .number negative mantissa exponent =>
      isLowBits case.target negative mantissa exponent bits
    | .nan | .infinity _ => false
  if case.source = case.target ∧ bits = input then .same
  else if !narrowed.isEmpty then .narrowed narrowed
  else if neighbours.1 = some bits then .down
  else if neighbours.2 = some bits then .away
  else if isZeroPattern case.target bits then .zero
  else if isNaN then .nan output
  else if isRangeEnd case.target bits then .rangeEnd
  else if lowBits then .lowBits
  else .other output

/-- How many elements gave each result of the four rounding directions. -/
structure Directions where
  elements : Nat := 0
  nearestEven : Nat := 0
  towardZero : Nat := 0
  towardPositive : Nat := 0
  towardNegative : Nat := 0

/-- Counts an element of a conversion between two formats whose finite value the target cannot hold
and whose magnitude lies below the largest finite number of the target. -/
def Directions.add (directions : Directions) (case : Case) (input output : Nat) : Directions :=
  match case.source, case.target with
  | .float source, .float target =>
    if source = target then directions
    else match source.format.read input with
      | .nan | .infinity _ => directions
      | .number negative mantissa exponent =>
        let format := target.format
        let inexact :=
          format.roundBits .towardZero .special negative mantissa exponent
            != format.roundBits (FloatFormat.awayFromZero negative) .special negative mantissa
              exponent
        if inexact ∧
            format.roundMagnitude .down mantissa exponent < format.maxFiniteMagnitude then
          let gives (mode : RoundingMode) : Nat :=
            if source.format.convert format mode .special input = output then 1 else 0
          { elements := directions.elements + 1
            nearestEven := directions.nearestEven + gives .nearestEven
            towardZero := directions.towardZero + gives .towardZero
            towardPositive := directions.towardPositive + gives .towardPositive
            towardNegative := directions.towardNegative + gives .towardNegative }
        else directions
  | _, _ => directions

structure Tally where
  rank : Nat
  count : Nat := 0
  examples : List String := []

structure ResultGroup where
  name : String
  elements : Nat := 0
  multi : Nat := 0
  tallies : Std.HashMap String Tally := {}
  directions : Directions := {}

def exampleLimit : Nat := 3

def ResultGroup.addElement (group : ResultGroup) (case : Case) (input : Nat)
    (output : UInt64) : ResultGroup :=
  let group := { group with elements := group.elements + 1 }
  if !allowsSeveral (allowedResults case.rule case.source case.target input) then group
  else
    let kind := kindOf case input output
    let outputWidth := case.target.storageWidth
    let addTo (tally : Option Tally) : Option Tally :=
      let tally := tally.getD { rank := kind.rank }
      let examples :=
        if tally.count < exampleLimit then
          tally.examples ++
            [showBits case.source.storageWidth (UInt64.ofNat input) ++ "->" ++
              showBits outputWidth output]
        else tally.examples
      some { tally with count := tally.count + 1, examples }
    { group with
      multi := group.multi + 1
      tallies := group.tallies.alter (kind.label outputWidth) addTo
      directions := group.directions.add case input output.toNat }

def ResultGroup.print (group : ResultGroup) : IO Unit := do
  IO.println s!"group={group.name} elements={group.elements} multi={group.multi}"
  let ordered := group.tallies.toArray.qsort fun (leftLabel, left) (rightLabel, right) =>
    left.rank < right.rank || (left.rank == right.rank && leftLabel < rightLabel)
  for (label, tally) in ordered do
    IO.println s!"{label} count={tally.count} examples={",".intercalate tally.examples}"
  let directions := group.directions
  if directions.elements > 0 then
    IO.println <| s!"directions elements={directions.elements} " ++
      s!"nearestEven={directions.nearestEven} towardZero={directions.towardZero} " ++
      s!"towardPositive={directions.towardPositive} towardNegative={directions.towardNegative}"

/-- A line is readable when both texts are and the output has the width and shape of the case. -/
def readLine (cases : Array Case) (inputLine outputLine : String) :
    Option (CaseInput cases × Tensor UInt64) := do
  let input : CaseInput cases ← CaseInput.ofText inputLine
  let output ← parseTensorOfWidth input.case.target.storageWidth outputLine
  if output.shape = input.elements.shape then some (input, output) else none

def ResultGroup.addLine {cases : Array Case} (group : ResultGroup) (input : CaseInput cases)
    (output : Tensor UInt64) : ResultGroup :=
  (List.range output.words.size).foldl
    (fun group position =>
      group.addElement input.case (input.elements.words.getD position 0).toNat
        (output.words.getD position 0))
    group

/-- Prints one group for each line, or one for each case in the order of first appearance. -/
def observe (cases : Array Case) (inputLines outputLines : Array String) (byCase : Bool) :
    IO UInt32 := do
  let mut groups : Array ResultGroup := #[]
  for ((inputLine, outputLine), row) in (inputLines.zip outputLines).zipIdx do
    let some (input, output) := readLine cases inputLine outputLine
      | IO.eprintln s!"line {row + 1} cannot be read"
        return 2
    let caseName := input.case.name
    if byCase then
      match groups.findIdx? (·.name == caseName) with
      | some index => groups := groups.modify index (·.addLine input output)
      | none => groups := groups.push (({ name := caseName } : ResultGroup).addLine input output)
    else
      let name := s!"{row + 1}/{caseName}/{TensorText.showShape input.elements.shape}"
      (({ name } : ResultGroup).addLine input output).print
  for group in groups do
    group.print
  return 0

def observeFiles (cases : Array Case) (inputFile outputFile : String) (byCase : Bool) :
    IO UInt32 := do
  let inputLines ← IO.FS.lines inputFile
  let outputLines ← IO.FS.lines outputFile
  if inputLines.isEmpty then
    IO.eprintln s!"no cases: input file {inputFile} has no lines"
    return 2
  if outputLines.size != inputLines.size then
    IO.eprintln
      s!"line count differs: input has {inputLines.size} lines, output has {outputLines.size} lines"
    return 2
  observe cases inputLines outputLines byCase

def main (args : List String) : IO UInt32 := do
  let usage := "usage: <requirement> <input-file> <output-file> <case|line>"
  match args with
  | [requirement, inputFile, outputFile, grouping] =>
    match casesOfRequirement requirement, grouping == "case" || grouping == "line" with
    | some cases, true =>
      try
        let exitCode ← observeFiles cases inputFile outputFile (grouping == "case")
        (← IO.getStdout).flush
        return exitCode
      catch error =>
        IO.eprintln s!"observe failed: {error}"
        return 2
    | _, _ =>
      IO.eprintln usage
      return 2
  | _ =>
    IO.eprintln usage
    return 2
