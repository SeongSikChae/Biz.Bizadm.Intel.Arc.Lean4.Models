import Tests.ExpectedCases

open ArcModel ExpectedCases

/-! Checks that a file of test inputs holds what the cases of `Tests/ExpectedCases.lean` ask for.
What has to be in the file is worked out here, independently of the input generator. -/

/-- The parts of a format that say where its ties are. -/
structure TieFormat where
  format : FloatFormat
  fractionBits : Nat
  minExponent : Int
  maxFiniteMagnitude : Nat

def TieFormat.of (format : FloatFormat) : TieFormat :=
  { format
    fractionBits := format.fractionBits
    minExponent := format.minExponent
    maxFiniteMagnitude := format.maxFiniteMagnitude }

/-- The magnitude bits of the lower neighbor, when `mantissa * 2 ^ exponent` lies halfway between
two finite numbers of the format. The mantissa has at most 64 bits. -/
def tieBelow (target : TieFormat) (mantissa : Nat) (exponent : Int) : Option Nat :=
  let minNormalExponent := target.minExponent + target.fractionBits
  let binade := max ((mantissa.log2 : Int) + exponent) minNormalExponent
  -- The bit of the mantissa that is worth half a unit in the last place of the format.
  let half := binade - target.fractionBits - 1 - exponent
  if half < 0 ∨ 64 ≤ half then none
  else
    let bit := half.toNat
    if mantissa &&& ((2 <<< bit) - 1) ≠ 1 <<< bit then none
    else
      let below := (binade - minNormalExponent).toNat <<< target.fractionBits +
        mantissa >>> (bit + 1)
      if below < target.maxFiniteMagnitude then some below else none

/-- The exponent of the leading bit of the tie above the given magnitude bits. -/
def tieBinade (format : FloatFormat) (below : Nat) : Int :=
  let (significand, lastPlace) := format.splitMagnitude below
  ((2 * significand + 1).log2 : Int) + lastPlace - 1

/-- The formats that the number of a case is rounded to. -/
def roundingFormats (case : Case) : List FloatName :=
  match case.target with
  | .float name => (case.rule.through.getD name :: case.rule.narrowings).eraseDups
  | .integer _ _ | .boolean => []

/-- A value that has to appear, given as the patterns that stand for it. -/
abbrev Boundary := List Nat

/-- The ends of the integer range among the `binary32` numbers, and the numbers right outside. -/
def floatBoundaries (signed : Bool) (width : Nat) : List Boundary :=
  let format := FloatFormat.binary32
  let pattern (negative : Bool) (magnitude : Nat) :=
    format.roundBits .towardZero .special negative magnitude 0
  let highest := pattern false (integerMax signed width).toNat
  if signed then
    let lowest := pattern true (integerMin signed width).natAbs
    [[lowest], [highest], [lowest + 1], [highest + 1]]
  else [[0, format.withSign true 0], [highest], [format.withSign true 1], [highest + 1]]

/-- The ends of the target range among the source integers, and the integers right outside. -/
def integerBoundaries (sourceSigned : Bool) (sourceWidth : Nat) (signed : Bool) (width : Nat) :
    List Boundary :=
  let sourceMin := integerMin sourceSigned sourceWidth
  let sourceMax := integerMax sourceSigned sourceWidth
  let lowest := max sourceMin (integerMin signed width)
  let highest := min sourceMax (integerMax signed width)
  ([lowest, highest, lowest - 1, highest + 1].filter fun value =>
    sourceMin ≤ value ∧ value ≤ sourceMax).map fun value => [integerBits sourceWidth value]

/-- What the lines of one case have to hold together. -/
structure Needs where
  row : Expected
  /-- The patterns below this number all have to appear, the defect inputs aside. -/
  patternCount : Nat
  tieFormats : List TieFormat
  boundaries : Option (List Boundary)
  /-- The integer range within which a number halfway between two integers has to appear. -/
  halfwayRange : Option (Int × Int)
  /-- One integer that is a tie of one of these formats has to appear. -/
  integerTieFormats : List TieFormat

def needsOf (row : Expected) : Needs :=
  let case := row.case
  let patternCount :=
    match case.source with
    | .boolean => 2
    | .float _ | .integer _ _ =>
      if case.source.storageWidth ≤ 16 then 2 ^ case.source.storageWidth else 0
  let wideInteger : Option (Bool × Nat) :=
    match case.source with
    | .integer signed width => if 32 ≤ width then some (signed, width) else none
    | .float _ | .boolean => none
  let isBinary32 := case.source = .float .binary32
  let boundaries :=
    match case.target with
    | .integer signed width =>
      let all :=
        if isBinary32 then some (floatBoundaries signed width)
        else wideInteger.map fun (sourceSigned, sourceWidth) =>
          integerBoundaries sourceSigned sourceWidth signed width
      all.map (·.filter (·.any (!row.isDefectInput ·)))
    | .float _ | .boolean => none
  { row
    patternCount
    tieFormats :=
      if isBinary32 then
        (((roundingFormats case).map (·.format)).filter
          (·.width < FloatFormat.binary32.width)).map TieFormat.of
      else []
    boundaries
    halfwayRange :=
      match case.target with
      | .integer signed width =>
        if isBinary32 then some (integerMin signed width, integerMax signed width) else none
      | .float _ | .boolean => none
    integerTieFormats :=
      if wideInteger.isSome then (roundingFormats case).map (TieFormat.of ·.format) else [] }

/-- What the lines of one case read so far hold. -/
structure Coverage where
  isSeen : Bool := false
  patterns : ByteArray
  /-- For each rounding format, two entries for each lower neighbor, one for each sign. Their bits
  stand for the pattern below the tie, the tie and the pattern above it. -/
  ties : List (TieFormat × ByteArray)
  boundaries : List (Boundary × Bool)
  hasHalfway : Bool := false
  hasIntegerTie : Bool := false
  shapes : Array Shape := #[]

def emptyBytes (size : Nat) : ByteArray := ⟨Array.replicate size 0⟩

def Needs.start (needs : Needs) : Coverage :=
  { patterns := emptyBytes needs.patternCount
    ties := needs.tieFormats.map fun format => (format, emptyBytes (2 * format.maxFiniteMagnitude))
    boundaries := (needs.boundaries.getD []).map (·, false) }

def markPatterns (marks : ByteArray) (words : Array UInt64) : ByteArray := Id.run do
  let mut marks := marks
  for word in words do
    if word.toNat < marks.size then marks := marks.set! word.toNat 1
  return marks

/-- Marks `flag` for the tie at the `binary32` magnitude `candidate`, if there is one. A tie of a
narrower format has no bit of `lowBits` set, which is checked first. -/
@[inline]
def markTie (target : TieFormat) (lowBits : UInt64) (marks : ByteArray) (sign candidate : UInt64)
    (flag : UInt8) : ByteArray :=
  if candidate &&& lowBits ≠ 0 then marks
  else
    let field := (candidate >>> 23).toNat
    let fraction := (candidate &&& 0x7fffff).toNat
    let mantissa := if field = 0 then fraction else 0x800000 + fraction
    match tieBelow target mantissa (((max field 1 : Nat) : Int) - 150) with
    | none => marks
    | some below =>
      let index := 2 * below + sign.toNat
      marks.set! index (marks.get! index ||| flag)

def markTies (target : TieFormat) (marks : ByteArray) (words : Array UInt64) : ByteArray :=
  let lowBits : UInt64 := (1 <<< (22 - target.fractionBits).toUInt64) - 1
  Id.run do
    let mut marks := marks
    for word in words do
      let sign := word >>> 31
      let magnitude := word &&& 0x7fffffff
      marks := markTie target lowBits marks sign (magnitude + 1) 1
      marks := markTie target lowBits marks sign magnitude 2
      if 0 < magnitude then marks := markTie target lowBits marks sign (magnitude - 1) 4
    return marks

def isHalfwayWithin (lowest highest : Int) (bits : Nat) : Bool :=
  match FloatFormat.binary32.read bits with
  | .number negative mantissa exponent =>
    exponent < 0 && mantissa % 2 ^ (-exponent).toNat == 2 ^ ((-exponent).toNat - 1) &&
      lowest ≤ roundToInteger .towardNegative negative mantissa exponent &&
      roundToInteger .towardPositive negative mantissa exponent ≤ highest
  | .nan | .infinity _ => false

def isIntegerTie (formats : List TieFormat) (source : NumberType) (bits : Nat) : Bool :=
  match source.read bits with
  | .number _ mantissa exponent =>
    formats.any fun format => (tieBelow format mantissa exponent).isSome
  | .nan | .infinity _ => false

def Coverage.add (coverage : Coverage) (needs : Needs) (tensor : Tensor UInt64) : Coverage :=
  let words := tensor.words
  { isSeen := true
    patterns := markPatterns coverage.patterns words
    ties := coverage.ties.map fun (format, marks) => (format, markTies format marks words)
    boundaries := coverage.boundaries.map fun (boundary, isFound) =>
      (boundary, isFound || words.any fun word => boundary.contains word.toNat)
    hasHalfway := coverage.hasHalfway ||
      match needs.halfwayRange with
      | some (lowest, highest) => words.any fun word => isHalfwayWithin lowest highest word.toNat
      | none => false
    hasIntegerTie := coverage.hasIntegerTie ||
      (!needs.integerTieFormats.isEmpty &&
        words.any fun word => isIntegerTie needs.integerTieFormats needs.row.case.source word.toNat)
    shapes :=
      if coverage.shapes.contains tensor.shape then coverage.shapes
      else coverage.shapes.push tensor.shape }

/-- The requirement whose matrices hold only numbers in a narrower range. -/
def fpmathRequirement : String := "R01-R17"

/-- Exponents of the leading bits that a nonzero element of `R01-R17` may have. -/
def fpmathExponents : Int × Int := (-14, 14)

def isOutsideFpmathRange (source : NumberType) (bits : Nat) : Bool :=
  match source.read bits with
  | .number _ mantissa exponent =>
    let binade := (mantissa.log2 : Int) + exponent
    mantissa != 0 && (binade < fpmathExponents.1 || fpmathExponents.2 < binade)
  | .nan | .infinity _ => true

/-- The elements that break an invariant of `C01-E4` or that a known defect is on, and one more for
a matrix without two dimensions. -/
def countViolations (requirement : String) (row : Expected) (tensor : Tensor UInt64) : Nat :=
  let case := row.case
  let isBoolean : Bool := case.source = .boolean
  let isMatrix : Bool := case.shape = .matrix
  let isFpmath := requirement == fpmathRequirement
  let isNotFinite : Nat → Bool :=
    match case.source with
    | .float name =>
      let largest := name.format.maxFiniteMagnitude
      let signBit := 2 ^ (name.format.width - 1)
      fun bits => largest < bits % signBit
    | .integer _ _ | .boolean => fun _ => false
  let elements := tensor.words.foldl
    (fun count word =>
      let bits := word.toNat
      if (isBoolean && 1 < bits) || (isMatrix && isNotFinite bits) ||
          (isFpmath && isOutsideFpmathRange case.source bits) || row.isDefectInput bits then
        count + 1
      else count) 0
  if isMatrix ∧ tensor.shape.length ≠ 2 then elements + 1 else elements

/-- The exponents at which ties of the format have to appear, from the tie between zero and the
smallest subnormal number to the ties below the largest finite number. -/
def requiredBinades (requirement : String) (needs : Needs) (format : FloatFormat) : List Int :=
  let lowest := tieBinade format 0
  let highest := tieBinade format (format.maxFiniteMagnitude - 1)
  let all := (List.range (highest - lowest + 1).toNat).map fun step => lowest + step
  if needs.row.case.shape = .matrix ∧ requirement = fpmathRequirement then
    all.filter fun binade => fpmathExponents.1 ≤ binade ∧ binade ≤ fpmathExponents.2
  else all

/-- What the ties of one format lack, if anything. -/
def missingTies (binades : List Int) (format : FloatFormat) (marks : ByteArray) : List String :=
  Id.run do
    let lowest := tieBinade format 0
    let mut found := Array.replicate
      (tieBinade format (format.maxFiniteMagnitude - 1) - lowest + 1).toNat false
    let mut parities := Array.replicate 2 false
    let mut signs := Array.replicate 2 false
    for below in [0:format.maxFiniteMagnitude] do
      for sign in [0:2] do
        if marks.get! (2 * below + sign) == 7 then
          found := found.set! (tieBinade format below - lowest).toNat true
          parities := parities.set! (below % 2) true
          signs := signs.set! sign true
    let absent := binades.filter fun binade => !found.getD (binade - lowest).toNat false
    let gaps :=
      s!"no tie at {absent.length} of {binades.length} exponents, first {absent.take 8}"
    return (if absent.isEmpty then [] else [gaps]) ++
      (if parities[0]! then [] else ["no tie above an even neighbor"]) ++
      (if parities[1]! then [] else ["no tie above an odd neighbor"]) ++
      (if signs[0]! then [] else ["no positive tie"]) ++
      (if signs[1]! then [] else ["no negative tie"])

/-- Reads an input file one line at a time. `step` gives `none` for a line that it cannot use. -/
def foldLines {State : Type} (path : String) (initial : State)
    (step : State → String → WideTensor → Option State) : IO (Except String State) := do
  let handle ← IO.FS.Handle.mk path .read
  let mut state := initial
  let mut number := 0
  repeat
    let line ← handle.getLine
    if line.isEmpty then break
    number := number + 1
    let text := (line.dropEndWhile fun c => c == '\n' || c == '\r').toString
    let next :=
      match text.splitOn " " with
      | [name, tensor] => (WideTensor.ofText tensor).bind (step state name)
      | _ => none
    match next with
    | some next => state := next
    | none => return .error s!"line {number} of {path} is not an input line"
  return .ok state

structure Inputs where
  coverage : Array Coverage
  unknownNames : List String := []
  violations : Nat := 0

def Inputs.add (requirement : String) (needs : Array Needs) (inputs : Inputs) (name : String)
    (value : WideTensor) : Option Inputs :=
  match needs.findIdx? (·.row.case.name == name) with
  | none =>
    some { inputs with
      unknownNames :=
        if inputs.unknownNames.contains name then inputs.unknownNames
        else name :: inputs.unknownNames }
  | some index => do
    let need ← needs[index]?
    if value.width ≠ need.row.case.source.storageWidth then none
    else
      some { inputs with
        coverage := inputs.coverage.modify index (·.add need value.tensor)
        violations := inputs.violations + countViolations requirement need.row value.tensor }

/-- The shapes of a matrix on which `D01_08` saw `bf16` and `any` lower the inputs. -/
def loweringShapes : List Shape :=
  [[32, 32], [128, 32], [512, 32], [2048, 32], [8192, 32], [512, 512], [1024, 256]]

/-- Writes the line `<kind> <counts> missing=<count>` and, to standard error, what is missing. -/
def reportMissing (kind counts : String) (missing : List String) : IO Bool := do
  IO.println s!"{kind} {counts} missing={missing.length}"
  for item in missing do
    IO.eprintln s!"missing {kind} {item}"
  return missing.isEmpty

def checkInputs (requirement : String) (rows : List Expected) (path : String) : IO UInt32 := do
  let needs := (rows.filter (·.case.knownDefect ≠ .everyInput)).toArray.map needsOf
  let initial : Inputs := { coverage := needs.map (·.start) }
  match ← foldLines path initial (Inputs.add requirement needs) with
  | .error reason =>
    IO.eprintln reason
    return 2
  | .ok inputs =>
    let cases := (needs.zip inputs.coverage).toList
    let nameOf (need : Needs) := need.row.case.name
    let absent := cases.filter (!·.2.isSeen)
    let seen := cases.length - absent.length + inputs.unknownNames.length
    IO.println <| s!"names={seen} expected={cases.length} " ++
      s!"missing={absent.length} extra={inputs.unknownNames.length}"
    for (need, _) in absent do
      IO.eprintln s!"missing name {nameOf need}"
    for name in inputs.unknownNames do
      IO.eprintln s!"extra name {name}"
    let withPatterns := cases.filter (0 < ·.1.patternCount)
    let allBits ← reportMissing "allBits" s!"cases={withPatterns.length}" <|
      withPatterns.filterMap fun (need, coverage) =>
        ((List.range need.patternCount).find? fun bits =>
          coverage.patterns.get! bits == 0 && !need.row.isDefectInput bits).map
          fun bits => s!"{nameOf need}: pattern {String.ofList (Nat.toDigits 16 bits)}"
    let tiePairs := cases.flatMap fun (need, coverage) => coverage.ties.map (need, ·)
    let ties ← reportMissing "ties" s!"pairs={tiePairs.length}" <|
      tiePairs.filterMap fun (need, target, marks) =>
        let format := target.format
        match missingTies (requiredBinades requirement need format) format marks with
        | [] => none
        | lacking =>
          some <| s!"{nameOf need}: format with {format.core.exponentBits} exponent and " ++
            s!"{format.fractionBits} fraction bits: {", ".intercalate lacking}"
    let toInteger := cases.filter (·.1.boundaries.isSome)
    let integerEnds ← reportMissing "integerEnds" s!"cases={toInteger.length}" <|
      toInteger.filterMap fun (need, coverage) =>
        let lacking :=
          (coverage.boundaries.filter (!·.2)).map (fun (boundary, _) =>
            s!"pattern {String.ofList (Nat.toDigits 16 (boundary.headD 0))}") ++
          (if need.halfwayRange.isSome ∧ !coverage.hasHalfway then
            ["a number halfway between two integers"] else [])
        if lacking.isEmpty then none
        else some s!"{nameOf need}: {", ".intercalate lacking}"
    let fromInteger := cases.filter (!·.1.integerTieFormats.isEmpty)
    let integerTies ← reportMissing "integerTies" s!"cases={fromInteger.length}" <|
      (fromInteger.filter (!·.2.hasIntegerTie)).map (nameOf ·.1)
    IO.println s!"constraints violations={inputs.violations}"
    let mut isLowered := true
    if requirement = fpmathRequirement then
      for (need, coverage) in cases do
        let shapes := " ".intercalate (coverage.shapes.toList.map TensorText.showShape)
        IO.println s!"lowering {nameOf need}={shapes}"
        if ["fpmath-bf16", "fpmath-any"].contains (nameOf need) ∧
            !coverage.shapes.any loweringShapes.contains then
          IO.eprintln s!"missing lowering {nameOf need}: no shape on which it lowers the inputs"
          isLowered := false
    let isComplete := absent.isEmpty && inputs.unknownNames.isEmpty && allBits && ties &&
      integerEnds && integerTies && inputs.violations == 0 && isLowered
    return if isComplete then 0 else 1

structure DefectInputs where
  hasElements : Array Bool
  outside : Nat := 0

def DefectInputs.add (rows : Array Expected) (inputs : DefectInputs) (name : String)
    (value : WideTensor) : Option DefectInputs :=
  let words := value.tensor.words
  match rows.findIdx? (·.case.name == name) with
  | none => some { inputs with outside := inputs.outside + words.size }
  | some index => do
    let row ← rows[index]?
    if value.width ≠ row.case.source.storageWidth then none
    else
      some
        { hasElements := inputs.hasElements.modify index (· || !words.isEmpty)
          outside := words.foldl
            (fun count word => if row.isDefectInput word.toNat then count else count + 1)
            inputs.outside }

def checkDefects (rows : List Expected) (path : String) : IO UInt32 := do
  let defects := (rows.filter (·.case.knownDefect ≠ .none)).toArray
  let initial : DefectInputs := { hasElements := defects.map fun _ => false }
  match ← foldLines path initial (DefectInputs.add defects) with
  | .error reason =>
    IO.eprintln reason
    return 2
  | .ok inputs =>
    let absent := (defects.zip inputs.hasElements).filter (!·.2)
    IO.println s!"cases={defects.size} missing={absent.size} outside={inputs.outside}"
    for (row, _) in absent do
      IO.eprintln s!"missing {row.case.name}"
    return if absent.isEmpty ∧ inputs.outside = 0 then 0 else 1

def usage : String := "usage: test-inputs [--defects] <requirement> <input-file>"

def withRows (requirement : String) (check : List Expected → IO UInt32) : IO UInt32 :=
  match paths.lookup requirement with
  | none => do
    IO.eprintln s!"no cases are listed for requirement {requirement}\n{usage}"
    return 2
  | some rows =>
    try
      check rows
    catch e =>
      -- Lean ends with exit 1 on an uncaught exception, which would read as missing inputs.
      IO.eprintln s!"cannot check the file: {e}"
      return 2

def main : List String → IO UInt32
  | ["--defects", requirement, path] => withRows requirement (checkDefects · path)
  | [requirement, path] => withRows requirement (checkInputs requirement · path)
  | _ => do
    IO.eprintln usage
    return 2
