/-
Checks the operation coverage table.

Exit codes: 0 no row is flagged, 1 some row is flagged, 2 the rows could not be judged.
-/
import Std.Data.HashMap

inductive Status where
  | remaining
  | done
  | unverified
  | excluded
  deriving DecidableEq

def Status.all : List Status := [.remaining, .done, .unverified, .excluded]

def Status.text : Status → String
  | .remaining => "remaining"
  | .done => "done"
  | .unverified => "unverified"
  | .excluded => "excluded"

def Status.parse? (text : String) : Option Status :=
  Status.all.find? (·.text == text)

def headerLine : String :=
  "\t".intercalate
    ["name", "source", "status", "issue", "spec", "theorem", "verification", "exclusion_reason"]

/-- ASCII digits only: `String.toNat?` also takes `_` separators. -/
def isDigits (chars : List Char) : Bool :=
  !chars.isEmpty && chars.all Char.isDigit

def parsePositive? (text : String) : Option Nat :=
  let chars := text.toList
  if isDigits chars then
    let value := chars.foldl (fun total digit => total * 10 + (digit.toNat - '0'.toNat)) 0
    if value = 0 then none else some value
  else
    none

def hasTwoOrMoreDigits (chars : List Char) : Bool :=
  chars.length ≥ 2 && isDigits chars

/-- `Rxx` -/
def isSpecId (id : String) : Bool :=
  match id.toList with
  | 'R' :: number => hasTwoOrMoreDigits number
  | _ => false

/-- `Rxx-Rn` -/
def isTheoremId (id : String) : Bool :=
  match id.splitOn "-R" with
  | [specId, item] => isSpecId specId && (parsePositive? item).isSome
  | _ => false

/-- `Vxx_yy` -/
def isReportId (id : String) : Bool :=
  match id.splitOn "_" with
  | [first, second] =>
    match first.toList with
    | 'V' :: number => hasTwoOrMoreDigits number && hasTwoOrMoreDigits second.toList
    | _ => false
  | _ => false

/-- `<area>/<id>` with a non-empty area that holds no `/`. -/
def isAreaReference (isId : String → Bool) (text : String) : Bool :=
  match text.splitOn "/" with
  | [area, id] => !area.isEmpty && isId id
  | _ => false

/-- The reasons a row of eight cells breaks the constraints on its own cells. -/
def cellProblems (name source status issue specRef theoremRef reportRef reason : String) :
    List String :=
  let parsed := Status.parse? status
  let statusProblems :=
    match parsed with
    | none => ["unknown status"]
    | some .excluded =>
      (if issue.isEmpty then [] else ["excluded row has an issue"]) ++
      (if reason.isEmpty then ["excluded row has no exclusion_reason"] else [])
    | some _ =>
      (if (parsePositive? issue).isSome then [] else ["issue is not a positive number"]) ++
      (if reason.isEmpty then [] else ["exclusion_reason on a row that is not excluded"])
  let judged := parsed == some .done || parsed == some .unverified
  (if name.isEmpty then ["name is empty"] else []) ++
  (if source.isEmpty then ["source is empty"] else []) ++
  statusProblems ++
  (if judged && specRef.isEmpty then ["spec is empty"] else []) ++
  (if parsed == some .done && theoremRef.isEmpty then ["theorem is empty"] else []) ++
  (if judged && reportRef.isEmpty then ["verification is empty"] else []) ++
  (if specRef.isEmpty || isAreaReference isSpecId specRef then []
    else ["spec is not <area>/Rxx"]) ++
  (if theoremRef.isEmpty || isAreaReference isTheoremId theoremRef then []
    else ["theorem is not <area>/Rxx-Rn"]) ++
  (if reportRef.isEmpty || isAreaReference isReportId reportRef then []
    else ["verification is not <area>/Vxx_yy"])

structure Row where
  lineNumber : Nat
  cells : List String

def Row.name (row : Row) : String := row.cells[0]?.getD ""

def Row.source (row : Row) : String := row.cells[1]?.getD ""

def Row.key (row : Row) : String × String := (row.name, row.source)

/-- The status and issue of a row that the totals count. -/
structure Tally where
  status : Status
  issue : Option Nat

/-- `none` when the columns cannot be trusted or the status is not one of the four. -/
def Row.tally? (row : Row) : Option Tally :=
  match row.cells with
  | [_, _, status, issue, _, _, _, _] =>
    (Status.parse? status).map fun parsed => ⟨parsed, parsePositive? issue⟩
  | _ => none

def Row.problems (keyCounts : Std.HashMap (String × String) Nat) (checkedIssue : Option Nat)
    (row : Row) : List String :=
  let ownProblems :=
    match row.cells with
    | [name, source, status, issue, specRef, theoremRef, reportRef, reason] =>
      cellProblems name source status issue specRef theoremRef reportRef reason
    | cells => [s!"{cells.length} columns instead of 8"]
  let duplicateProblems :=
    if keyCounts.getD row.key 0 > 1 then ["name and source appear in more than one row"] else []
  let openProblems :=
    match checkedIssue, row.tally? with
    | some number, some ⟨.remaining, some owner⟩ =>
      if owner = number then [s!"remaining row of issue {number}"] else []
    | _, _ => []
  ownProblems ++ duplicateProblems ++ openProblems

def countLines (label : String) (tallies : List Tally) : List String :=
  Status.all.map fun status =>
    s!"{label} {status.text} {(tallies.filter (·.status == status)).length}"

structure Report where
  flaggedLines : List String
  countLines : List String

def judge (checkedIssue : Option Nat) (rows : List Row) : Report :=
  let keyCounts : Std.HashMap (String × String) Nat :=
    rows.foldl (fun counts row => counts.insert row.key (counts.getD row.key 0 + 1)) ∅
  let flaggedLines := rows.filterMap fun row =>
    match row.problems keyCounts checkedIssue with
    | [] => none
    | problems => some s!"{row.lineNumber}\t{row.name}\t{row.source}\t{"; ".intercalate problems}"
  let tallies := rows.filterMap Row.tally?
  let issueLines :=
    match checkedIssue with
    | none => []
    | some number => countLines "issue" (tallies.filter (·.issue == some number))
  ⟨flaggedLines, countLines "total" tallies ++ issueLines⟩

def dropCarriageReturn (line : String) : String :=
  if line.endsWith "\r" then (line.dropEnd 1).copy else line

/-- Splits at LF or CRLF. The line end of the last line closes it and starts no further line. -/
def splitLines (content : String) : List String :=
  match (content.splitOn "\n").reverse with
  | [] => []
  | last :: terminated =>
    let closed := terminated.reverse.map dropCarriageReturn
    if last.isEmpty then closed else closed ++ [last]

def parseRows (content : String) : Except String (List Row) :=
  match splitLines content with
  | [] => .error "the table is empty"
  | header :: lines =>
    if header != headerLine then
      .error "the first line is not the table header"
    else if lines.isEmpty then
      .error "the table has no rows"
    else
      .ok (lines.mapIdx fun index line => ⟨index + 2, line.splitOn "\t"⟩)

structure Request where
  tableFile : System.FilePath
  issue : Option Nat

def usageText : String := "usage: check-coverage <table-file> [issue]"

def parseArguments : List String → Except String Request
  | [tableFile] => .ok ⟨tableFile, none⟩
  | [tableFile, issue] =>
    match parsePositive? issue with
    | some number => .ok ⟨tableFile, some number⟩
    | none => .error s!"the issue argument is not a positive number\n{usageText}"
  | _ => .error usageText

def refuse (message : String) : IO UInt32 := do
  IO.println message
  return 2

def check (request : Request) : IO UInt32 := do
  match parseRows (← IO.FS.readFile request.tableFile) with
  | .error message => refuse message
  | .ok rows =>
    let report := judge request.issue rows
    report.flaggedLines.forM IO.println
    report.countLines.forM IO.println
    return if report.flaggedLines.isEmpty then 0 else 1

def main (arguments : List String) : IO UInt32 := do
  match parseArguments arguments with
  | .error message => refuse message
  | .ok request =>
    try
      check request
    catch error =>
      -- Lean ends with exit 1 on an uncaught exception, which would read as a flagged row.
      refuse s!"check failed: {error}"
