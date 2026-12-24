import ArcModel.Diagnose
import F32Add.InputLine

open ArcModel

/-- Two NaN results agree whatever their bits. -/
def agrees (judged : Float32) (modelled : UInt32) : Bool :=
  if judged.isNaN then decide (Binary32.IsNaN modelled) else judged.toBits == modelled

/-- Exit codes: 0 every element agrees, 1 some element differs, 2 cannot compare. -/
def compareFile (inFile : String) : IO UInt32 := do
  let lines ← IO.FS.lines inFile
  let mut compared := 0
  let mut different := 0
  let mut firstDifference : Option String := none
  for (line, lineNumber) in lines.zipIdx 1 do
    let some input := F32Add.parseInput line
      | IO.eprintln s!"input line {lineNumber} cannot be parsed"
        return 2
    for position in [0:elementCount input.left.shape] do
      let left := input.left.words.getD position 0
      let right := input.right.words.getD position 0
      let judged := F32Add.judgeSum left right
      let modelled := F32Add.addBits left right
      compared := compared + 1
      if !agrees judged modelled then
        different := different + 1
        if firstDifference.isNone then
          let index := TensorText.showShape (denseIndex input.left.shape position)
          firstDifference := some <|
            s!"first difference at line {lineNumber} index {index} " ++
            s!"inputs {showWord left} {showWord right} " ++
            s!"judged {showWord judged.toBits} model {showWord modelled}"
  if let some difference := firstDifference then
    IO.println difference
  IO.println s!"compared={compared} different={different}"
  if compared == 0 then
    IO.eprintln s!"no elements to compare in {inFile}"
    return 2
  return if different == 0 then 0 else 1

def main : List String → IO UInt32
  | [inFile] =>
    try
      compareFile inFile
    catch error =>
      -- Lean ends with exit 1 on an uncaught exception, which would read as a difference.
      IO.eprintln s!"comparison failed: {error}"
      return 2
  | _ => do
    IO.eprintln "usage: compare-f32-add <input-file>"
    return 2
