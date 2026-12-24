module

public import ArcModel.TensorText
public import F32Add.Definition

@[expose] public section

namespace F32Add

open ArcModel

/-- Reads two operands of the same shape, separated by one space. -/
def parseInput (line : String) : Option Input :=
  match line.splitOn " " with
  | [leftText, rightText] =>
    match TensorText.parseTensor leftText, TensorText.parseTensor rightText with
    | some left, some right =>
      if h : right.shape = left.shape then some ⟨left, right, h⟩ else none
    | _, _ => none
  | _ => none

end F32Add
