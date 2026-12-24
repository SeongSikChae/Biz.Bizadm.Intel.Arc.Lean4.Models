import ArcModel.TensorText
import F32Add.Generator
import F32Add.InputLine
import Conformance.Oracle

open ArcModel

/-- An input line holds the two operands separated by one space; an output line holds the sum. -/
def codec : Conformance.Codec F32Add.Input (Tensor UInt32) where
  showInput input := TensorText.showTensor input.left ++ " " ++ TensorText.showTensor input.right
  parseInput := F32Add.parseInput
  parseOutput := TensorText.parseTensor

def main : List String → IO UInt32 := Conformance.oracleMain codec F32Add.generate F32Add.rel
