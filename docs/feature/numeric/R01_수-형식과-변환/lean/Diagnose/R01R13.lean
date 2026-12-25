import ArcModel.Diagnose
import Numeric.Operations

open ArcModel

def diagnosis : WidthDiagnosis OnnxRuntimeConversion.Input where
  parseInput := CaseInput.ofText
  outputShape input := input.elements.shape
  outputWidth input := input.case.target.storageWidth
  inputBits input position :=
    [showBits input.case.source.storageWidth (input.elements.words.getD position 0)]
  verdict input position output :=
    if (input.allowed position).Accepts output then .pass else .mismatch

def main : List String → IO UInt32 := diagnoseWidthMain diagnosis
