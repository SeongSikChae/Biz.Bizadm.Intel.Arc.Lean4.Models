import ArcModel.Diagnose

open ArcModel

/-- A test operation: the input itself is allowed, one more cannot be decided, anything else is not
allowed. -/
def sample : Diagnosis (Tensor UInt32) UInt32 where
  parseInput := TensorText.parseTensor
  outputShape input := input.shape
  inputBits input position := [showWord (input.words.getD position 0)]
  verdict input position output :=
    if output == input.words.getD position 0 then .pass
    else if output == input.words.getD position 0 + 1 then .undecided
    else .mismatch

def main : List String → IO UInt32 := diagnoseMain sample
