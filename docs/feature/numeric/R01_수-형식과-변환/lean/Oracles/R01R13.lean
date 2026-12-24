import Conformance.Oracle
import Numeric.Operations

open ArcModel

/-- An input line holds the name of a case and the elements to convert, separated by one space; an
output line holds the converted elements. -/
def codec : Conformance.Codec OnnxRuntimeConversion.Input WideTensor where
  showInput := CaseInput.toText
  parseInput := CaseInput.ofText
  parseOutput := WideTensor.ofText

def main : List String → IO UInt32 :=
  Conformance.oracleMain codec OnnxRuntimeConversion.generate OnnxRuntimeConversion.rel
