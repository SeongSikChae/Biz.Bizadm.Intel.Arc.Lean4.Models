module

public import Numeric.ModelAllowed
public import Numeric.Operations

@[expose] public section

theorem «R01-R13» : ∀ input : OnnxRuntimeConversion.Input, OnnxRuntimeConversion.rel input (OnnxRuntimeConversion.model input) :=
  fun input => input.satisfies_model
