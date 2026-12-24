module

public import Numeric.ModelAllowed
public import Numeric.Operations

@[expose] public section

theorem «R01-R10» : ∀ input : OpenCLConversion.Input, OpenCLConversion.rel input (OpenCLConversion.model input) :=
  fun input => input.satisfies_model
