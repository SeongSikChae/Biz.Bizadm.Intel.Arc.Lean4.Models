module

public import Numeric.ModelAllowed
public import Numeric.Operations

@[expose] public section

theorem «R01-R15» : ∀ input : OpenVINOConversion.Input, OpenVINOConversion.rel input (OpenVINOConversion.model input) :=
  fun input => input.satisfies_model
