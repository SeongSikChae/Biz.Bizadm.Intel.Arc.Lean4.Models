module

public import Numeric.ModelAllowed
public import Numeric.Operations

@[expose] public section

theorem «R01-R12» : ∀ input : DirectMLConversion.Input, DirectMLConversion.rel input (DirectMLConversion.model input) :=
  fun input => input.satisfies_model
