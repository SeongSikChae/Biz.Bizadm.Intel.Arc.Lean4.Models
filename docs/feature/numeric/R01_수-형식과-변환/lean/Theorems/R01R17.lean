module

public import Numeric.ModelAllowed
public import Numeric.Operations

@[expose] public section

theorem «R01-R17» : ∀ input : FpmathDownConversion.Input, FpmathDownConversion.rel input (FpmathDownConversion.model input) :=
  fun input => input.satisfies_model
