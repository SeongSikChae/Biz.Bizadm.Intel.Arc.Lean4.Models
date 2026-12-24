module

public import Numeric.ModelAllowed
public import Numeric.Operations

@[expose] public section

theorem «R01-R11» : ∀ input : OneDNNConversion.Input, OneDNNConversion.rel input (OneDNNConversion.model input) :=
  fun input => input.satisfies_model
