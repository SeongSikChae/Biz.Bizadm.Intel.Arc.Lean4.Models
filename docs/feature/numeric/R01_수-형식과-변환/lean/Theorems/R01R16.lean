module

public import Numeric.ModelAllowed
public import Numeric.Operations

@[expose] public section

theorem «R01-R16» : ∀ input : StochasticRounding.Input, StochasticRounding.rel input (StochasticRounding.model input) :=
  fun input => input.satisfies_model
