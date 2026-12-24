module

public import Numeric.ModelAllowed
public import Numeric.Operations

@[expose] public section

theorem «R01-R14» : ∀ input : VulkanConversion.Input, VulkanConversion.rel input (VulkanConversion.model input) :=
  fun input => input.satisfies_model
