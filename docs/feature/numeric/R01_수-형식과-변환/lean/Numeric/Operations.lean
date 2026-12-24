module

public import Numeric.Cases
public import Numeric.Generator

@[expose] public section

/-! For each judged operation: its inputs, the relation of allowed outputs and the model. -/

namespace OpenCLConversion

open ArcModel

def cases : Array Case := Cases.OpenCL.cases

abbrev Input := CaseInput cases

def rel (input : Input) (output : WideTensor) : Prop := input.Satisfies output

instance (input : Input) (output : WideTensor) : Decidable (rel input output) := by
  unfold rel; infer_instance

def model (input : Input) : WideTensor := input.model

def generate : Nat → Nat → Input := Generator.generate cases ⟨0, by decide +kernel⟩

end OpenCLConversion

namespace OneDNNConversion

open ArcModel

def cases : Array Case := Cases.OneDNN.cases

abbrev Input := CaseInput cases

def rel (input : Input) (output : WideTensor) : Prop := input.Satisfies output

instance (input : Input) (output : WideTensor) : Decidable (rel input output) := by
  unfold rel; infer_instance

def model (input : Input) : WideTensor := input.model

def generate : Nat → Nat → Input := Generator.generate cases ⟨0, by decide +kernel⟩

end OneDNNConversion

namespace DirectMLConversion

open ArcModel

def cases : Array Case := Cases.DirectML.cases

abbrev Input := CaseInput cases

def rel (input : Input) (output : WideTensor) : Prop := input.Satisfies output

instance (input : Input) (output : WideTensor) : Decidable (rel input output) := by
  unfold rel; infer_instance

def model (input : Input) : WideTensor := input.model

def generate : Nat → Nat → Input := Generator.generate cases ⟨0, by decide +kernel⟩

end DirectMLConversion

namespace OnnxRuntimeConversion

open ArcModel

def cases : Array Case := Cases.OnnxRuntime.cases

abbrev Input := CaseInput cases

def rel (input : Input) (output : WideTensor) : Prop := input.Satisfies output

instance (input : Input) (output : WideTensor) : Decidable (rel input output) := by
  unfold rel; infer_instance

def model (input : Input) : WideTensor := input.model

def generate : Nat → Nat → Input := Generator.generate cases ⟨0, by decide +kernel⟩

end OnnxRuntimeConversion

namespace VulkanConversion

open ArcModel

def cases : Array Case := Cases.Vulkan.cases

abbrev Input := CaseInput cases

def rel (input : Input) (output : WideTensor) : Prop := input.Satisfies output

instance (input : Input) (output : WideTensor) : Decidable (rel input output) := by
  unfold rel; infer_instance

def model (input : Input) : WideTensor := input.model

def generate : Nat → Nat → Input := Generator.generate cases ⟨0, by decide +kernel⟩

end VulkanConversion

namespace OpenVINOConversion

open ArcModel

def cases : Array Case := Cases.OpenVINO.cases

abbrev Input := CaseInput cases

def rel (input : Input) (output : WideTensor) : Prop := input.Satisfies output

instance (input : Input) (output : WideTensor) : Decidable (rel input output) := by
  unfold rel; infer_instance

def model (input : Input) : WideTensor := input.model

def generate : Nat → Nat → Input := Generator.generate cases ⟨0, by decide +kernel⟩

end OpenVINOConversion

namespace StochasticRounding

open ArcModel

def cases : Array Case := Cases.OneDNN.stochasticCases

abbrev Input := CaseInput cases

def rel (input : Input) (output : WideTensor) : Prop := input.Satisfies output

instance (input : Input) (output : WideTensor) : Decidable (rel input output) := by
  unfold rel; infer_instance

def model (input : Input) : WideTensor := input.model

def generate : Nat → Nat → Input := Generator.generate cases ⟨0, by decide +kernel⟩

end StochasticRounding

namespace FpmathDownConversion

open ArcModel

def cases : Array Case := Cases.OneDNN.fpmathCases

abbrev Input := CaseInput cases

def rel (input : Input) (output : WideTensor) : Prop := input.Satisfies output

instance (input : Input) (output : WideTensor) : Decidable (rel input output) := by
  unfold rel; infer_instance

def model (input : Input) : WideTensor := input.model

def generate : Nat → Nat → Input := Generator.generate cases ⟨0, by decide +kernel⟩

end FpmathDownConversion
