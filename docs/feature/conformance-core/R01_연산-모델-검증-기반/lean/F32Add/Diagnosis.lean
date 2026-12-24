module

public import ArcModel.Diagnose
public import F32Add.InputLine

@[expose] public section

/-! The `f32` addition of `diagnose`: each output element is judged by `IsAllowed`. -/

namespace F32Add

open ArcModel

def verdict (left right output : UInt32) : ArcModel.Verdict :=
  if IsAllowed left right output then .pass else .mismatch

def diagnosis : ArcModel.Diagnosis F32Add.Input UInt32 where
  parseInput := F32Add.parseInput
  outputShape input := input.left.shape
  inputBits input position :=
    [showWord (input.left.words.getD position 0), showWord (input.right.words.getD position 0)]
  verdict input position output :=
    F32Add.verdict (input.left.words.getD position 0) (input.right.words.getD position 0) output

theorem verdict_eq_pass (left right output : UInt32) :
    verdict left right output = .pass ↔ IsAllowed left right output := by
  unfold verdict
  split <;> simp [*]

theorem rel_iff_all_pass (input : Input) (output : Tensor UInt32) :
    rel input output ↔ output.shape = diagnosis.outputShape input ∧
      ∀ i, i < elementCount (diagnosis.outputShape input) →
        diagnosis.verdict input i (output.words.getD i 0) = .pass := by
  simp only [rel, diagnosis, verdict_eq_pass]

end F32Add
