module

public import ArcModel.Binary32
public import ArcModel.Tensor

@[expose] public section

namespace F32Add

open ArcModel

structure Input where
  left : Tensor UInt32
  right : Tensor UInt32
  shape_eq : right.shape = left.shape

/-- Sum of two `binary32` patterns, rounded to nearest with ties to even and subnormals kept. -/
def addBits (left right : UInt32) : UInt32 :=
  ((Float32.Model.ofBits left).add (Float32.Model.ofBits right)).toBits

/-- The sum used for judging. Compiled code computes it with the processor's addition. -/
def judgeSum (left right : UInt32) : Float32 := Float32.ofBits left + Float32.ofBits right

/-- Every NaN pattern is accepted where the sum is NaN; otherwise the bits must agree. -/
def IsAllowed (left right output : UInt32) : Prop :=
  let sum := judgeSum left right
  if sum.isNaN then Binary32.IsNaN output else output = sum.toBits

instance (left right output : UInt32) : Decidable (IsAllowed left right output) := by
  unfold IsAllowed; infer_instance

def rel (input : Input) (output : Tensor UInt32) : Prop :=
  output.shape = input.left.shape ∧
    ∀ i, i < elementCount input.left.shape →
      IsAllowed (input.left.words.getD i 0) (input.right.words.getD i 0) (output.words.getD i 0)

instance (input : Input) (output : Tensor UInt32) : Decidable (rel input output) := by
  unfold rel; infer_instance

def model (input : Input) : Tensor UInt32 where
  shape := input.left.shape
  words := Array.ofFn (n := elementCount input.left.shape) fun i =>
    addBits (input.left.words.getD i 0) (input.right.words.getD i 0)
  size_eq := by simp

end F32Add
