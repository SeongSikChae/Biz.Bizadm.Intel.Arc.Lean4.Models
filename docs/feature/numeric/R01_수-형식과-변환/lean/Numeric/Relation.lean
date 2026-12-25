module

public import ArcModel.TensorText
public import Numeric.Allowed

@[expose] public section

/-! Conversion cases, and the relation that judges the output of one case. -/

namespace ArcModel

/-- Ranges of inputs on which an implementation is known to break the rule, though some results may
agree with it by chance. They are left out of the generated inputs and judged separately. -/
inductive KnownDefect where
  | none
  | everyInput
  /-- NaNs whose second and third highest fraction bits are both set. -/
  | nanWithTwoHighBits
  /-- NaNs whose fraction, rounded to two bits, becomes zero or carries into the exponent. -/
  | nanRoundedAway
  | infinityAndNaN
  /-- Integers that the target cannot hold. -/
  | integerOutOfRange
  /-- Inputs other than zero and the numbers from 1 up to 2. -/
  | neitherZeroNorOne
  /-- Numbers whose integer part fits in a signed 64-bit integer but not in a signed 32-bit one. -/
  | integerBeyondSigned32

namespace KnownDefect

def number : KnownDefect → Nat
  | .none => 0
  | .everyInput => 1
  | .nanWithTwoHighBits => 2
  | .nanRoundedAway => 3
  | .infinityAndNaN => 4
  | .integerOutOfRange => 5
  | .neitherZeroNorOne => 6
  | .integerBeyondSigned32 => 7

instance : DecidableEq KnownDefect := fun left right =>
  decidable_of_iff (left.number = right.number) (by
    cases left <;> cases right <;> simp [KnownDefect.number])

def Covers (defect : KnownDefect) (source target : NumberType) (bits : Nat) : Prop :=
  let ofFloat (covers : FloatFormat → Prop) : Prop :=
    match source with
    | .float name => covers name.format
    | .integer _ _ => False
    | .boolean => False
  let fraction (format : FloatFormat) := bits % 2 ^ format.fractionBits
  match defect with
  | .none => False
  | .everyInput => True
  | .nanWithTwoHighBits => ofFloat fun format =>
    format.IsNaN bits ∧ fraction format / 2 ^ (format.fractionBits - 3) % 4 = 3
  | .nanRoundedAway => ofFloat fun format =>
    let kept := roundShift .nearestEven (fraction format) (format.fractionBits - 2)
    format.IsNaN bits ∧ (kept = 0 ∨ kept = 4)
  | .infinityAndNaN => ofFloat fun format => format.infinityMagnitude ≤ format.magnitudeOf bits
  | .integerOutOfRange =>
    match source with
    | .float _ => False
    | .integer signed width =>
      match target with
      | .float _ => False
      | .integer targetSigned targetWidth =>
        ¬IsInRange targetSigned targetWidth (integerValue signed width bits)
      | .boolean => False
    | .boolean => False
  | .neitherZeroNorOne =>
    match source.read bits with
    | .nan => True
    | .infinity _ => True
    | .number negative mantissa exponent =>
      mantissa ≠ 0 ∧ roundToInteger .towardZero negative mantissa exponent ≠ 1
  | .integerBeyondSigned32 =>
    match source.read bits with
    | .nan => False
    | .infinity _ => False
    | .number negative mantissa exponent =>
      let value := roundToInteger .towardZero negative mantissa exponent
      ¬IsInRange true 32 value ∧ IsInRange true 64 value

instance (defect : KnownDefect) (source target : NumberType) (bits : Nat) :
    Decidable (defect.Covers source target bits) := by
  unfold Covers; cases defect <;> dsimp only <;> repeat' split
  all_goals infer_instance

end KnownDefect

inductive InputShape where
  | vector
  /-- Finite numbers in rows, multiplied by an identity matrix on the device. -/
  | matrix

def InputShape.number : InputShape → Nat
  | .vector => 0
  | .matrix => 1

instance : DecidableEq InputShape := fun left right =>
  decidable_of_iff (left.number = right.number) (by
    cases left <;> cases right <;> simp [InputShape.number])

structure Case where
  name : String
  source : NumberType
  target : NumberType
  rule : Rule
  shape : InputShape := .vector
  knownDefect : KnownDefect := .none

/-- Bits in memory of one element. -/
def NumberType.storageWidth : NumberType → Nat
  | .float name => if name = .tensorFloat32 then 32 else name.format.width
  | .integer _ width => width
  | .boolean => 8

def Tensor.map {Word Other : Type} (f : Word → Other) (tensor : Tensor Word) : Tensor Other where
  shape := tensor.shape
  words := tensor.words.map f
  size_eq := by simp [tensor.size_eq]

/-- A tensor whose elements have the given number of bits, each held in a 64-bit word. -/
structure WideTensor where
  width : Nat
  tensor : Tensor UInt64

namespace WideTensor

def toText (value : WideTensor) : String :=
  match value.width with
  | 8 => TensorText.showTensor (value.tensor.map UInt64.toUInt8)
  | 16 => TensorText.showTensor (value.tensor.map UInt64.toUInt16)
  | 32 => TensorText.showTensor (value.tensor.map UInt64.toUInt32)
  | _ => TensorText.showTensor value.tensor

def ofText (text : String) : Option WideTensor :=
  match (text.takeWhile (· ≠ '[')).toString with
  | "8" => (TensorText.parseTensor (Word := UInt8) text).map (⟨8, ·.map UInt8.toUInt64⟩)
  | "16" => (TensorText.parseTensor (Word := UInt16) text).map (⟨16, ·.map UInt16.toUInt64⟩)
  | "32" => (TensorText.parseTensor (Word := UInt32) text).map (⟨32, ·.map UInt32.toUInt64⟩)
  | "64" => (TensorText.parseTensor (Word := UInt64) text).map (⟨64, ·⟩)
  | _ => none

end WideTensor

/-- One line of input: a case of the table and the elements to convert. -/
structure CaseInput (cases : Array Case) where
  index : Fin cases.size
  elements : Tensor UInt64

namespace CaseInput

variable {cases : Array Case}

def case (input : CaseInput cases) : Case := cases[input.index]

def allowed (input : CaseInput cases) (position : Nat) : Allowed :=
  allowedResults input.case.rule input.case.source input.case.target
    (input.elements.words.getD position 0).toNat

def Satisfies (input : CaseInput cases) (output : WideTensor) : Prop :=
  output.width = input.case.target.storageWidth ∧
    output.tensor.shape = input.elements.shape ∧
    ∀ i, i < elementCount input.elements.shape →
      (input.allowed i).Accepts (output.tensor.words.getD i 0)

instance (input : CaseInput cases) (output : WideTensor) : Decidable (input.Satisfies output) := by
  unfold Satisfies; infer_instance

def model (input : CaseInput cases) : WideTensor where
  width := input.case.target.storageWidth
  tensor :=
    { shape := input.elements.shape
      words := Array.ofFn (n := elementCount input.elements.shape) fun i =>
        (input.allowed i).choose
      size_eq := by simp }

def toText (input : CaseInput cases) : String :=
  input.case.name ++ " " ++
    WideTensor.toText { width := input.case.source.storageWidth, tensor := input.elements }

def ofText (line : String) : Option (CaseInput cases) :=
  match line.splitOn " " with
  | [name, text] => do
    let index ← (List.finRange cases.size).find? (cases[·].name == name)
    let value ← WideTensor.ofText text
    if value.width = cases[index].source.storageWidth then some ⟨index, value.tensor⟩ else none
  | _ => none

end CaseInput

end ArcModel
