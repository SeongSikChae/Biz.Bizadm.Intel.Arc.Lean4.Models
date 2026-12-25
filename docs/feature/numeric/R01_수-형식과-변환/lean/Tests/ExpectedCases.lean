import Numeric.Relation

open ArcModel

/-! The conversion cases and known defects of each path, written out from the tables of the contract
`C01-E3` and `C01-E5` without the definitions of `Numeric/Cases.lean`. -/

namespace ExpectedCases

structure Expected where
  case : Case
  /-- The table names no rounding, because nothing is rounded. -/
  anyRounding : Bool := false
  /-- The input patterns of the source that the known defect of the case is on. -/
  isDefectInput : Nat → Bool := fun _ => false

def f32 : String × NumberType := ("f32", .float .binary32)
def f16 : String × NumberType := ("f16", .float .binary16)
def bf16 : String × NumberType := ("bf16", .float .bfloat16)
def e5m2 : String × NumberType := ("e5m2", .float .float8E5M2)
def e4m3 : String × NumberType := ("e4m3", .float .float8E4M3)
def bool : String × NumberType := ("bool", .boolean)
def s8 : String × NumberType := ("s8", .integer true 8)
def u8 : String × NumberType := ("u8", .integer false 8)
def u16 : String × NumberType := ("u16", .integer false 16)
def s32 : String × NumberType := ("s32", .integer true 32)
def s64 : String × NumberType := ("s64", .integer true 64)

def integers : List (String × NumberType) :=
  [s8, u8, ("s16", .integer true 16), u16, s32, ("u32", .integer false 32), s64,
    ("u64", .integer false 64)]

def floats : List (String × NumberType) := [f32, f16]

def expect (source target : String × NumberType) (rule : Rule) (suffix : String := "")
    (shape : InputShape := .vector) (anyRounding : Bool := false) : Expected :=
  { case :=
      { name := source.1 ++ "-" ++ target.1 ++ suffix, source := source.2, target := target.2,
        rule, shape }
    anyRounding }

def named (name : String) (source target : String × NumberType) (rule : Rule)
    (shape : InputShape := .vector) : Expected :=
  { case := { name, source := source.2, target := target.2, rule, shape } }

def differentPairs (sources targets : List (String × NumberType)) :
    List ((String × NumberType) × (String × NumberType)) :=
  sources.flatMap fun source =>
    (targets.filter fun target => target.2 ≠ source.2).map fun target => (source, target)

def roundTo (mode : RoundingMode) : Rule := { rounding := .to mode }

def neighbours : Rule := { rounding := .neighbours }

/-- The rounding of the rows that name none; any other would give the same results. -/
def unrounded : Rule := roundTo .nearestEven

/-- The row and the same row built with `-cl-denorms-are-zero`. -/
def withDaz (row : Expected) (dazRule : Rule) : List Expected :=
  [row, { row with case := { row.case with name := row.case.name ++ "-daz", rule := dazRule } }]

def openCL : List Expected :=
  let halfAndBfloat : List (String × (String × NumberType) × RoundingMode) :=
    [("f32-f16", f16, .nearestEven), ("f32-f16-rte", f16, .nearestEven),
      ("f32-f16-rtz", f16, .towardZero), ("f32-f16-rtp", f16, .towardPositive),
      ("f32-f16-rtn", f16, .towardNegative), ("f32-f16-store", f16, .nearestEven),
      ("f32-f16-store-rtz", f16, .towardZero), ("f32-bf16", bf16, .nearestEven)]
  halfAndBfloat.flatMap (fun (name, target, mode) =>
    withDaz (named name f32 target (roundTo mode))
      { roundTo mode with subnormalOperand := .mayFlush }) ++
  ["f16-f32", "f16-f32-daz", "f16-f32-load", "f16-f32-load-daz"].map
    (named · f16 f32 (roundTo .nearestEven)) ++
  [named "bf16-f32" bf16 f32 (roundTo .nearestEven),
    named "bf16-f32-daz" bf16 f32
      { roundTo .nearestEven with subnormalOperand := .mayFlush, subnormalResult := .mayFlush }] ++
  floats.flatMap (fun type =>
    withDaz (named (type.1 ++ "-add-zero") type type { roundTo .nearestEven with addsZero := true })
      { roundTo .nearestEven with
        addsZero := true, subnormalOperand := .mayFlush, subnormalResult := .mayFlush }) ++
  integers.flatMap (fun integer =>
    [expect f32 integer (roundTo .towardZero),
      expect f32 integer
        { roundTo .towardZero with outOfRange := .saturate, nanIsZero := true } "-sat",
      expect f32 integer
        { roundTo .nearestEven with outOfRange := .saturate, nanIsZero := true } "-sat-rte"]) ++
  integers.flatMap (fun integer => floats.map (expect integer · (roundTo .nearestEven))) ++
  (differentPairs integers integers).flatMap (fun (source, target) =>
    [expect source target { unrounded with outOfRange := .wrapToUnsigned } (anyRounding := true),
      expect source target { unrounded with outOfRange := .saturate } "-sat"
        (anyRounding := true)]) ++
  [f32, f16, s32].map (expect · bool unrounded (anyRounding := true))

def oneDNNTypes : List (String × NumberType) := [f32, f16, bf16, e5m2, e4m3, s32, s8, u8]

/-- Bits `position` of a pattern, counted from the least significant one. -/
def bitAt (bits position : Nat) : Bool := bits / 2 ^ position % 2 == 1

def isNaNPattern (exponentBits fractionBits bits : Nat) : Bool :=
  bits / 2 ^ fractionBits % 2 ^ exponentBits == 2 ^ exponentBits - 1 &&
    bits % 2 ^ fractionBits != 0

/-- The second and third highest fraction bits of a NaN are both set. -/
def isNaNWithTwoHighBits (exponentBits fractionBits bits : Nat) : Bool :=
  isNaNPattern exponentBits fractionBits bits &&
    bitAt bits (fractionBits - 2) && bitAt bits (fractionBits - 3)

/-- The 10 fraction bits of a `binary16` NaN, rounded to two bits with ties to even, give 0 up to
half of the first step, and carry into the exponent from halfway between the third and fourth. -/
def isNaNRoundedAway (bits : Nat) : Bool :=
  isNaNPattern 5 10 bits && (bits % 1024 ≤ 128 || 896 ≤ bits % 1024)

/-- The `e5m2` patterns whose exponent field is all ones. -/
def isE5M2InfinityOrNaN (bits : Nat) : Bool := bits / 4 % 32 == 31

def oneDNNDefect (row : Expected) : Expected :=
  let marked (defect : KnownDefect) (isDefectInput : Nat → Bool) : Expected :=
    { row with case := { row.case with knownDefect := defect }, isDefectInput }
  match row.case.name with
  | "f32-e5m2" => marked .nanWithTwoHighBits (isNaNWithTwoHighBits 8 23)
  | "bf16-e5m2" => marked .nanWithTwoHighBits (isNaNWithTwoHighBits 8 7)
  | "f16-e5m2" => marked .nanRoundedAway isNaNRoundedAway
  | "e5m2-bf16" => marked .infinityAndNaN isE5M2InfinityOrNaN
  | _ => row

def oneDNN : List Expected :=
  (differentPairs oneDNNTypes oneDNNTypes).map (fun (source, target) =>
    oneDNNDefect (expect source target
      { neighbours with outOfRange := .saturate, overflowIsSpecial := true })) ++
  [(f32, f16), (f32, bf16), (f16, f32), (bf16, f32)].map (fun (source, target) =>
    expect source target (roundTo .nearestEven) "-graph") ++
  [expect s64 s64 unrounded (anyRounding := true)]

def directML : List Expected :=
  (differentPairs (floats ++ integers) (floats ++ integers)).map fun (source, target) =>
    expect source target neighbours

/-- A number other than zero and outside 1 up to 2, for a positive number given by the patterns of
one and two. -/
def isNeitherZeroNorOne (width one two bits : Nat) : Bool :=
  bits % 2 ^ (width - 1) != 0 && !(one ≤ bits && bits < two)

def patternValue (type : NumberType) (bits : Nat) : Int :=
  match type with
  | .integer true width =>
    if bitAt bits (width - 1) then (bits : Int) - 2 ^ width else bits
  | _ => bits

def isOutOfRange (source target : NumberType) (bits : Nat) : Bool :=
  let value := patternValue source bits
  match target with
  | .integer true width => value < -2 ^ (width - 1) || 2 ^ (width - 1) - 1 < value
  | .integer false width => value < 0 || 2 ^ width - 1 < value
  | _ => false

/-- The inputs other than zero and 1 up to 2, on which a conversion to a Boolean is defective. -/
def booleanDefectInputs : NumberType → Nat → Bool
  | .float .binary32 => isNeitherZeroNorOne 32 0x3f800000 0x40000000
  | .float .binary16 => isNeitherZeroNorOne 16 0x3c00 0x4000
  | _ => fun bits => bits != 0 && bits != 1

def onnxRuntimeDefect (row : Expected) : Expected :=
  let source := row.case.source
  let target := row.case.target
  let marked (defect : KnownDefect) (isDefectInput : Nat → Bool) : Expected :=
    { row with case := { row.case with knownDefect := defect }, isDefectInput }
  let narrows : Bool :=
    match source, target with
    | .integer _ _, .integer _ 8 => true
    | .integer true 8, .integer false 16 => true
    | _, _ => false
  if narrows then marked .integerOutOfRange (isOutOfRange source target)
  else if target = .boolean then marked .neitherZeroNorOne (booleanDefectInputs source)
  else row

def onnxRuntime : List Expected :=
  ["", "-like"].flatMap fun suffix =>
    ((differentPairs floats (floats ++ integers ++ [bool])).map (fun (source, target) =>
      expect source target { neighbours with overflowIsSpecial := true } suffix) ++
    (differentPairs integers (floats ++ integers ++ [bool])).map (fun (source, target) =>
      expect source target
        { neighbours with outOfRange := .wrap, overflowIsSpecial := true } suffix) ++
    (floats ++ integers).map (expect bool · neighbours suffix)).map onnxRuntimeDefect

/-- The rule that the Vulkan table calls basic. -/
def basic : Rule := { neighbours with subnormalOperand := .mayFlush, subnormalResult := .mayFlush }

def mustFlushBasic : Rule := { basic with subnormalResult := .mustFlush }

def quantize : Rule :=
  { neighbours with
    through := some .binary16, subnormalOperand := .mayFlush, subnormalResult := .mustFlush }

def vulkanAddZero (type : String × NumberType) : List Expected :=
  let row (suffix : String) (rule : Rule) : Expected :=
    named (type.1 ++ "-add-zero" ++ suffix) type type { rule with addsZero := true }
  [row "" basic, row "-preserve" neighbours, row "-flush" mustFlushBasic, row "-exact" basic]

def vulkan : List Expected :=
  [named "f32-f16" f32 f16 basic,
    named "f32-f16-rte" f32 f16 { basic with rounding := .to .nearestEven },
    named "f32-f16-rtz" f32 f16 { basic with rounding := .to .towardZero },
    named "f32-f16-preserve" f32 f16 { basic with subnormalResult := .keep },
    named "f32-f16-flush" f32 f16 mustFlushBasic,
    named "f16-f32" f16 f32 basic,
    named "f16-f32-flush" f16 f32 basic,
    named "f16-f32-preserve" f16 f32 neighbours,
    named "f32-bf16" f32 bf16 basic,
    named "f32-bf16-rtz" f32 bf16 basic,
    { case :=
        { name := "f32-bf16-flush", source := f32.2, target := bf16.2, rule := basic,
          knownDefect := .everyInput }
      isDefectInput := fun _ => true },
    named "bf16-f32" bf16 f32 basic,
    named "f32-quantize" f32 f32 quantize,
    named "f32-quantize-rtz" f32 f32 quantize] ++
  floats.flatMap vulkanAddZero

/-- The `binary32` patterns of the integers that are outside the signed 32-bit range and inside the
signed 64-bit range. `0x4f000000` is `2^31` and `0x5f000000` is `2^63`. -/
def isOnlyInSigned64 (bits : Nat) : Bool :=
  let magnitude := bits % 2 ^ 31
  if bitAt bits 31 then 0x4f000000 < magnitude && magnitude ≤ 0x5f000000
  else 0x4f000000 ≤ magnitude && magnitude < 0x5f000000

def openVINODefect (row : Expected) : Expected :=
  if row.case.name = "f32-s64" || row.case.name = "f32-s64-like" then
    { row with
      case := { row.case with knownDefect := .integerBeyondSigned32 }
      isDefectInput := isOnlyInSigned64 }
  else row

def openVINO : List Expected :=
  let judged := integers.filter (·.1 ≠ "u64")
  let types := floats ++ judged
  ((differentPairs floats types).map (fun (source, target) => expect source target neighbours) ++
  (differentPairs judged types).map (fun (source, target) =>
    expect source target { neighbours with outOfRange := .wrapNegativeToUnsigned }) ++
  (differentPairs types types).map (fun (source, target) =>
    expect source target neighbours "-like")).map openVINODefect

def stochastic : List Expected :=
  let rule : Rule := { rounding := .stochastic, anyZeroSign := true }
  [f16, bf16, e5m2, e4m3].flatMap fun target =>
    [expect f32 target rule "-reorder", expect f32 target rule "-matmul" .matrix]

def fpmath : List Expected :=
  let row (mode : String) (narrowings : List FloatName) : Expected :=
    named ("fpmath-" ++ mode) f32 f32 { neighbours with narrowings, anyZeroSign := true } .matrix
  [row "strict" [],
    row "bf16" [.bfloat16, .tensorFloat32],
    row "f16" [.binary16, .tensorFloat32],
    row "tf32" [.tensorFloat32],
    row "any" [.binary16, .bfloat16, .tensorFloat32]]

/-- The rows of each path, by the requirement that judges it. -/
def paths : List (String × List Expected) :=
  [("R01-R10", openCL), ("R01-R11", oneDNN), ("R01-R12", directML), ("R01-R13", onnxRuntime),
    ("R01-R14", vulkan), ("R01-R15", openVINO), ("R01-R16", stochastic), ("R01-R17", fpmath)]

end ExpectedCases
