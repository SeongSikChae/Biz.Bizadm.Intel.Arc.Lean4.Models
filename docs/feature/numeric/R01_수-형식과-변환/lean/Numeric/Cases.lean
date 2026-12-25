module

public import Numeric.Relation

@[expose] public section

/-! The conversion cases of each implementation and the rule that its specification gives. -/

namespace ArcModel.Cases

def f32 : NumberType := .float .binary32
def f16 : NumberType := .float .binary16
def bf16 : NumberType := .float .bfloat16
def e5m2 : NumberType := .float .float8E5M2
def e4m3 : NumberType := .float .float8E4M3

def integers : List (String × NumberType) :=
  [("s8", .integer true 8), ("u8", .integer false 8), ("s16", .integer true 16),
    ("u16", .integer false 16), ("s32", .integer true 32), ("u32", .integer false 32),
    ("s64", .integer true 64), ("u64", .integer false 64)]

/-- All ordered pairs of different types from two lists. -/
def pairs (sources targets : List (String × NumberType)) (rule : Rule) (suffix : String := "") :
    List Case :=
  sources.flatMap fun (sourceName, source) =>
    (targets.filter (·.2 ≠ source)).map fun (targetName, target) =>
      { name := s!"{sourceName}-{targetName}{suffix}", source, target, rule }

def nearest : Rule := { rounding := .to .nearestEven }
def neighbours : Rule := { rounding := .neighbours }

namespace OpenCL

/-- With `-cl-denorms-are-zero` a `binary32` subnormal may be read as zero. -/
def bothSettings (case : Case) : List Case :=
  [case, { case with
    name := case.name ++ "-daz", rule := { case.rule with subnormalOperand := .mayFlush } }]

def floatCases : List Case :=
  ([("", RoundingMode.nearestEven), ("-rte", .nearestEven), ("-rtz", .towardZero),
      ("-rtp", .towardPositive), ("-rtn", .towardNegative), ("-store", .nearestEven),
      ("-store-rtz", .towardZero)].flatMap fun (suffix, mode) =>
    bothSettings { name := "f32-f16" ++ suffix, source := f32, target := f16,
                   rule := { rounding := .to mode } }) ++
  bothSettings { name := "f32-bf16", source := f32, target := bf16, rule := nearest } ++
  [{ name := "f16-f32", source := f16, target := f32, rule := nearest },
    { name := "f16-f32-daz", source := f16, target := f32, rule := nearest },
    { name := "f16-f32-load", source := f16, target := f32, rule := nearest },
    { name := "f16-f32-load-daz", source := f16, target := f32, rule := nearest },
    { name := "bf16-f32", source := bf16, target := f32, rule := nearest },
    { name := "bf16-f32-daz", source := bf16, target := f32,
      rule := { nearest with subnormalOperand := .mayFlush, subnormalResult := .mayFlush } }]

def addZeroCases : List Case :=
  [("f32", f32), ("f16", f16)].flatMap fun (name, type) =>
    [{ name := name ++ "-add-zero", source := type, target := type,
       rule := { nearest with addsZero := true } },
      { name := name ++ "-add-zero-daz", source := type, target := type,
        rule := { nearest with
          addsZero := true, subnormalOperand := .mayFlush, subnormalResult := .mayFlush } }]

def cases : Array Case := List.toArray <|
  floatCases ++ addZeroCases ++
  pairs [("f32", f32)] integers { rounding := .to .towardZero } ++
  pairs [("f32", f32)] integers
    { rounding := .to .towardZero, outOfRange := .saturate, nanIsZero := true } "-sat" ++
  pairs [("f32", f32)] integers
    { rounding := .to .nearestEven, outOfRange := .saturate, nanIsZero := true } "-sat-rte" ++
  pairs integers [("f32", f32), ("f16", f16)] nearest ++
  pairs integers integers { rounding := .to .towardZero, outOfRange := .wrapToUnsigned } ++
  pairs integers integers { rounding := .to .towardZero, outOfRange := .saturate } "-sat" ++
  pairs [("f32", f32), ("f16", f16), ("s32", .integer true 32)] [("bool", .boolean)] nearest

end OpenCL

namespace OneDNN

def types : List (String × NumberType) :=
  [("f32", f32), ("f16", f16), ("bf16", bf16), ("e5m2", e5m2), ("e4m3", e4m3),
    ("s32", .integer true 32), ("s8", .integer true 8), ("u8", .integer false 8)]

def markDefects (case : Case) : Case :=
  if case.target = e5m2 ∧ (case.source = f32 ∨ case.source = bf16) then
    { case with knownDefect := .nanWithTwoHighBits }
  else if case.target = e5m2 ∧ case.source = f16 then
    { case with knownDefect := .nanRoundedAway }
  else if case.source = e5m2 ∧ case.target = bf16 then
    { case with knownDefect := .infinityAndNaN }
  else case

def cases : Array Case := List.toArray <|
  (pairs types types
    { neighbours with outOfRange := .saturate, overflowIsSpecial := true }).map markDefects ++
  pairs [("f32", f32)] [("f16", f16), ("bf16", bf16)] nearest "-graph" ++
  pairs [("f16", f16), ("bf16", bf16)] [("f32", f32)] nearest "-graph" ++
  [{ name := "s64-s64", source := .integer true 64, target := .integer true 64, rule := nearest }]

def stochasticCases : Array Case := List.toArray <|
  [("f16", f16), ("bf16", bf16), ("e5m2", e5m2), ("e4m3", e4m3)].flatMap fun (name, target) =>
    [{ name := s!"f32-{name}-reorder", source := f32, target,
       rule := { rounding := .stochastic, anyZeroSign := true } },
      { name := s!"f32-{name}-matmul", source := f32, target, shape := .matrix,
        rule := { rounding := .stochastic, anyZeroSign := true } }]

/-- A mode that names a format allows every format with at least as many exponent and fraction
bits. -/
def fpmathCases : Array Case := List.toArray <|
  [("strict", []), ("bf16", [FloatName.bfloat16, .tensorFloat32]),
    ("f16", [.binary16, .tensorFloat32]), ("tf32", [.tensorFloat32]),
    ("any", [.binary16, .bfloat16, .tensorFloat32])].map fun (mode, narrowings) =>
      { name := "fpmath-" ++ mode, source := f32, target := f32, shape := .matrix,
        rule := { neighbours with narrowings, anyZeroSign := true } }

end OneDNN

namespace DirectML

def cases : Array Case := List.toArray <|
  let types := [("f32", f32), ("f16", f16)] ++ integers
  pairs types types neighbours

end DirectML

namespace OnnxRuntime

/-- Narrowing to 8 bits and `s8` to `u16` clamp where the specification keeps the lowest bits, and a
conversion to a Boolean does not give 1 for every number other than zero. -/
def markDefects (case : Case) : Case :=
  let defect : KnownDefect := match case.source, case.target with
    | .integer _ _, .integer _ 8 => .integerOutOfRange
    | .integer true 8, .integer false 16 => .integerOutOfRange
    | .integer _ _, .integer _ _ => .none
    | .float _, .integer _ _ => .none
    | .boolean, .integer _ _ => .none
    | _, .float _ => .none
    | _, .boolean => .neitherZeroNorOne
  { case with knownDefect := defect }

def cases : Array Case := List.toArray <|
  ["", "-like"].flatMap fun suffix =>
    let floats := [("f32", f32), ("f16", f16)]
    let bool := [("bool", NumberType.boolean)]
    (pairs (floats ++ integers) (floats ++ integers ++ bool)
        { neighbours with outOfRange := .wrap, overflowIsSpecial := true } suffix ++
      pairs bool (floats ++ integers) neighbours suffix).map fun case =>
        markDefects (match case.source with
          | .float _ => { case with rule := { case.rule with outOfRange := .unspecified } }
          | .integer _ _ | .boolean => case)

end OnnxRuntime

namespace Vulkan

def either : Rule := { neighbours with subnormalOperand := .mayFlush, subnormalResult := .mayFlush }

def flushed : Rule := { either with subnormalResult := .mustFlush }

def cases : Array Case := #[
  { name := "f32-f16", source := f32, target := f16, rule := either },
  { name := "f32-f16-rte", source := f32, target := f16,
    rule := { either with rounding := .to .nearestEven } },
  { name := "f32-f16-rtz", source := f32, target := f16,
    rule := { either with rounding := .to .towardZero } },
  { name := "f32-f16-preserve", source := f32, target := f16,
    rule := { either with subnormalResult := .keep } },
  { name := "f32-f16-flush", source := f32, target := f16, rule := flushed },
  { name := "f16-f32", source := f16, target := f32, rule := either },
  { name := "f16-f32-preserve", source := f16, target := f32, rule := neighbours },
  { name := "f16-f32-flush", source := f16, target := f32, rule := either },
  { name := "f32-bf16", source := f32, target := bf16, rule := either },
  { name := "f32-bf16-rtz", source := f32, target := bf16, rule := either },
  { name := "f32-bf16-flush", source := f32, target := bf16, rule := either,
    knownDefect := .everyInput },
  { name := "bf16-f32", source := bf16, target := f32, rule := either },
  { name := "f32-quantize", source := f32, target := f32,
    rule := { flushed with through := some .binary16 } },
  { name := "f32-quantize-rtz", source := f32, target := f32,
    rule := { flushed with through := some .binary16 } },
  { name := "f32-add-zero", source := f32, target := f32, rule := { either with addsZero := true } },
  { name := "f32-add-zero-preserve", source := f32, target := f32,
    rule := { neighbours with addsZero := true } },
  { name := "f32-add-zero-flush", source := f32, target := f32,
    rule := { flushed with addsZero := true } },
  { name := "f32-add-zero-exact", source := f32, target := f32,
    rule := { either with addsZero := true } },
  { name := "f16-add-zero", source := f16, target := f16, rule := { either with addsZero := true } },
  { name := "f16-add-zero-preserve", source := f16, target := f16,
    rule := { neighbours with addsZero := true } },
  { name := "f16-add-zero-flush", source := f16, target := f16,
    rule := { flushed with addsZero := true } },
  { name := "f16-add-zero-exact", source := f16, target := f16,
    rule := { either with addsZero := true } }]

end Vulkan

namespace OpenVINO

def markDefects (case : Case) : Case :=
  if case.source = f32 ∧ case.target = .integer true 64 then
    { case with knownDefect := .integerBeyondSigned32 }
  else case

/-- The specification of `ConvertLike` leaves negative integers to an unsigned type undefined. -/
def cases : Array Case := List.toArray <|
  let floats := [("f32", f32), ("f16", f16)]
  let judgedIntegers := integers.filter (·.1 ≠ "u64")
  let types := floats ++ judgedIntegers
  (pairs floats types neighbours ++
    pairs judgedIntegers types { neighbours with outOfRange := .wrapNegativeToUnsigned } ++
    pairs types types neighbours "-like").map markDefects

end OpenVINO

end ArcModel.Cases
