module

public import Workaround.Conversions

@[expose] public section

/-! Programs that round a `binary32` number to one of its two neighbours by a random word, and the
program that gives the random word of an element. -/

namespace ArcModel.Workaround

open Builder

/-- What the program needs to know about a target with fewer exponent bits than `binary32`. -/
structure NarrowTarget where
  fractionBits : Nat
  /-- Difference between the exponent biases of `binary32` and the target. -/
  biasDifference : Nat
  /-- Magnitude bits that follow the largest finite number. -/
  overflowMagnitude : Nat
  nanMagnitude : Nat
  width : Nat

def NarrowTarget.binary16 : NarrowTarget := ⟨10, 112, 0x7c00, 0x7e00, 16⟩
def NarrowTarget.float8E5M2 : NarrowTarget := ⟨2, 112, 0x7c, 0x7e, 8⟩
def NarrowTarget.float8E4M3 : NarrowTarget := ⟨3, 120, 0x7f, 0x7f, 8⟩

def constantOf (value : Nat) : Operand := .constant (UInt32.ofNat value)

/-- Inputs are the number and the random word. The number is rounded away from zero when the random
word is less than the discarded part of the number in units of `2 ^ -32` of the last place. -/
def stochasticToNarrow (target : NarrowTarget) : Program := .binary fun word random => do
  let sign ← bitAnd (← shiftRight word (constantOf (32 - target.width)))
    (constantOf (2 ^ (target.width - 1)))
  let magnitude ← bitAnd word 0x7fffffff
  let dropped := 23 - target.fractionBits
  let rebased ← subtract magnitude (constantOf (target.biasDifference * 2 ^ 23))
  let normalBelow ← shiftRight rebased (constantOf dropped)
  let normalPart ← shiftLeft rebased (constantOf (32 - dropped))
  let exponent ← minimum (← shiftRight magnitude 23) (constantOf target.biasDifference)
  let significand ← significandOf magnitude
  let distance ← subtract (constantOf (target.biasDifference + dropped + 1)) exponent
  let subnormalBelow ← shiftRight significand (← minimum distance 31)
  let shortPart ← shiftLeft significand (← bitAnd (← subtract 32 distance) 31)
  let longPart ← shiftRight significand (← minimum (← subtract distance 32) 31)
  let subnormalPart ← selectLess distance 33 shortPart longPart
  let firstNormal := constantOf ((target.biasDifference + 1) * 2 ^ 23)
  let below ← selectLess magnitude firstNormal subnormalBelow normalBelow
  let part ← selectLess magnitude firstNormal subnormalPart normalPart
  let rounded ← add below (← selectLess random part 1 0)
  let overflow := constantOf target.overflowMagnitude
  let limited ← selectLess below overflow rounded overflow
  let result ← selectLess 0x7f800000 magnitude (constantOf target.nanMagnitude) limited
  return [← bitOr sign result]

def f32ToF16Stochastic : Program := stochasticToNarrow .binary16
def f32ToE5m2Stochastic : Program := stochasticToNarrow .float8E5M2
def f32ToE4m3Stochastic : Program := stochasticToNarrow .float8E4M3

def f32ToBf16Stochastic : Program := .binary fun word random => do
  let sign ← bitAnd (← shiftRight word 16) 0x8000
  let magnitude ← bitAnd word 0x7fffffff
  let below ← shiftRight magnitude 16
  let part ← shiftLeft magnitude 16
  let rounded ← add below (← selectLess random part 1 0)
  let result ← selectLess 0x7f800000 magnitude 0x7fc0 rounded
  return [← bitOr sign result]

/-- A one-to-one map of 32-bit words whose every output bit depends on many input bits. -/
def scramble (word : Operand) : Builder Operand := do
  let first ← multiply (← bitXor word (← shiftRight word 16)) 0x85ebca6b
  let second ← multiply (← bitXor first (← shiftRight first 13)) 0xc2b2ae35
  bitXor second (← shiftRight second 16)

/-- Inputs are the seed and the position of the element. -/
def randomWord : Program := .binary fun seed position => do
  return [← scramble (← add (← scramble seed) position)]

end ArcModel.Workaround
