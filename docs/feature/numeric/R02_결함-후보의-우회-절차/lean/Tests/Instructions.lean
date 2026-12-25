module

import Workaround.Stochastic

/-! Runs every kind of instruction on boundary words and compares the result with the table of the
contract. -/

open ArcModel.Workaround

def boundaryWords : List UInt32 :=
  [0, 1, 2, 31, 32, 33, 0x7fffffff, 0x80000000, 0x80000001, 0xffffffff]

/-- The result the table gives for the words `a`, `b`, `c`, `d` in the order of the operands,
computed with natural numbers. -/
def tableResult (a b c d : Nat) : Instruction → Option Nat
  | .add .. => some ((a + b) % 2 ^ 32)
  | .subtract .. => some ((2 ^ 32 + a - b) % 2 ^ 32)
  | .multiply .. => some (a * b % 2 ^ 32)
  | .bitAnd .. => some (a &&& b)
  | .bitOr .. => some (a ||| b)
  | .bitXor .. => some (a ^^^ b)
  | .shiftLeft .. => if b < 32 then some (a * 2 ^ b % 2 ^ 32) else none
  | .shiftRight .. => if b < 32 then some (a / 2 ^ b) else none
  | .selectEqual .. => some (if a = b then c else d)
  | .selectLess .. => some (if a < b then c else d)

def oneOfEachKind (a b c d : Operand) : List Instruction :=
  [.add a b, .subtract a b, .multiply a b, .bitAnd a b, .bitOr a b, .bitXor a b, .shiftLeft a b,
   .shiftRight a b, .selectEqual a b c d, .selectLess a b c d]

def programs : List Program :=
  [f32ToE5m2, f16ToE5m2, f32ToBf16, f32ToBool, f16ToBool, integerToBool, integer64ToBool,
   e5m2ToBf16, integerToByte, integer64ToByte, s8ToU16, f32ToS64, f32ToF16Stochastic,
   f32ToBf16Stochastic, f32ToE5m2Stochastic, f32ToE4m3Stochastic, randomWord]

public def main : IO UInt32 := do
  let mut checked := 0
  let mut mismatches := 0
  for a in boundaryWords do
    for b in boundaryWords do
      for instruction in oneOfEachKind (.register 0) (.register 1) (.register 2) (.register 3) do
        let program : Program := ⟨4, [instruction], [.register 4]⟩
        let actual := (program.run [a, b, 11, 22]).map (·.map UInt32.toNat)
        let expected := (tableResult a.toNat b.toNat 11 22 instruction).map ([·])
        checked := checked + 1
        if actual != expected then mismatches := mismatches + 1
  IO.println s!"checked={checked} mismatches={mismatches} programs={programs.length}"
  return if mismatches == 0 then 0 else 1
