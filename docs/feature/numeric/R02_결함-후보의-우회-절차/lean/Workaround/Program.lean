module

@[expose] public section

/-! Straight-line programs over 32-bit unsigned words. -/

namespace ArcModel.Workaround

/-- A word that is already known when an instruction runs. Registers hold the inputs first and then
the result of each instruction. -/
inductive Operand where
  | constant (value : UInt32)
  | register (number : Nat)

inductive Instruction where
  | add (left right : Operand)
  | subtract (left right : Operand)
  | multiply (left right : Operand)
  | bitAnd (left right : Operand)
  | bitOr (left right : Operand)
  | bitXor (left right : Operand)
  | shiftLeft (word amount : Operand)
  | shiftRight (word amount : Operand)
  /-- `whenTrue` if `left = right`, and `whenFalse` otherwise. -/
  | selectEqual (left right whenTrue whenFalse : Operand)
  /-- `whenTrue` if `left < right` as unsigned integers, and `whenFalse` otherwise. -/
  | selectLess (left right whenTrue whenFalse : Operand)

structure Program where
  inputCount : Nat
  instructions : List Instruction
  outputs : List Operand

def Operand.read (registers : Array UInt32) : Operand → Option UInt32
  | .constant value => some value
  | .register number => registers[number]?

/-- The result of one instruction. A shift by 32 or more has none: OpenCL C takes the
amount modulo 32, and GLSL leaves the result undefined. -/
def Instruction.run (registers : Array UInt32) : Instruction → Option UInt32
  | .add left right => do return (← left.read registers) + (← right.read registers)
  | .subtract left right => do return (← left.read registers) - (← right.read registers)
  | .multiply left right => do return (← left.read registers) * (← right.read registers)
  | .bitAnd left right => do return (← left.read registers) &&& (← right.read registers)
  | .bitOr left right => do return (← left.read registers) ||| (← right.read registers)
  | .bitXor left right => do return (← left.read registers) ^^^ (← right.read registers)
  | .shiftLeft word amount => do
    let distance ← amount.read registers
    if distance < 32 then return (← word.read registers) <<< distance else none
  | .shiftRight word amount => do
    let distance ← amount.read registers
    if distance < 32 then return (← word.read registers) >>> distance else none
  | .selectEqual left right whenTrue whenFalse => do
    let chosen ← whenTrue.read registers
    let other ← whenFalse.read registers
    return if (← left.read registers) = (← right.read registers) then chosen else other
  | .selectLess left right whenTrue whenFalse => do
    let chosen ← whenTrue.read registers
    let other ← whenFalse.read registers
    return if (← left.read registers) < (← right.read registers) then chosen else other

/-- Runs every instruction in order, and gives nothing when one of them has no result or when the
number of inputs is wrong. -/
def Program.run (program : Program) (inputs : List UInt32) : Option (List UInt32) := do
  if inputs.length ≠ program.inputCount then none
  let registers ← program.instructions.foldlM
    (fun registers instruction => return registers.push (← instruction.run registers)) inputs.toArray
  program.outputs.mapM (·.read registers)

/-- Collects instructions while a program is written. The state holds the number of inputs and the
instructions so far. -/
abbrev Builder := StateM (Nat × List Instruction)

namespace Builder

def emit (instruction : Instruction) : Builder Operand := do
  let (inputCount, instructions) ← get
  set (inputCount, instructions ++ [instruction])
  return .register (inputCount + instructions.length)

def add (left right : Operand) : Builder Operand := emit (.add left right)
def subtract (left right : Operand) : Builder Operand := emit (.subtract left right)
def multiply (left right : Operand) : Builder Operand := emit (.multiply left right)
def bitAnd (left right : Operand) : Builder Operand := emit (.bitAnd left right)
def bitOr (left right : Operand) : Builder Operand := emit (.bitOr left right)
def bitXor (left right : Operand) : Builder Operand := emit (.bitXor left right)
def shiftLeft (word amount : Operand) : Builder Operand := emit (.shiftLeft word amount)
def shiftRight (word amount : Operand) : Builder Operand := emit (.shiftRight word amount)

def selectEqual (left right whenTrue whenFalse : Operand) : Builder Operand :=
  emit (.selectEqual left right whenTrue whenFalse)

def selectLess (left right whenTrue whenFalse : Operand) : Builder Operand :=
  emit (.selectLess left right whenTrue whenFalse)

def minimum (left right : Operand) : Builder Operand := selectLess left right left right

end Builder

instance (value : Nat) : OfNat Operand value := ⟨.constant (UInt32.ofNat value)⟩

def Program.ofBuilder (inputCount : Nat) (body : Builder (List Operand)) : Program :=
  let (outputs, _, instructions) := (body.run (inputCount, [])).run
  { inputCount, instructions, outputs }

def Program.unary (body : Operand → Builder (List Operand)) : Program :=
  .ofBuilder 1 (body (.register 0))

def Program.binary (body : Operand → Operand → Builder (List Operand)) : Program :=
  .ofBuilder 2 (body (.register 0) (.register 1))

end ArcModel.Workaround
