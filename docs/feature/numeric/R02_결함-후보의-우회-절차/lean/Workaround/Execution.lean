module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic
public import ArcModel.FloatFormat
public import Workaround.Conversions

@[expose] public section

/-! Following the run of a program in a proof, one instruction at a time, and the values of the
words that the instructions give. -/

namespace ArcModel.Workaround

/-- Every instruction has a result, and the registers after the last one satisfy `after`. -/
def Executes (after : Array UInt32 → Prop) : List Instruction → Array UInt32 → Prop
  | [], registers => after registers
  | instruction :: rest, registers =>
    ∃ value, instruction.run registers = some value ∧ Executes after rest (registers.push value)

/-- The result of the instruction is left in the proof as a new word with an equation for it. -/
theorem Executes.cons {after : Array UInt32 → Prop} {instruction : Instruction}
    {rest : List Instruction} {registers : Array UInt32} (value : UInt32)
    (run : instruction.run registers = some value)
    (next : ∀ result, result = value → Executes after rest (registers.push result)) :
    Executes after (instruction :: rest) registers :=
  ⟨value, run, next value rfl⟩

theorem Executes.foldlM {after : Array UInt32 → Prop} :
    ∀ {instructions : List Instruction} {registers : Array UInt32},
      Executes after instructions registers → ∃ final,
        instructions.foldlM
            (fun registers instruction => return registers.push (← instruction.run registers))
            registers = some final ∧ after final
  | [], registers, done => ⟨registers, rfl, done⟩
  | instruction :: rest, registers, ⟨value, run, next⟩ => by
    obtain ⟨final, folded, holds⟩ := Executes.foldlM next
    refine ⟨final, ?_, holds⟩
    simp only [List.foldlM_cons, run]
    exact folded

theorem Program.run_of_executes {program : Program} {inputs : List UInt32}
    {after : List UInt32 → Prop} (count : inputs.length = program.inputCount)
    (executes : Executes (fun registers => ∃ results,
      program.outputs.mapM (·.read registers) = some results ∧ after results)
      program.instructions inputs.toArray) :
    ∃ results, program.run inputs = some results ∧ after results := by
  obtain ⟨final, folded, results, read, holds⟩ := executes.foldlM
  refine ⟨results, ?_, holds⟩
  unfold Program.run
  rw [folded]
  simp only [count, ne_eq, not_true_eq_false, ↓reduceIte]
  exact read

theorem Program.run_one_of_executes {program : Program} {inputs : List UInt32}
    {after : UInt32 → Prop} (count : inputs.length = program.inputCount)
    (executes : Executes (fun registers => ∃ result,
      program.outputs.mapM (·.read registers) = some [result] ∧ after result)
      program.instructions inputs.toArray) :
    ∃ result, program.run inputs = some [result] ∧ after result := by
  obtain ⟨final, folded, result, read, holds⟩ := executes.foldlM
  refine ⟨result, ?_, holds⟩
  unfold Program.run
  rw [folded]
  simp only [count, ne_eq, not_true_eq_false, ↓reduceIte]
  exact read

theorem Program.run_two_of_executes {program : Program} {inputs : List UInt32}
    {after : UInt32 → UInt32 → Prop} (count : inputs.length = program.inputCount)
    (executes : Executes (fun registers => ∃ low high,
      program.outputs.mapM (·.read registers) = some [low, high] ∧ after low high)
      program.instructions inputs.toArray) :
    ∃ low high, program.run inputs = some [low, high] ∧ after low high := by
  obtain ⟨final, folded, low, high, read, holds⟩ := executes.foldlM
  refine ⟨low, high, ?_, holds⟩
  unfold Program.run
  rw [folded]
  simp only [count, ne_eq, not_true_eq_false, ↓reduceIte]
  exact read

section Instructions

variable {registers : Array UInt32} {left right whenTrue whenFalse word amount : Operand}
  {a b c d : UInt32}

theorem run_add (first : left.read registers = some a) (second : right.read registers = some b) :
    (Instruction.add left right).run registers = some (a + b) := by
  simp [Instruction.run, first, second]

theorem run_subtract (first : left.read registers = some a)
    (second : right.read registers = some b) :
    (Instruction.subtract left right).run registers = some (a - b) := by
  simp [Instruction.run, first, second]

theorem run_multiply (first : left.read registers = some a)
    (second : right.read registers = some b) :
    (Instruction.multiply left right).run registers = some (a * b) := by
  simp [Instruction.run, first, second]

theorem run_bitAnd (first : left.read registers = some a)
    (second : right.read registers = some b) :
    (Instruction.bitAnd left right).run registers = some (a &&& b) := by
  simp [Instruction.run, first, second]

theorem run_bitOr (first : left.read registers = some a) (second : right.read registers = some b) :
    (Instruction.bitOr left right).run registers = some (a ||| b) := by
  simp [Instruction.run, first, second]

theorem run_bitXor (first : left.read registers = some a)
    (second : right.read registers = some b) :
    (Instruction.bitXor left right).run registers = some (a ^^^ b) := by
  simp [Instruction.run, first, second]

theorem run_shiftLeft (first : word.read registers = some a)
    (second : amount.read registers = some b) (small : b < 32) :
    (Instruction.shiftLeft word amount).run registers = some (a <<< b) := by
  simp [Instruction.run, first, second, small]

theorem run_shiftRight (first : word.read registers = some a)
    (second : amount.read registers = some b) (small : b < 32) :
    (Instruction.shiftRight word amount).run registers = some (a >>> b) := by
  simp [Instruction.run, first, second, small]

theorem run_selectEqual (first : left.read registers = some a)
    (second : right.read registers = some b) (third : whenTrue.read registers = some c)
    (fourth : whenFalse.read registers = some d) :
    (Instruction.selectEqual left right whenTrue whenFalse).run registers =
      some (if a = b then c else d) := by
  simp [Instruction.run, first, second, third, fourth]

theorem run_selectLess (first : left.read registers = some a)
    (second : right.read registers = some b) (third : whenTrue.read registers = some c)
    (fourth : whenFalse.read registers = some d) :
    (Instruction.selectLess left right whenTrue whenFalse).run registers =
      some (if a < b then c else d) := by
  simp [Instruction.run, first, second, third, fourth]

end Instructions

/-- Turns a program written with `Builder` into its list of instructions. -/
macro "list_instructions" : tactic => `(tactic|
  simp only [Program.unary, Program.binary, Program.ofBuilder, roundOff, significandOf,
    Builder.minimum, Builder.add, Builder.subtract, Builder.multiply, Builder.bitAnd, Builder.bitOr,
    Builder.bitXor, Builder.shiftLeft, Builder.shiftRight, Builder.selectLess, Builder.selectEqual,
    Builder.emit, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
    StateT.set, pure, StateT.pure, Id.run, List.nil_append, List.cons_append, List.length_nil,
    List.length_cons, Nat.reduceAdd])

/-- Reads an operand of a known list of registers. -/
macro "read_operand" : tactic =>
  `(tactic| ((try simp only [Operand.read, List.getElem?_toArray, List.getElem?_cons_succ,
      List.getElem?_cons_zero]) <;> rfl))

/-- Passes one instruction that is not a shift. -/
macro "execute " result:ident equation:ident : tactic =>
  `(tactic| (
    apply Executes.cons
    case run => first
      | ((with_reducible apply run_add) <;> read_operand)
      | ((with_reducible apply run_subtract) <;> read_operand)
      | ((with_reducible apply run_multiply) <;> read_operand)
      | ((with_reducible apply run_bitAnd) <;> read_operand)
      | ((with_reducible apply run_bitOr) <;> read_operand)
      | ((with_reducible apply run_bitXor) <;> read_operand)
      | ((with_reducible apply run_selectEqual) <;> read_operand)
      | ((with_reducible apply run_selectLess) <;> read_operand)
    intro $result $equation
    try simp only [List.push_toArray, List.cons_append, List.nil_append]))

/-- Passes a left shift. `distance` is the amount and `small` proves that it is less than 32. -/
macro "execute_shift_left " result:ident equation:ident distance:term:max small:term : tactic =>
  `(tactic| (
    refine Executes.cons _
      (run_shiftLeft (b := $distance) (by read_operand) (by read_operand) $small)
      (fun $result $equation => ?_)
    try simp only [List.push_toArray, List.cons_append, List.nil_append]))

/-- Passes a right shift. `distance` is the amount and `small` proves that it is less than 32. -/
macro "execute_shift_right " result:ident equation:ident distance:term:max small:term : tactic =>
  `(tactic| (
    refine Executes.cons _
      (run_shiftRight (b := $distance) (by read_operand) (by read_operand) $small)
      (fun $result $equation => ?_)
    try simp only [List.push_toArray, List.cons_append, List.nil_append]))

theorem lt_32_of_toNat_lt {x : UInt32} (h : x.toNat < 32) : x < 32 :=
  UInt32.lt_iff_toNat_lt.2 (by simpa using h)

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem toNat_and_mask (word : UInt32) (k : Nat) (mask : UInt32) (value : mask.toNat = 2 ^ k - 1) :
    (word &&& mask).toNat = word.toNat % 2 ^ k := by
  rw [UInt32.toNat_and, value, Nat.and_two_pow_sub_one_eq_mod]

theorem toNat_and_bit (word : UInt32) (k : Nat) (mask : UInt32) (value : mask.toNat = 2 ^ k) :
    (word &&& mask).toNat = 2 ^ k * (word.toNat / 2 ^ k % 2) := by
  rw [UInt32.toNat_and, value, Nat.and_two_pow, mul_comm, Nat.toNat_testBit]

theorem toNat_or_high (high low : UInt32) (k steps : Nat) (value : high.toNat = steps * 2 ^ k)
    (small : low.toNat < 2 ^ k) : (high ||| low).toNat = high.toNat + low.toNat := by
  rw [UInt32.toNat_or, value, mul_comm, Nat.two_pow_add_eq_or_of_lt small]

theorem toNat_sub_le {a b result : UInt32} (h : result = a - b) (le : b.toNat ≤ a.toNat) :
    result.toNat = a.toNat - b.toNat := by
  rw [h, UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.2 le)]

theorem toNat_shiftRight_lt {a b result : UInt32} (h : result = a >>> b) (small : b.toNat < 32) :
    result.toNat = a.toNat / 2 ^ b.toNat := by
  rw [h, UInt32.toNat_shiftRight, Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow]

theorem toNat_ite_lt {a b x y result : UInt32} (h : result = if a < b then x else y) :
    result.toNat = if a.toNat < b.toNat then x.toNat else y.toNat := by
  rw [h]
  simp only [UInt32.lt_iff_toNat_lt]
  split_ifs <;> rfl

theorem toNat_min {x bound result : UInt32} (h : result = if x < bound then x else bound) :
    result.toNat = min x.toNat bound.toNat := by
  rw [toNat_ite_lt h]
  split_ifs <;> omega

/-- The two instructions of `significandOf`. -/
theorem toNat_significand {magnitude fraction result : UInt32}
    (first : fraction = magnitude &&& 0x7fffff) (second : result = fraction ||| 0x800000) :
    result.toNat = 2 ^ 23 + magnitude.toNat % 2 ^ 23 := by
  have low : fraction.toNat = magnitude.toNat % 2 ^ 23 := by
    rw [first]; exact toNat_and_mask _ 23 _ rfl
  rw [second, UInt32.toNat_or, Nat.or_comm, low,
    show (0x800000 : UInt32).toNat = 2 ^ 23 * 1 from rfl,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 23)), Nat.mul_one]

/-- The sign bit of a word of `sourceWidth` bits, moved to the sign bit of a word of `targetWidth`
bits. -/
theorem toNat_sign {word moved sign amount mask : UInt32} {a sourceWidth targetWidth : Nat}
    (amountValue : amount.toNat = a) (small : a < 32)
    (maskValue : mask.toNat = 2 ^ (targetWidth - 1))
    (distance : a + (targetWidth - 1) = sourceWidth - 1)
    (inside : word.toNat < 2 ^ sourceWidth) (positive : 0 < sourceWidth)
    (shifted : moved = word >>> amount) (masked : sign = moved &&& mask) :
    sign.toNat = if 2 ^ (sourceWidth - 1) ≤ word.toNat then 2 ^ (targetWidth - 1) else 0 := by
  have movedValue : moved.toNat = word.toNat / 2 ^ a := by
    rw [toNat_shiftRight_lt shifted (by omega), amountValue]
  rw [masked, toNat_and_bit _ _ _ maskValue, movedValue, Nat.div_div_eq_div_mul, ← pow_add,
    distance]
  have top : word.toNat < 2 ^ (sourceWidth - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel positive]; exact inside
  have less : word.toNat / 2 ^ (sourceWidth - 1) < 2 := Nat.div_lt_of_lt_mul top
  have one := Nat.one_le_div_iff (a := word.toNat) (Nat.two_pow_pos (sourceWidth - 1))
  split_ifs with h
  · have : word.toNat / 2 ^ (sourceWidth - 1) = 1 := by have := one.2 h; omega
    rw [this, Nat.mul_one]
  · have : word.toNat / 2 ^ (sourceWidth - 1) = 0 :=
      Nat.lt_one_iff.1 (Nat.lt_of_not_le (mt one.1 h))
    rw [this, Nat.mul_zero]

/-- A sign bit joined to magnitude bits is the pattern with that sign. -/
theorem toNat_withSign (format : FloatFormat) {sign magnitude result : UInt32} {negative : Prop}
    [Decidable negative] {width : Nat} (formatWidth : format.width = width)
    (signValue : sign.toNat = if negative then 2 ^ (width - 1) else 0)
    (small : magnitude.toNat < 2 ^ (width - 1)) (joined : result = sign ||| magnitude) :
    result.toNat = format.withSign (decide negative) magnitude.toNat := by
  have total : (sign ||| magnitude).toNat = sign.toNat + magnitude.toNat := by
    refine toNat_or_high sign magnitude (width - 1) (if negative then 1 else 0) ?_ small
    rw [signValue]; split_ifs <;> simp
  rw [joined, total, signValue, FloatFormat.withSign, formatWidth]
  by_cases h : negative <;> simp [h]

end ArcModel.Workaround
