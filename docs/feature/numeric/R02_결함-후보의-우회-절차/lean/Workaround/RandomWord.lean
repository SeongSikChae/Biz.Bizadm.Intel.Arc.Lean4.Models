module

public import Mathlib.Tactic
public import Workaround.Stochastic

@[expose] public section

/-! The random word as a function of the seed and the position, and why it is one to one in each. -/

namespace ArcModel.Workaround

/-- What `scramble` computes. -/
def scrambleWord (word : UInt32) : UInt32 :=
  let first := (word ^^^ (word >>> 16)) * 0x85ebca6b
  let second := (first ^^^ (first >>> 13)) * 0xc2b2ae35
  second ^^^ (second >>> 16)

theorem instructions_randomWord : randomWord.instructions =
    [.shiftRight (.register 0) 16, .bitXor (.register 0) (.register 2),
      .multiply (.register 3) 0x85ebca6b, .shiftRight (.register 4) 13,
      .bitXor (.register 4) (.register 5), .multiply (.register 6) 0xc2b2ae35,
      .shiftRight (.register 7) 16, .bitXor (.register 7) (.register 8),
      .add (.register 9) (.register 1),
      .shiftRight (.register 10) 16, .bitXor (.register 10) (.register 11),
      .multiply (.register 12) 0x85ebca6b, .shiftRight (.register 13) 13,
      .bitXor (.register 13) (.register 14), .multiply (.register 15) 0xc2b2ae35,
      .shiftRight (.register 16) 16, .bitXor (.register 16) (.register 17)] := rfl

theorem outputs_randomWord : randomWord.outputs = [.register 18] := rfl

theorem inputCount_randomWord : randomWord.inputCount = 2 := rfl

theorem run_randomWord (seed position : UInt32) :
    randomWord.run [seed, position] = some [scrambleWord (scrambleWord seed + position)] := by
  simp [Program.run, instructions_randomWord, outputs_randomWord, inputCount_randomWord,
    Instruction.run, Operand.read, scrambleWord]

theorem xor_shiftRight16_undo (x : BitVec 32) :
    (x ^^^ (x >>> 16)) ^^^ ((x ^^^ (x >>> 16)) >>> 16) = x := by
  ext i inside
  simp only [BitVec.getElem_xor, BitVec.getElem_ushiftRight, BitVec.getLsbD_xor,
    BitVec.getLsbD_ushiftRight]
  have outside : x.getLsbD (16 + (16 + i)) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  simp [outside]

theorem xor_shiftRight13_undo (x : BitVec 32) :
    (x ^^^ (x >>> 13)) ^^^ ((x ^^^ (x >>> 13)) >>> 13) ^^^ ((x ^^^ (x >>> 13)) >>> 26) = x := by
  ext i inside
  simp only [BitVec.getElem_xor, BitVec.getElem_ushiftRight, BitVec.getLsbD_xor,
    BitVec.getLsbD_ushiftRight]
  have outside : x.getLsbD (13 + (26 + i)) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  have same : 13 + (13 + i) = 26 + i := by omega
  rw [outside, same]
  simp

theorem injective_xor_shiftRight16 : Function.Injective fun x : UInt32 => x ^^^ (x >>> 16) := by
  intro x y equal
  apply UInt32.toBitVec_inj.1
  have bits := congrArg UInt32.toBitVec equal
  have distance : (16 : UInt32).toBitVec % 32 = 16#32 := by decide
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_shiftRight, distance, BitVec.ushiftRight_eq',
    BitVec.toNat_ofNat] at bits
  rw [← xor_shiftRight16_undo x.toBitVec, ← xor_shiftRight16_undo y.toBitVec]
  exact congrArg (fun z : BitVec 32 => z ^^^ (z >>> 16)) bits

theorem injective_xor_shiftRight13 : Function.Injective fun x : UInt32 => x ^^^ (x >>> 13) := by
  intro x y equal
  apply UInt32.toBitVec_inj.1
  have bits := congrArg UInt32.toBitVec equal
  have distance : (13 : UInt32).toBitVec % 32 = 13#32 := by decide
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_shiftRight, distance, BitVec.ushiftRight_eq',
    BitVec.toNat_ofNat] at bits
  rw [← xor_shiftRight13_undo x.toBitVec, ← xor_shiftRight13_undo y.toBitVec]
  exact congrArg (fun z : BitVec 32 => z ^^^ (z >>> 13) ^^^ (z >>> 26)) bits

theorem injective_multiply (factor inverse : UInt32) (unit : factor * inverse = 1) :
    Function.Injective fun x : UInt32 => x * factor := by
  intro x y equal
  have cancelled := congrArg (· * inverse) equal
  simpa [UInt32.mul_assoc, unit] using cancelled

theorem injective_scrambleWord : Function.Injective scrambleWord := fun _ _ equal =>
  injective_xor_shiftRight16 (injective_multiply _ 0xa5cb9243 (by decide)
    (injective_xor_shiftRight13 (injective_multiply _ 0x7ed1b41d (by decide)
      (injective_xor_shiftRight16 equal))))

theorem bijective_of_injective {f : UInt32 → UInt32} (injective : Function.Injective f) :
    Function.Bijective f :=
  have : Finite UInt32 := Finite.of_injective UInt32.toFin fun _ _ equal => UInt32.toFin_inj.1 equal
  Finite.injective_iff_bijective.1 injective

end ArcModel.Workaround
