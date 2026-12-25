module

public import Workaround.Conversions
public import Workaround.Correctness
import Workaround.Execution

@[expose] public section

open ArcModel Workaround

private theorem integerBits_integerValue (signed : Bool) (width target bits : Nat)
    (le : target ≤ width) :
    integerBits target (integerValue signed width bits) = bits % 2 ^ target := by
  unfold integerBits integerValue
  have cast : ∀ n : Nat, ((2 : Int) ^ n) = ((2 ^ n : Nat) : Int) := fun n => by push_cast; rfl
  split_ifs with negative
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [cast, cast, pow_add, Nat.cast_mul, Int.sub_emod, Int.mul_emod_right, Int.sub_zero,
      Int.emod_emod, ← Int.natCast_emod, Int.toNat_natCast]
  · rw [cast, ← Int.natCast_emod, Int.toNat_natCast]

/-- Every integer type goes to 8 bits, and `s8` to 16 bits, by keeping the lowest bits of the integer
in two's complement. -/
theorem «R02-R5» :
    (∀ signed, (∀ width ∈ [8, 16, 32], KeepsLowBits signed width 8 integerToByte) ∧
      KeepsLowBits signed 64 8 integer64ToByte) ∧
    KeepsLowBits true 8 16 s8ToU16 := by
  refine ⟨fun signed => ⟨fun width member bits h => ?_, fun bits h => ?_⟩, fun bits h => ?_⟩
  · have le : width ≤ 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member; omega
    have low : 8 ≤ width := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member; omega
    refine ⟨UInt32.ofNat bits &&& 0xff, by unfold inputWords; rw [ite_eq_left le]; rfl, ?_⟩
    rw [integerBits_integerValue signed width 8 bits low, toNat_and_mask _ 8 _ rfl,
      toNat_ofNat_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right two_pos le))]
  · refine ⟨UInt32.ofNat bits &&& 0xff, rfl, ?_⟩
    rw [integerBits_integerValue signed 64 8 bits (by norm_num), toNat_and_mask _ 8 _ rfl,
      UInt32.toNat_ofNat']
    omega
  · have size : bits < 256 := h
    have value : (UInt32.ofNat bits).toNat = bits := toNat_ofNat_lt (by omega)
    refine ⟨if UInt32.ofNat bits < 0x80 then UInt32.ofNat bits
      else UInt32.ofNat bits + 0xff00, rfl, ?_⟩
    have positive : (UInt32.ofNat bits < 0x80) ↔ bits < 128 := by
      rw [UInt32.lt_iff_toNat_lt, value]; rfl
    have expected : integerBits 16 (integerValue true 8 bits) =
        if bits < 128 then bits else bits + 65280 := by
      unfold integerBits integerValue
      have half : (2 : Nat) ^ (8 - 1) = 128 := rfl
      rw [half]
      by_cases low : bits < 128
      · rw [ite_eq_right (by omega : ¬(true = true ∧ 128 ≤ bits)), ite_eq_left low]; omega
      · rw [ite_eq_left (⟨rfl, by omega⟩ : true = true ∧ 128 ≤ bits), ite_eq_right low]; omega
    rw [expected]
    by_cases low : bits < 128
    · rw [ite_eq_left (positive.2 low), ite_eq_left low, value]
    · rw [ite_eq_right (mt positive.1 low), ite_eq_right low, UInt32.toNat_add, value]
      have extension : (0xff00 : UInt32).toNat = 65280 := rfl
      omega
