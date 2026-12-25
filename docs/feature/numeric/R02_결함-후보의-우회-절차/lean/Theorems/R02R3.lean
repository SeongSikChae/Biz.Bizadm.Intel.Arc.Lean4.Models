module

public import Workaround.Conversions
public import Workaround.Correctness
import ArcModel.FormatFields
import ArcModel.GridValue
import Workaround.Execution

@[expose] public section

open ArcModel Workaround

/-- A program that gives 0 when a word computed from the inputs is zero and 1 otherwise. -/
private theorem givesBoolean_of {width : Nat} {isZero : Nat → Prop} {program : Program}
    (key : Nat → UInt32)
    (runs : ∀ bits < 2 ^ width,
      program.run (inputWords width bits) = some [if key bits = 0 then 0 else 1])
    (zero : ∀ bits < 2 ^ width, key bits = 0 ↔ isZero bits) :
    GivesBoolean width isZero program := by
  intro bits h
  refine ⟨_, runs bits h, fun isZeroBits => ?_, fun notZeroBits => ?_⟩
  · rw [ite_eq_left ((zero bits h).2 isZeroBits)]
  · rw [ite_eq_right (mt (zero bits h).1 notZeroBits)]

private theorem meansZero_iff (format : FloatFormat) (infinite : format.hasInfinity = true)
    (positive : 0 < format.core.exponentBits) (bits : Nat) (bounded : bits < 2 ^ format.width) :
    MeansZero format bits ↔ format.magnitudeOf bits = 0 := by
  unfold MeansZero
  rw [format.meaning_of_hasInfinity bits bounded infinite]
  have field := format.magnitudeOf_div bits
  have two : 2 ≤ 2 ^ format.core.exponentBits :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos positive
  constructor
  · rintro ⟨negative, h⟩
    split_ifs at h with ones zero
    injection h with _ value
    rw [← format.gridValue_zero] at value
    exact format.gridValue_strictMono.injective value
  · intro h
    rw [h, Nat.zero_div] at field
    rw [ite_eq_right (by omega), h, format.gridValue_zero]
    exact ⟨_, rfl⟩

private theorem integerValue_eq_zero_iff (signed : Bool) (width bits : Nat) (h : bits < 2 ^ width) :
    integerValue signed width bits = 0 ↔ bits = 0 := by
  unfold integerValue
  have cast : ((2 : Int) ^ width) = ((2 ^ width : Nat) : Int) := by push_cast; rfl
  split_ifs with negative
  · rw [cast]
    have := Nat.two_pow_pos (width - 1)
    omega
  · omega

/-- The conversions to a Boolean give 0 for the two zeros of a floating-point format and for the
integer 0, and 1 for every other pattern, infinities and NaNs included. -/
theorem «R02-R3» :
    GivesBoolean 32 (MeansZero .binary32) f32ToBool ∧
    GivesBoolean 16 (MeansZero .binary16) f16ToBool ∧
    ∀ signed, (∀ width ∈ [8, 16, 32],
        GivesBoolean width (fun bits => integerValue signed width bits = 0) integerToBool) ∧
      GivesBoolean 64 (fun bits => integerValue signed 64 bits = 0) integer64ToBool := by
  refine ⟨?_, ?_, fun signed => ⟨?_, ?_⟩⟩
  · refine givesBoolean_of (fun bits => UInt32.ofNat bits &&& 0x7fffffff) (fun bits _ => rfl)
      (fun bits h => ?_)
    rw [meansZero_iff .binary32 rfl (by decide) bits h, ← UInt32.toNat_inj,
      toNat_and_mask _ 31 _ rfl, toNat_ofNat_lt h]
    rfl
  · refine givesBoolean_of (fun bits => UInt32.ofNat bits &&& 0x7fff) (fun bits _ => rfl)
      (fun bits h => ?_)
    rw [meansZero_iff .binary16 rfl (by decide) bits h, ← UInt32.toNat_inj,
      toNat_and_mask _ 15 _ rfl, toNat_ofNat_lt (lt_trans h (by decide))]
    rfl
  · intro width member
    have le : width ≤ 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member; omega
    refine givesBoolean_of (fun bits => UInt32.ofNat bits)
      (fun bits _ => by unfold inputWords; rw [ite_eq_left le]; rfl) (fun bits h => ?_)
    rw [integerValue_eq_zero_iff signed width bits h, ← UInt32.toNat_inj,
      toNat_ofNat_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right two_pos le))]
    rfl
  · refine givesBoolean_of
      (fun bits => UInt32.ofNat bits ||| UInt32.ofNat (bits / 2 ^ 32)) (fun bits _ => rfl)
      (fun bits h => ?_)
    rw [integerValue_eq_zero_iff signed 64 bits h, ← UInt32.toNat_inj, UInt32.toNat_or,
      UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_zero, Nat.or_eq_zero_iff]
    omega
