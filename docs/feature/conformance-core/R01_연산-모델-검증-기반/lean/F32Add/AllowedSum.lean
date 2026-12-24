module

public import F32Add.Encoding

@[expose] public section

/-! The modelled sum is one of the allowed results. -/

namespace F32Add

open Float.Model Float.Model.UnpackedFloat ArcModel

theorem unpack_isNaN {spec : Format} (bits : BitVec spec.numBits)
    (h : (UnpackedFloat.unpack spec bits).isNaN = true) :
    unpackExponent bits = -1#_ ∧ unpackMantissa bits ≠ 0#_ := by
  unfold UnpackedFloat.unpack at h
  simp only at h
  split at h
  · split at h
    · simp [UnpackedFloat.isNaN] at h
    · constructor <;> assumption
  · split at h
    · split at h <;> simp [UnpackedFloat.isNaN] at h
    · simp [UnpackedFloat.isNaN] at h

theorem isNaN_toBits (value : Float32.Model) (h : value.isNaN = true) :
    Binary32.IsNaN value.toBits := by
  obtain ⟨exponent, fraction⟩ := unpack_isNaN (spec := binary32Format) value.toBits.toBitVec h
  refine ⟨?_, ?_⟩
  · rw [exponentField_eq, exponent]; decide
  · rw [fractionField_eq]
    exact fun zero => fraction (BitVec.eq_of_toNat_eq (by simpa using zero))

theorem isAllowed_addBits (left right : UInt32) : IsAllowed left right (addBits left right) := by
  unfold IsAllowed judgeSum
  dsimp only
  split
  · rename_i nan
    exact isNaN_toBits _ nan
  · rfl

end F32Add

theorem «R01-R18» : ∀ input : F32Add.Input, F32Add.rel input (F32Add.model input) := by
  intro input
  refine ⟨rfl, fun i below => ?_⟩
  have element : (F32Add.model input).words.getD i 0 =
      F32Add.addBits (input.left.words.getD i 0) (input.right.words.getD i 0) := by
    simp [F32Add.model, Array.getD, below]
  rw [element]
  exact F32Add.isAllowed_addBits _ _
