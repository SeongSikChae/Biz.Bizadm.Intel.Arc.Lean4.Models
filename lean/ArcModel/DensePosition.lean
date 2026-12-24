module

public import ArcModel.Shape

@[expose] public section

namespace ArcModel

theorem densePosition_lt : ∀ {shape index}, InBounds shape index →
    densePosition shape index < elementCount shape
  | [], [], _ => by simp [densePosition, elementCount]
  | size :: sizes, coordinate :: coordinates, ⟨below, rest⟩ => by
    have inner := densePosition_lt rest
    have outer : (coordinate + 1) * sizes.prod ≤ size * sizes.prod := Nat.mul_le_mul_right _ below
    rw [Nat.add_mul, Nat.one_mul] at outer
    simp only [densePosition, elementCount, List.prod_cons] at *
    omega

theorem denseIndex_densePosition : ∀ {shape index}, InBounds shape index →
    denseIndex shape (densePosition shape index) = index
  | [], [], _ => rfl
  | size :: sizes, coordinate :: coordinates, ⟨_, rest⟩ => by
    have inner := densePosition_lt rest
    have positive : 0 < elementCount sizes := by omega
    simp only [densePosition, denseIndex]
    rw [Nat.mul_comm coordinate, Nat.mul_add_div positive, Nat.div_eq_of_lt inner, Nat.mul_add_mod,
      Nat.mod_eq_of_lt inner, denseIndex_densePosition rest, Nat.add_zero]

theorem inBounds_denseIndex : ∀ {shape position}, position < elementCount shape →
    InBounds shape (denseIndex shape position) ∧
      densePosition shape (denseIndex shape position) = position
  | [], position, h => by
    simp [elementCount] at h
    simp [InBounds, denseIndex, densePosition, h]
  | size :: sizes, position, h => by
    simp only [elementCount, List.prod_cons] at h
    have positive : 0 < elementCount sizes :=
      Nat.pos_of_ne_zero (by intro zero; simp only [elementCount] at zero; simp [zero] at h)
    have inner := inBounds_denseIndex (shape := sizes) (Nat.mod_lt position positive)
    refine ⟨⟨(Nat.div_lt_iff_lt_mul positive).2 h, inner.1⟩, ?_⟩
    simp only [denseIndex, densePosition, inner.2]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod position _

end ArcModel
