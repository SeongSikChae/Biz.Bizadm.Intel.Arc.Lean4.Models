import ArcModel.Shape
import Theorems.R01R3

open ArcModel

theorem elementCount_scalar : elementCount [] = 1 := rfl

theorem elementCount_empty : elementCount [2, 0, 3] = 0 := rfl

theorem inBounds_iff (shape : Shape) (index : Index) :
    InBounds shape index ↔ index.length = shape.length ∧ ∀ p ∈ index.zip shape, p.1 < p.2 := by
  induction shape generalizing index with
  | nil => cases index <;> simp [InBounds]
  | cons size sizes ih =>
    cases index with
    | nil => simp [InBounds]
    | cons coordinate coordinates => simp [InBounds, ih, List.zip_cons_cons, and_left_comm]

theorem inBounds_count (shape : Shape) :
    ∃ indices : List Index, indices.length = elementCount shape ∧ indices.Nodup ∧
      ∀ index, index ∈ indices ↔ InBounds shape index := by
  obtain ⟨positions, indices⟩ := «R01-R3» shape
  refine ⟨(List.range (elementCount shape)).map (denseIndex shape), by simp, ?_, fun index => ?_⟩
  · refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ List.nodup_range)
    intro first second firstMember secondMember differ equal
    apply differ
    rw [← (indices first (List.mem_range.1 firstMember)).2,
      ← (indices second (List.mem_range.1 secondMember)).2, equal]
  · rw [List.mem_map]
    constructor
    · rintro ⟨position, member, rfl⟩
      exact (indices position (List.mem_range.1 member)).1
    · intro inBounds
      exact ⟨densePosition shape index, List.mem_range.2 (positions index inBounds).1,
        (positions index inBounds).2⟩
