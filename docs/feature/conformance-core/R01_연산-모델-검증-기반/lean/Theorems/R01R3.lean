module

public import ArcModel.DensePosition

@[expose] public section

open ArcModel in
theorem «R01-R3» (shape : Shape) :
    (∀ index, InBounds shape index →
      densePosition shape index < elementCount shape ∧
        denseIndex shape (densePosition shape index) = index) ∧
    (∀ position, position < elementCount shape →
      InBounds shape (denseIndex shape position) ∧
        densePosition shape (denseIndex shape position) = position) :=
  ⟨fun _ h => ⟨densePosition_lt h, denseIndex_densePosition h⟩, fun _ h => inBounds_denseIndex h⟩
