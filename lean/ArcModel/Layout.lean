module

public import ArcModel.Shape

@[expose] public section

namespace ArcModel

/-- Placement of a tensor by the position of its first element and one step per dimension, both
counted in elements. A step may be zero or negative. -/
structure Layout where
  shape : Shape
  offset : Int
  strides : List Int
  strides_length : strides.length = shape.length

/-- Position of the element at an index that is in bounds for `layout.shape`. -/
def Layout.position (layout : Layout) (index : Index) : Int :=
  layout.offset +
    (List.zipWith (fun (coordinate : Nat) (stride : Int) => (coordinate : Int) * stride)
      index layout.strides).sum

end ArcModel
