module

@[expose] public section

namespace ArcModel

/-- Sizes of the dimensions, outermost first. A scalar has the empty shape. -/
abbrev Shape := List Nat

/-- One coordinate per dimension, outermost first. -/
abbrev Index := List Nat

def elementCount (shape : Shape) : Nat := shape.prod

/-- `index` has as many coordinates as `shape` has dimensions, and each lies below its size. -/
def InBounds : Shape → Index → Prop
  | [], [] => True
  | size :: sizes, coordinate :: coordinates => coordinate < size ∧ InBounds sizes coordinates
  | _, _ => False

/-- Position of an element when the last dimension is contiguous and no gaps are left. -/
def densePosition : Shape → Index → Nat
  | _ :: sizes, coordinate :: coordinates =>
    coordinate * elementCount sizes + densePosition sizes coordinates
  | _, _ => 0

/-- Index of the element stored at `position` by `densePosition`. -/
def denseIndex : Shape → Nat → Index
  | [], _ => []
  | _ :: sizes, position =>
    position / elementCount sizes :: denseIndex sizes (position % elementCount sizes)

end ArcModel
