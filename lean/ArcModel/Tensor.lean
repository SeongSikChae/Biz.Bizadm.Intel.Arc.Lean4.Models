module

public import ArcModel.Shape

@[expose] public section

namespace ArcModel

/-- A tensor holds the bit patterns of its elements in the order given by `densePosition`. -/
structure Tensor (Word : Type) where
  shape : Shape
  words : Array Word
  size_eq : words.size = elementCount shape

end ArcModel
