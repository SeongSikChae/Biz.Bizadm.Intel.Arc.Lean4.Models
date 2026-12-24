import ArcModel.Layout

open ArcModel

theorem layoutPosition_eq (layout : Layout) (index : Index) (_ : InBounds layout.shape index) :
    layout.position index =
      layout.offset + (List.zipWith (fun (c : Nat) (s : Int) => (c : Int) * s) index layout.strides).sum :=
  rfl

#guard (Layout.position ⟨[2, 3], 0, [3, 1], rfl⟩ [1, 2]) == 5
#guard (Layout.position ⟨[2, 3], 7, [0, 0], rfl⟩ [1, 2]) == 7
#guard (Layout.position ⟨[2, 3], 5, [-3, 0], rfl⟩ [1, 2]) == 2
#guard (Layout.position ⟨[2, 3], 0, [-3, -1], rfl⟩ [1, 2]) == -5
#guard (Layout.position ⟨[], 4, [], rfl⟩ []) == 4
