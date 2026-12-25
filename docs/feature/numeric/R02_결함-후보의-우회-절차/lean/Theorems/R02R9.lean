module

public import Workaround.RandomWord

@[expose] public section

open ArcModel Workaround

/-- At a fixed position, seeds and random words match one to one. -/
theorem «R02-R9» : ∀ position : UInt32, ∃ random : UInt32 → UInt32,
    Function.Bijective random ∧ ∀ seed, randomWord.run [seed, position] = some [random seed] := by
  intro position
  refine ⟨fun seed => scrambleWord (scrambleWord seed + position),
    bijective_of_injective fun first second equal => ?_, fun seed => run_randomWord seed position⟩
  exact injective_scrambleWord (by simpa using injective_scrambleWord equal)
