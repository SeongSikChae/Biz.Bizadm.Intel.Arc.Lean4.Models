module

public import Workaround.RandomWord

@[expose] public section

open ArcModel Workaround

/-- For a fixed seed, positions and random words match one to one. -/
theorem «R02-R10» : ∀ seed : UInt32, ∃ random : UInt32 → UInt32,
    Function.Bijective random ∧
      ∀ position, randomWord.run [seed, position] = some [random position] := by
  intro seed
  refine ⟨fun position => scrambleWord (scrambleWord seed + position),
    bijective_of_injective fun first second equal => ?_, run_randomWord seed⟩
  simpa using injective_scrambleWord equal
