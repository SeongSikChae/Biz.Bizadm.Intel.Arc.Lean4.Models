module

public import Numeric.Relation

@[expose] public section

/-! The result chosen by the model is one of the allowed results, for every rule. -/

namespace ArcModel

namespace Allowed

def HasChoice (allowed : Allowed) : Prop :=
  allowed.anything = true ∨ allowed.nan.isSome = true ∨ allowed.bits ≠ []

theorem isNaN_nanMagnitude (name : FloatName) :
    name.format.IsNaN (UInt64.ofNat name.format.nanMagnitude).toNat := by
  cases name <;> decide

theorem accepts_choose {allowed : Allowed} (h : allowed.HasChoice) :
    allowed.Accepts allowed.choose := by
  obtain ⟨bits, nan, anything⟩ := allowed
  cases bits with
  | cons head tail => exact .inr (.inr ⟨head, by simp, rfl⟩)
  | nil =>
    cases nan with
    | some name => exact .inr (.inl ⟨name, by simp, isNaN_nanMagnitude name⟩)
    | none => exact .inl (by simpa [HasChoice] using h)

theorem HasChoice.append {left : Allowed} (h : left.HasChoice) (right : Allowed) :
    (left.append right).HasChoice := by
  obtain ⟨bits, nan, anything⟩ := left
  rcases h with h | h | h
  · exact .inl (by simp_all [Allowed.append])
  · refine .inr (.inl ?_)
    cases nan <;> simp_all [Allowed.append]
  · exact .inr (.inr (by simp_all [Allowed.append]))

end Allowed

theorem FloatFormat.allowedRoundings_ne_nil (format : FloatFormat) (rule : Rule) (negative : Bool)
    (mantissa : Nat) (exponent : Int) :
    format.allowedRoundings rule negative mantissa exponent ≠ [] := by
  obtain ⟨rounding, _, _, _, result, _, _, _, _, _⟩ := rule
  unfold FloatFormat.allowedRoundings
  cases rounding <;> cases result <;> simp only [] <;> repeat' split
  all_goals simp [FloatFormat.zeros]

theorem hasChoice_allowedFloats (rule : Rule) (name target : FloatName) (negative : Bool)
    (mantissa : Nat) (exponent : Int) :
    (allowedFloats rule name target negative mantissa exponent).HasChoice :=
  .inr (.inr (by simp [allowedFloats, FloatFormat.allowedRoundings_ne_nil]))

theorem hasChoice_allowedIntegers (rule : Rule) (signed : Bool) (width : Nat) (value : Int) :
    (allowedIntegers rule signed width value).HasChoice := by
  unfold allowedIntegers
  split
  · simp [Allowed.HasChoice]
  · cases rule.outOfRange <;> simp only [] <;> repeat' split
    all_goals simp [Allowed.HasChoice]

theorem hasChoice_allowedNumbers (rule : Rule) (target : NumberType) (negative : Bool)
    (mantissa : Nat) (exponent : Int) :
    (allowedNumbers rule target negative mantissa exponent).HasChoice := by
  cases target with
  | float name =>
    simp only [allowedNumbers]
    generalize rule.narrowings = narrowings
    have start := hasChoice_allowedFloats rule (rule.through.getD name) name
      (negative && !(rule.addsZero && mantissa == 0)) mantissa exponent
    revert start
    generalize allowedFloats rule (rule.through.getD name) name _ mantissa exponent = first
    induction narrowings generalizing first with
    | nil => exact id
    | cons _ _ ih => exact fun start => ih _ (start.append _)
  | integer signed width =>
    simp only [allowedNumbers]
    split
    · exact hasChoice_allowedIntegers ..
    all_goals exact (hasChoice_allowedIntegers ..).append _
  | boolean => simp [allowedNumbers, Allowed.HasChoice]

theorem hasChoice_allowedResults (rule : Rule) (source target : NumberType) (bits : Nat) :
    (allowedResults rule source target bits).HasChoice := by
  unfold allowedResults
  split
  · split
    · exact .inl rfl
    · cases target <;> simp only [allowedNaN] <;> try split
      all_goals simp [Allowed.HasChoice]
  · split
    · exact .inl rfl
    · cases target <;> simp only [allowedInfinity] <;> try split
      all_goals simp [Allowed.HasChoice]
  · dsimp only
    split
    · exact ((hasChoice_allowedNumbers ..).append _).append _
    · exact hasChoice_allowedNumbers ..

theorem CaseInput.satisfies_model {cases : Array Case} (input : CaseInput cases) :
    input.Satisfies input.model := by
  refine ⟨rfl, rfl, fun i below => ?_⟩
  have element : input.model.tensor.words.getD i 0 = (input.allowed i).choose := by
    simp [CaseInput.model, Array.getD, below]
  rw [element]
  exact Allowed.accepts_choose (hasChoice_allowedResults ..)

end ArcModel
