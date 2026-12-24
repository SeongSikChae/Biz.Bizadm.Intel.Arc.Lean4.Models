module

@[expose] public section

namespace ArcModel

/-- The judgement on one output element. -/
inductive Verdict where
  | pass
  | mismatch
  /-- The computed interval is too wide to tell whether the result is allowed. -/
  | undecided
deriving DecidableEq

end ArcModel
