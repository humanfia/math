import ChallengeDeps

namespace Submission.Helpers

/-- The comparison used by `minRearrange`'s sort, elaborated in the same
environment as `ChallengeDeps` so that its decidability instance agrees. -/
def LexLEB (p q : Nat × Nat) : Bool :=
  p = q ∨ Prod.Lex (· < ·) (· < ·) p q

end Submission.Helpers
