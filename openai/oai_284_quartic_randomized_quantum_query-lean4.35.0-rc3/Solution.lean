import ChallengeDeps
import Submission

open QueryComplexity

theorem theorem_1_1_lower :
    ∀ α : ℝ, α < 4 → ∀ C : ℝ,
      ∃ (n : ℕ) (f : BoolFun n), 1 ≤ n ∧ C * (1 + (Q f : ℝ)) ^ α < (R f : ℝ) := by
  exact Submission.theorem_1_1_lower
