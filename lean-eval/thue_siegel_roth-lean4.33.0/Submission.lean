import ChallengeDeps
import Submission.Helpers
import Submission.Roth.Finiteness

open LeanEval.NumberTheory.ThueSiegelRothProblem
open Real

namespace Submission

theorem thueSiegelRoth (x : ℝ) (h_irr : Irrational x)
    (h_alg : IsAlgebraic ℤ x) : IsDiophantine x := by
  apply Submission.Helpers.isDiophantine_of_finite_approximation_pairs x h_irr
  intro epsilon h_epsilon
  exact Submission.Roth.roth_finite_approximation_pairs
    x h_irr h_alg epsilon h_epsilon

end Submission
