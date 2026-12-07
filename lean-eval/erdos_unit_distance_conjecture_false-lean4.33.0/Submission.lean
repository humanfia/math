import ChallengeDeps
import Submission.Helpers
import Submission.Tower.CyclotomicObstructionMain

open LeanEval.Combinatorics

namespace Submission

theorem erdos_unit_distance_conjecture_false :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧ (n : ℝ) ^ (1 + δ) ≤ (unitDist P : ℝ) := by
  exact Tower.erdos_unit_distance_of_cyclotomic_obstruction

end Submission
