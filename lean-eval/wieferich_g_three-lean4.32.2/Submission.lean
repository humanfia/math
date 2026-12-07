import ChallengeDeps
import Submission.Helpers
import Submission.UpperBound

open LeanEval.NumberTheory

namespace Submission

theorem wieferich_g_three :
    (∀ n : ℕ, IsSumOfCubes 9 n) ∧ ∃ n : ℕ, ¬ IsSumOfCubes 8 n := by
  exact ⟨Submission.UpperBound.everyNatIsSumOfNineCubes,
    Submission.Helpers.exists_not_isSumOfCubes_eight⟩

end Submission
