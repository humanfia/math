import Submission.Escalator.DeterminantThreeClassification
import Submission.Escalator.OneTwoFiveEvenArithmetic
import Submission.Escalator.SevenAdicArithmetic

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem

namespace Submission.Escalator

open Submission.Helpers

theorem universal_of_critical {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hQ : Q.PosDef) (hcritical : ∀ k : ℤ, k ∈ criticalValues → Represents Q k) :
    IsUniversal Q := by
  exact universal_of_critical_and_kaplansky_criterion hQ hcritical
    oneOneThree_regular sevenAdicTableOne_engine sevenAdic_kaplansky_criterion
    oneTwoFive_regular

end Submission.Escalator
