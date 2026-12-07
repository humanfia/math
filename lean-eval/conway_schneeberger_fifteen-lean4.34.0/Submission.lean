import ChallengeDeps
import Submission.Escalator.Complete

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem

namespace Submission

theorem conway_schneeberger_fifteen {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℤ)
    (hpos : Q.PosDef) :
    IsUniversal Q ↔ ∀ k ∈ Finset.Icc (1 : ℤ) 15, Represents Q k := by
  constructor
  · exact Helpers.universal_represents_Icc
  · intro hsmall
    exact Escalator.universal_of_critical hpos
      (Helpers.represents_critical_of_Icc hsmall)

end Submission
