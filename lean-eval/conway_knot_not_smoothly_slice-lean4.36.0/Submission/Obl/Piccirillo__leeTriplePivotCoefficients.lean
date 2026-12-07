import Mathlib
import ChallengeDeps
import Submission.Lib.LeeTriple
import Submission.Obl.Piccirillo__leeTriplePivotCoefficients.Pivots

theorem Submission.Piccirillo.leeTriplePivotCoefficients :
    ∀ b : Submission.Lib.LeeTriple.Front, b.Valid → Nonempty b.Pivots :=
  Submission.Obl.Piccirillo__leeTriplePivotCoefficients.TriplePivot.front_pivots
