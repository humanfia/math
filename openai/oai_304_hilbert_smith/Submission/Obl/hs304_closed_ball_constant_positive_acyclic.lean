import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_closed_ball_constant_positive_acyclic.BallApplication
import Submission.Obl.hs304_closed_ball_constant_positive_acyclic.ResolutionZeros
set_option linter.unusedVariables false

/-!
# `Submission.hs304_closed_ball_constant_positive_acyclic`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_closed_ball_constant_positive_acyclic`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_closed_ball_constant_positive_acyclic/`
belong to this obligation.
-/

theorem Submission.hs304_closed_ball_constant_positive_acyclic : ∀ (n : ℕ) (t : ℤ), 0 < t → Subsingleton ((Submission.Lib.HS304SheafWitt.realConstantComplex (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top) ⟶ (Submission.Lib.HS304SheafWitt.realConstantComplex (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top)⟦t⟧) := by
  intro n t ht
  let R := CategoryTheory.InjectiveResolution.of
    (Submission.Lib.HS304SheafWitt.realConstant
      (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top)
  exact Submission.Obl.hs304_closed_ball_constant_positive_acyclic.closed_ball_constant_positive_acyclic_of_zeroCocycles
    n R (Submission.Obl.hs304_closed_ball_constant_positive_acyclic.resolution_zeroCocyclesNearConnected
      (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top R) t ht
