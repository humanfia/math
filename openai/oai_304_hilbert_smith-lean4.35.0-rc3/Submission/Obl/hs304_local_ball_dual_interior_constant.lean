import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.InteriorDirect
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin
set_option linter.unusedVariables false

/-!
# `Submission.hs304_local_ball_dual_interior_constant`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_local_ball_dual_interior_constant`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_local_ball_dual_interior_constant/`
belong to this obligation.
-/

theorem Submission.hs304_local_ball_dual_interior_constant : ∀ (j : ℕ) (l : ∀ X : Submission.Lib.HS304SheafWitt.TestSpace, Submission.Lib.HS304SheafWitt.LocalCategoryData X) [_U : ∀ X : Submission.Lib.HS304SheafWitt.TestSpace, (l X).objects.IsTriangulated] (m : Submission.Lib.HS304SheafWitt.LocalTheory j l) (x : Submission.Lib.HS304SheafWitt.TestCategory Submission.Lib.HS304SheafWitt.TestSpace.point.top) (ex : (Submission.Lib.HS304SheafWitt.testInclusion Submission.Lib.HS304SheafWitt.TestSpace.point.top).obj x ≅ Submission.Lib.HS304SheafWitt.realConstantComplex Submission.Lib.HS304SheafWitt.TestSpace.point.top) (ep : (m.duality Submission.Lib.HS304SheafWitt.TestSpace.point).obj ((Submission.Lib.HS304SheafWitt.coreToLocal (l Submission.Lib.HS304SheafWitt.TestSpace.point)).obj x) ≅ ((Submission.Lib.HS304SheafWitt.coreToLocal (l Submission.Lib.HS304SheafWitt.TestSpace.point)).obj x)⟦-(2 * (j : ℤ) + 3)⟧) (v : ∀ n : ℕ, Submission.Lib.HS304SheafWitt.TestCategory (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top) (ev : ∀ n : ℕ, (Submission.Lib.HS304SheafWitt.testInclusion (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top).obj (v n) ≅ Submission.Lib.HS304SheafWitt.realConstantComplex (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top) (hc : ∀ (n : ℕ) (r : ℤ), r ≠ (2 * (j : ℤ) + 3) - (n : ℤ) → CategoryTheory.Limits.IsZero (Submission.Lib.HS304SheafWitt.cohomologySheaf (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top ((m.duality (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n)).obj ((Submission.Lib.HS304SheafWitt.coreToLocal (l (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n))).obj (v n))).obj r)) (n : ℕ), Nonempty (Submission.Lib.HS304SheafWitt.onBallInterior n (Submission.Lib.HS304SheafWitt.cohomologySheaf (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top ((m.duality (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n)).obj ((Submission.Lib.HS304SheafWitt.coreToLocal (l (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n))).obj (v n))).obj ((2 * (j : ℤ) + 3) - (n : ℤ))) ≅ Submission.Lib.HS304SheafWitt.onBallInterior n (Submission.Lib.HS304SheafWitt.realConstant (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top)) := by
  intro j l _U m x ex ep v ev hc n
  exact Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.ballInterior_constant_of_origin_costalk_line
    m x ex ep n
    ((Submission.Lib.HS304SheafWitt.coreToLocal (l _)).obj (v n))
    (ev n) (hc n)
    (Classical.choice
      ((Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.hs304_euclidean_origin_costalk n).2))
