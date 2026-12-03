import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_ball_dual_constant_envelope.BallDual
set_option linter.unusedVariables false

/-!
# `Submission.hs304_ball_dual_constant_envelope`

The proof is the compact-ball dual normal form of
`Submission.Obl.hs304_ball_dual_constant_envelope.BallDual`, written by
session x0636 on o172 (branch x0636 of o172, commit b50407b and its successor),
from the three pinned ball fields of `Geometry`.
-/

theorem Submission.hs304_ball_dual_constant_envelope : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j) [_inst : ∀ X : TopCat.{0}, CategoryTheory.ObjectProperty.IsTriangulated (Submission.Lib.HS304SheafWitt.testObjects X)], ∀ (n : ℕ) (i : ContinuousMap ↥{x : (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top | x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top), (∀ x, i x = x.val) → (CategoryTheory.ObjectProperty.triangEnvelope (fun A : Submission.Lib.HS304SheafWitt.Ambient (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top => A = Submission.Lib.HS304SheafWitt.realConstantComplex (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top ∨ A = (Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom i)).obj (Submission.Lib.HS304SheafWitt.realConstantComplex (TopCat.of ↥{x : (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top | x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1})))) ((Submission.Lib.HS304SheafWitt.testInclusion (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top).obj ((T.duality (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n)).obj (T.ballObject n))) := by
  intro j T _inst n i hi
  have hi' : i = ⟨Subtype.val, continuous_subtype_val⟩ := ContinuousMap.ext hi
  subst hi'
  exact Submission.Obl.hs304_ball_dual_constant_envelope.ballDual_mem_envelope T n
