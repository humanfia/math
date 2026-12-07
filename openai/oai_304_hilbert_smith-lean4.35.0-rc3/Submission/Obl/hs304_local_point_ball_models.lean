import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_local_point_ball_models.ModelsFromCostalk
import Submission.Obl.hs304_local_point_ball_models.NumericalOrigin
import Submission.Obl.hs304_local_point_ball_models.NumericalBall

set_option autoImplicit false
set_option linter.unusedVariables false

/-!
# Literal constant point and ball models for a normalized local theory

The actual Euclidean origin and compact-ball costalk calculations feed the
point normalization and stalk/costalk duality. Scalar rigidity on connected
charts and the etale covering identify the sole interior cohomology sheaf
with the actual constant sheaf, including dimension zero and negative shifts.
-/

theorem Submission.hs304_local_point_ball_models : ∀ j:ℕ,match Submission.Lib.HS304SheafWitt.TestSpace.point with|p=>match Submission.Lib.HS304SheafWitt.TestSpace.closedBall with|B=>match Submission.Lib.HS304SheafWitt.TestSpace.sphere with|Q=>match Submission.Lib.HS304SheafWitt.TestSpace with|T=>match Submission.Lib.HS304SheafWitt.TestCategory with|C=>match Submission.Lib.HS304SheafWitt.testInclusion with|i=>match Submission.Lib.HS304SheafWitt.realConstantComplex with|k=>match Submission.Lib.HS304SheafWitt.cohomologySheaf with|h=>match Submission.Lib.HS304SheafWitt.onBallInterior with|b=>(@id (_→_→_→Prop) (fun [_T:∀ X:TopCat.{0},(Submission.Lib.HS304SheafWitt.testObjects X).IsTriangulated] [_L:∀ X:TopCat.{0},CategoryTheory.Linear ℝ (C X)] [_U:∀(X:T) (L:Submission.Lib.HS304SheafWitt.LocalCategoryData X),L.objects.IsTriangulated]=>∀ (l:∀ X:T,Submission.Lib.HS304SheafWitt.LocalCategoryData X) (m:Submission.Lib.HS304SheafWitt.LocalTheory j l),Nonempty (Σ' (x:C p.top),(Σ' (_:(i p.top).obj x≅k p.top),(Σ' (_:(m.duality p).obj ((Submission.Lib.HS304SheafWitt.coreToLocal (l p)).obj x)≅((Submission.Lib.HS304SheafWitt.coreToLocal (l p)).obj x)⟦(-(2*j+3:ℤ))⟧),(Σ' (v:∀ n:ℕ,C (B n).top),(Σ' (_:∀ n:ℕ,(i (B n).top).obj (v n)≅k (B n).top),(Σ' (_:∀(n:ℕ) (r:ℤ),r≠(2*j+3:ℤ)-n→CategoryTheory.Limits.IsZero (h (B n).top (((m.duality (B n)).obj ((Submission.Lib.HS304SheafWitt.coreToLocal (l (B n))).obj (v n))).obj) r)),(Σ' (_:∀ n:ℕ,Nonempty (b n (h (B n).top (((m.duality (B n)).obj ((Submission.Lib.HS304SheafWitt.coreToLocal (l (B n))).obj (v n))).obj) ((2*j+3:ℤ)-n))≅b n (Submission.Lib.HS304SheafWitt.realConstant (B n).top))),∀(n:ℕ) (z:(B n).top),z.val ∈ Metric.sphere (0:EuclideanSpace ℝ (Fin n)) 1→CategoryTheory.Limits.IsZero (Submission.Lib.HS304SheafWitt.sheafStalk (B n).top (h (B n).top (((m.duality (B n)).obj ((Submission.Lib.HS304SheafWitt.coreToLocal (l (B n))).obj (v n))).obj) ((2*j+3:ℤ)-n)) z))))))))) Submission.Lib.HS304SheafWitt.testObjects_triangulated Submission.Lib.HS304SheafWitt.testLinear (fun _ L=>L.triangulated)) := by
  exact Submission.Obl.hs304_local_point_ball_models.point_ball_models_of_costalks
    Submission.Obl.hs304_local_point_ball_models.NumericalOrigin.hs304_euclidean_origin_costalk
    Submission.Obl.hs304_local_point_ball_models.NumericalBall.hs304_closed_ball_costalk_vanishing
