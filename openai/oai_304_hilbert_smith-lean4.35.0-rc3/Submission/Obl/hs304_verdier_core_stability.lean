import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_verdier_core_stability.ModelReduction
import Submission.Obl.hs304_verdier_core_stability.RelativeBall
import Submission.Obl.hs304_verdier_core_stability.BallSpan
import Submission.Obl.hs304_verdier_core_stability.ClosedUnion
set_option linter.unusedVariables false

/-!
# `Submission.hs304_verdier_core_stability`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_verdier_core_stability`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_verdier_core_stability/`
belong to this obligation.
-/

theorem Submission.hs304_verdier_core_stability : ∀ j:ℕ,match Submission.Lib.HS304SheafWitt.TestSpace.point with|p=>match Submission.Lib.HS304SheafWitt.TestSpace.closedBall with|B=>match Submission.Lib.HS304SheafWitt.TestSpace.sphere with|Q=>match Submission.Lib.HS304SheafWitt.TestSpace with|T=>match Submission.Lib.HS304SheafWitt.TestCategory with|C=>match Submission.Lib.HS304SheafWitt.testInclusion with|i=>match Submission.Lib.HS304SheafWitt.realConstantComplex with|k=>match Submission.Lib.HS304SheafWitt.cohomologySheaf with|h=>match Submission.Lib.HS304SheafWitt.onBallInterior with|b=>(@id (_→_→_→Prop) (fun [_T:∀ X:TopCat.{0},(Submission.Lib.HS304SheafWitt.testObjects X).IsTriangulated] [_L:∀ X:TopCat.{0},CategoryTheory.Linear ℝ (C X)] [_U:∀(X:T) (L:Submission.Lib.HS304SheafWitt.LocalCategoryData X),L.objects.IsTriangulated]=>∀ (l:∀ X:T,Submission.Lib.HS304SheafWitt.LocalCategoryData X) (m:Submission.Lib.HS304SheafWitt.LocalTheory j l) (v:∀ n:ℕ,C (B n).top) (_vIso:∀ n:ℕ,(i (B n).top).obj (v n)≅k (B n).top),(∀(n:ℕ) (r:ℤ),r≠(2*j+3:ℤ)-n→CategoryTheory.Limits.IsZero (h (B n).top (((m.duality (B n)).obj ((Submission.Lib.HS304SheafWitt.coreToLocal (l (B n))).obj (v n))).obj) r))→(∀ n:ℕ,Nonempty (b n (h (B n).top (((m.duality (B n)).obj ((Submission.Lib.HS304SheafWitt.coreToLocal (l (B n))).obj (v n))).obj) ((2*j+3:ℤ)-n))≅b n (Submission.Lib.HS304SheafWitt.realConstant (B n).top)))→(∀(n:ℕ) (z:(B n).top),z.val ∈ Metric.sphere (0:EuclideanSpace ℝ (Fin n)) 1→CategoryTheory.Limits.IsZero (Submission.Lib.HS304SheafWitt.sheafStalk (B n).top (h (B n).top (((m.duality (B n)).obj ((Submission.Lib.HS304SheafWitt.coreToLocal (l (B n))).obj (v n))).obj) ((2*j+3:ℤ)-n)) z))→∀(X:T) (A:C X.top),Submission.Lib.HS304SheafWitt.testObjects X.top ((m.duality X).obj ((Submission.Lib.HS304SheafWitt.coreToLocal (l X)).obj A)).obj) Submission.Lib.HS304SheafWitt.testObjects_triangulated Submission.Lib.HS304SheafWitt.testLinear (fun _ L=>L.triangulated)) := by
  intro j
  dsimp only [id]
  intro L M v vIso hc hi hb X A
  have hMV : Submission.Obl.hs304_verdier_core_stability.ClosedUnionCondition := by
    intro Y _ P _ _
    exact Submission.Obl.hs304_verdier_core_stability.closed_union_constant_descent Y P
  exact Submission.Obl.hs304_verdier_core_stability.core_stability_of_ball_calculations
    (Submission.Obl.hs304_verdier_core_stability.generators_ball_envelope hMV)
    Submission.Obl.hs304_verdier_core_stability.relative_ball_test
    L M v vIso hc hi hb X A
