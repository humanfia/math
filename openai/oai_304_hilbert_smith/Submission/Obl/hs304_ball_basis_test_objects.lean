import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_ball_basis_test_objects.Geometry
import Submission.Obl.hs304_ball_basis_test_objects.FreeOpenExtension
set_option linter.unusedVariables false

/-!
# `Submission.hs304_ball_basis_test_objects`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_ball_basis_test_objects`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_ball_basis_test_objects/`
belong to this obligation.
-/

theorem Submission.hs304_ball_basis_test_objects : ∀ n:ℕ,match (fun U => ∃ (c:EuclideanSpace ℝ (Fin n)) (r:ℝ),0 < r ∧ Metric.closedBall c r ⊆ Metric.ball 0 1 ∧ (U:Set (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top) = (Subtype.val:(Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top → EuclideanSpace ℝ (Fin n)) ⁻¹' Metric.ball c r:CategoryTheory.ObjectProperty (TopologicalSpace.Opens (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top)) with | P => match (CategoryTheory.Functor.comp ((CategoryTheory.Functor.comp (CategoryTheory.ObjectProperty.ι P) ((CategoryTheory.Functor.comp ((CategoryTheory.Functor.comp (CategoryTheory.yoneda) ((CategoryTheory.Functor.whiskeringRight (TopologicalSpace.Opens (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top)ᵒᵖ (Type 0) (ModuleCat.{0} ℝ)).obj (ModuleCat.free ℝ)))) (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top) (ModuleCat.{0} ℝ)))))) (@DerivedCategory.Plus.singleFunctor (Submission.Lib.HS304SheafWitt.RealSheaf (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top) _ _ (Submission.Lib.HS304SheafWitt.derivedChoice (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top) 0)) with | J => ∀ V:(CategoryTheory.ObjectProperty.FullSubcategory P),Submission.Lib.HS304SheafWitt.testObjects (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top (J.obj V) := by
  intro n
  dsimp only
  intro V
  obtain ⟨c, r, hr, hc, hU⟩ := V.property
  exact Submission.Obl.hs304_ball_basis_test_objects.freeOpenSheaf_test_of_smallBall
    n V.obj c r hr hc hU
