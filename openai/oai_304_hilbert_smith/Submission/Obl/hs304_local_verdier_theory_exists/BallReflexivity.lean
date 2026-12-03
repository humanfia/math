import Submission.Obl.hs304_local_verdier_theory_exists.ReflexiveFunctor
import Submission.Obl.hs304_semialgebraic_sphere_duality.ThickClosure
import Submission.Obl.hs304_verdier_core_stability.BallSpan
import Submission.Obl.hs304_verdier_core_stability.ClosedUnion

/-! Test reflexivity reduces to closed balls and the actual proper comparisons. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304CategoricalForms.Biduality

noncomputable section

local instance ballReflexiveDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance ballReflexiveLocalTriangulated {X : TestSpace} (B : LocalCategoryData X) : B.objects.IsTriangulated := B.triangulated
local instance ballReflexiveLocalRetracts {X : TestSpace} (B : LocalCategoryData X) : B.objects.IsStableUnderRetracts := B.retracts

/-- The literal real constant closed-ball object in any local category. -/
def ballConstantLocal (B : ∀ X : TestSpace, LocalCategoryData X) (n : ℕ) :
    LocalCategory (B (TestSpace.closedBall n)) :=
  (coreToLocal (B (TestSpace.closedBall n))).obj
    ⟨realConstantComplex (TestSpace.closedBall n).top,
      Submission.Obl.hs304_verdier_core_stability.ball_constant_test n⟩

/-- Proper comparison and reflexivity on constant balls imply reflexivity
of every fixed compact-polyhedral test object. The polyhedral reduction is
accepted o182's closed-union descent, not an additional geometric premise. -/
theorem testReflexive_of_balls
    (B : ∀ X : TestSpace, LocalCategoryData X)
    (D : ∀ X : TestSpace,
      Submission.Lib.HS304CategoricalForms.Biduality (LocalCategory (B X)))
    [∀ X : TestSpace, (D X).reflexive.IsTriangulated]
    (F : ∀ (n : ℕ) (X : TestSpace) (f : C((TestSpace.closedBall n).top, X.top)),
      BidualityFunctor (D (TestSpace.closedBall n)) (D X))
    (underlying : ∀ (n : ℕ) (X : TestSpace) (f : C((TestSpace.closedBall n).top, X.top)),
      (F n X f).functor ⋙ localInclusion (B X) ≅
        localInclusion (B (TestSpace.closedBall n)) ⋙ derivedPush (TopCat.ofHom f))
    (hball : ∀ n : ℕ, (D (TestSpace.closedBall n)).reflexive (ballConstantLocal B n))
    (X : TestSpace) (A : TestCategory X.top) :
    (D X).reflexive ((coreToLocal (B X)).obj A) := by
  let P := (D X).reflexive.map (localInclusion (B X))
  letI : P.IsStableUnderRetracts :=
    Submission.Obl.hs304_semialgebraic_sphere_duality.subcategory_map_retracts
      (B X).objects (D X).reflexive
  letI : P.IsTriangulated := by dsimp [P]; infer_instance
  have hb : Submission.Obl.hs304_verdier_core_stability.ballImages X.top ≤ P := by
    intro Y hY
    rcases hY with rfl | ⟨n, f, ⟨e⟩⟩
    · exact P.prop_zero
    · exact ⟨(F n X f).functor.obj (ballConstantLocal B n),
        (F n X f).preserves_reflexive _ (hball n),
        ⟨(underlying n X f).app (ballConstantLocal B n) ≪≫ e.symm⟩⟩
  have hMV : Submission.Obl.hs304_verdier_core_stability.ClosedUnionCondition := by
    intro Y _ Q _ _
    exact Submission.Obl.hs304_verdier_core_stability.closed_union_constant_descent Y Q
  have hgen : generators X.top ≤ P :=
    (Submission.Obl.hs304_verdier_core_stability.generators_ball_envelope hMV X).trans
      ((ObjectProperty.triangEnvelope_le_iff _).mpr hb)
  obtain ⟨Y, hY, ⟨e⟩⟩ := (ObjectProperty.triangEnvelope_le_iff _).mpr hgen A.obj A.property
  exact (D X).reflexive.prop_of_iso (ObjectProperty.isoMk (B X).objects e) hY

end
end Submission.Obl.hs304_local_verdier_theory_exists
