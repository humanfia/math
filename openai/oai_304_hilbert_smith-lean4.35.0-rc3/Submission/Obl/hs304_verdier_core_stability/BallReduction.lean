import Submission.Obl.hs304_verdier_core_stability.PolyhedronReduction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_verdier_core_stability

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors
open scoped ZeroObject

noncomputable section

local instance ballReductionDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance ballReductionTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance ballReductionTestRetracts (X : TopCat.{0}) : (testObjects X).IsStableUnderRetracts := by
  dsimp [testObjects]
  infer_instance
local instance ballReductionLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

/-- Constant closed-ball direct images, as actual objects of the ambient category. -/
def ballImages (X : TopCat.{0}) : ObjectProperty (Ambient X) := fun A =>
  A = 0 ∨ ∃ (n : ℕ) (f : C((TestSpace.closedBall n).top, X)),
    Nonempty (A ≅ (derivedPush (TopCat.ofHom f)).obj
      (realConstantComplex (TestSpace.closedBall n).top))

/-- Once compact polyhedral sources are built from closed balls, proper
comparison and exact thick closure give the required duality stability. -/
theorem core_stability_of_ball_images {j : ℕ}
    (L : ∀ X : TestSpace, LocalCategoryData X) (M : LocalTheory j L)
    (v : ∀ n : ℕ, TestCategory (TestSpace.closedBall n).top)
    (vIso : ∀ n : ℕ, (v n).obj ≅ realConstantComplex (TestSpace.closedBall n).top)
    (hspan : ∀ X : TestSpace, generators X.top ≤ (ballImages X.top).triangEnvelope)
    (hdual : ∀ n : ℕ, testObjects (TestSpace.closedBall n).top
      ((M.duality (TestSpace.closedBall n)).obj
        ((coreToLocal (L (TestSpace.closedBall n))).obj (v n))).obj)
    (X : TestSpace) (A : TestCategory X.top) :
    testObjects X.top ((M.duality X).obj ((coreToLocal (L X)).obj A)).obj := by
  let Q := ambientDualCoreObjects (L X) (M.duality X)
  letI : Q.IsTriangulated := ambientDualCoreObjects_triangulated (L X) _ (M.exact X)
  letI : Q.IsStableUnderRetracts := ambientDualCoreObjects_retracts (L X) (M.duality X)
  have hb : ballImages X.top ≤ Q := by
    intro B hB
    rcases hB with rfl | ⟨n, f, ⟨e⟩⟩
    · exact Q.prop_zero
    · let Y := TestSpace.closedBall n
      let V := (coreToLocal (L Y)).obj (v n)
      haveI : T2Space X.top := testSpace_t2 X
      haveI : CompactSpace Y.top := by
        change CompactSpace ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        infer_instance
      have hf : IsProperMap f := f.continuous.isProperMap
      refine ⟨(M.proper Y X f hf).functor.obj V,
        proper_dual_test M Y X f hf V (hdual n), ⟨?_⟩⟩
      exact (M.properUnderlying Y X f hf).app V ≪≫
        (derivedPush (TopCat.ofHom f)).mapIso (vIso n) ≪≫ e.symm
  have hgen : generators X.top ≤ Q :=
    (hspan X).trans ((ObjectProperty.triangEnvelope_le_iff _).mpr hb)
  exact (ambientDualCoreObjects_iff (L X) (M.duality X)
    ((coreToLocal (L X)).obj A)).mp
      ((ObjectProperty.triangEnvelope_le_iff _).mpr hgen A.obj A.property)

end

end Submission.Obl.hs304_verdier_core_stability
