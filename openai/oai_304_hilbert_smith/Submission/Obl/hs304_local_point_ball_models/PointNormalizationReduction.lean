import Submission.Obl.hs304_local_point_ball_models.SingletonSheaves
import Submission.Obl.hs304_local_point_ball_models.PointDualCohomology
import Submission.Obl.hs304_semialgebraic_sphere_duality.SingleTriangles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_point_ball_models

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance pointReductionDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance pointReductionAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X
local instance pointReductionLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- A sole one-dimensional point-cohomology group gives the actual shifted constant complex. -/
def pointDerivedShiftIsoOfStalkCohomology (A : Ambient TestSpace.point.top) (d : ℤ)
    (hz : ∀ q : ℤ, q ≠ d → IsZero (sheafStalk TestSpace.point.top
      (cohomologySheaf TestSpace.point.top A q) ⟨0, rfl⟩))
    (hl : sheafStalk TestSpace.point.top (cohomologySheaf TestSpace.point.top A d)
      ⟨0, rfl⟩ ≃ₗ[ℝ] ℝ) : A ≅ (realConstantComplex TestSpace.point.top)⟦-d⟧ := by
  letI := pointPushPointSubsingleton
  have hq (q : ℤ) (hq : q ≠ d) : IsZero (cohomologySheaf TestSpace.point.top A q) :=
    singletonSheaf_isZero_of_stalk TestSpace.point.top ⟨0, rfl⟩ _ (hz q hq)
  let e := Classical.choice
    (Submission.Obl.hs304_semialgebraic_sphere_duality.plus_iso_single_of_homology A d hq)
  exact e ≪≫ (DerivedCategory.Plus.singleFunctor (RealSheaf TestSpace.point.top) d).mapIso
      (singletonSheafConstantIsoOfStalkLine TestSpace.point.top ⟨0, rfl⟩ _ hl) ≪≫
        (shiftedConstantSingleIso TestSpace.point.top d).symm

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- Point normalization reduces to the literal Euclidean costalk vanishing and top line.
All maps and complexes in the two geometric hypotheses are the actual ambient ones. -/
def pointDualShiftIsoOfEuclideanCostalk
    (x : TestCategory TestSpace.point.top)
    (xi : x.obj ≅ realConstantComplex TestSpace.point.top)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (z : (TestSpace.euclideanOpen (2 * j + 3) U).top)
    (hz : ∀ q : ℤ, q ≠ (2 * j + 3 : ℤ) →
      Subsingleton ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstantComplex TestSpace.point.top) ⟶
          (realConstantComplex (TestSpace.euclideanOpen (2 * j + 3) U).top)⟦q⟧))
    (hl : ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
      (realConstantComplex TestSpace.point.top) ⟶
        (realConstantComplex (TestSpace.euclideanOpen (2 * j + 3) U).top)⟦(2 * j + 3 : ℤ)⟧)
          ≃ₗ[ℝ] ℝ) :
    (M.duality TestSpace.point).obj ((coreToLocal (L TestSpace.point)).obj x) ≅
      ((coreToLocal (L TestSpace.point)).obj x)⟦-(2 * j + 3 : ℤ)⟧ := by
  let P := (coreToLocal (L TestSpace.point)).obj x
  let A := ((M.duality TestSpace.point).obj P).obj
  let d : ℤ := 2 * j + 3
  have hq (q : ℤ) (hq : q ≠ d) :
      IsZero (sheafStalk TestSpace.point.top (cohomologySheaf TestSpace.point.top A q)
        ⟨0, rfl⟩) := by
    let e := pointDualEuclideanCostalkLinearEquiv M x xi U z q
    apply ModuleCat.isZero_iff_subsingleton.mpr
    exact ⟨fun a b => e.injective ((hz q hq).elim _ _)⟩
  let ed : A ≅ (realConstantComplex TestSpace.point.top)⟦-d⟧ :=
    pointDerivedShiftIsoOfStalkCohomology A d hq
      ((pointDualEuclideanCostalkLinearEquiv M x xi U z d).trans hl)
  exact (localInclusion (L TestSpace.point)).preimageIso
    (ed ≪≫ (shiftFunctor _ (-d)).mapIso xi.symm ≪≫
      ((localInclusion (L TestSpace.point)).commShiftIso (-d)).symm.app P)

end

end Submission.Obl.hs304_local_point_ball_models
