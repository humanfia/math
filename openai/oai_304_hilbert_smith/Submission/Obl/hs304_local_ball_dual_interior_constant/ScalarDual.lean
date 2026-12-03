import Submission.Obl.hs304_local_ball_dual_interior_constant.CompactDualHom
import Submission.Obl.hs304_local_ball_dual_interior_constant.ConstantLineHom

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_local_dual_stalk_costalk_zero

noncomputable section

local instance scalarDualDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance scalarDualSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance scalarDualAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X
local instance scalarDualTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Scalar endomorphisms pass through duality and the reconstruction of a
complex from its unique surviving cohomology sheaf. -/
theorem concentratedDual_end_scalar
    {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X : TestSpace) (A : LocalCategory (L X)) (q : ℤ)
    (hc : ∀ r : ℤ, r ≠ q → IsZero (cohomologySheaf X.top ((M.duality X).obj A).obj r))
    (hA : ∀ g : A ⟶ A, ∃ c : ℝ, g = c • 𝟙 A)
    (f : cohomologySheaf X.top ((M.duality X).obj A).obj q ⟶
      cohomologySheaf X.top ((M.duality X).obj A).obj q) :
    ∃ c : ℝ, f = c • 𝟙 _ := by
  let D := M.duality X
  let B := D.obj A
  let F := cohomologySheaf X.top B.obj q
  let J := DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0 ⋙
    shiftFunctor (Ambient X.top) (-q)
  letI := concentratedSectionsSingleLinear X.top
  letI := constantLineShiftLinear X.top (-q)
  let eD : B.obj ≅ J.obj F :=
    Submission.Obl.hs304_verdier_core_stability.concentratedIsoSingle X.top B.obj q hc ≪≫
      (((DerivedCategory.Plus.singleFunctors (RealSheaf X.top)).shiftIso
        (-q) q 0 (by omega)).symm.app F)
  let e : (F ⟶ F) ≃ₗ[ℝ] (B ⟶ B) :=
    (fullyFaithfulHomLinearEquiv J
      ((Submission.Obl.hs304_verdier_sphere_line.singleFullyFaithful X.top).comp
        (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (Ambient X.top) (-q)))) F F)
      |>.trans (Linear.homCongr ℝ eD.symm eD.symm)
      |>.trans (localHomAmbientLinearEquiv B B).symm
  let d := dualHomLinearEquiv ℝ D (M.linear X) A A
  let phi := e.trans d.symm
  have hphi : phi (𝟙 F) = 𝟙 A := by
    apply d.injective
    change d (d.symm (e (𝟙 F))) = d (𝟙 A)
    rw [LinearEquiv.apply_symm_apply]
    change e (𝟙 F) = D.map (𝟙 A)
    rw [Duality.map_id]
    apply ObjectProperty.hom_ext
    change (eD.hom ≫ J.map (𝟙 F)) ≫ eD.inv = 𝟙 B.obj
    simp
  obtain ⟨c, h⟩ := hA (phi f)
  refine ⟨c, phi.injective ?_⟩
  rw [map_smul, hphi]
  exact h

end
end Submission.Obl.hs304_local_ball_dual_interior_constant
