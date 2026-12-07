import Submission.Obl.hs304_local_point_ball_models.ConcentratedSections
import Submission.Obl.hs304_local_point_ball_models.DualityHom
import Submission.Obl.hs304_local_orientation_underlying_normalization.ConstantScalars

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_point_ball_models

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

local instance scalarTransferChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance scalarTransferAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X
local instance scalarTransferLocalTriangulated {X : TestSpace} (D : LocalCategoryData X) :
    D.objects.IsTriangulated := D.triangulated

/-- A linear duality carries the scalar-endomorphism property to the dual object. -/
theorem dual_scalar_endomorphisms {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    (R : Type*) [Semiring R] [Linear R C] (D : Duality C)
    (hD : ∀ (A B : C) (r : R) (f : A ⟶ B), D.map (r • f) = r • D.map f)
    (A : C) (hA : ∀ f : A ⟶ A, ∃ r : R, f = r • 𝟙 A) :
    ∀ f : D.obj A ⟶ D.obj A, ∃ r : R, f = r • 𝟙 (D.obj A) := by
  intro f
  let E := dualHomLinearEquiv R D hD A A
  obtain ⟨r, hr⟩ := hA (E.symm f)
  refine ⟨r, ?_⟩
  have hi : E (𝟙 A) = 𝟙 (D.obj A) := D.map_id A
  have he := congrArg E hr
  rw [LinearEquiv.apply_symm_apply, E.map_smul, hi] at he
  exact he

/-- A sole cohomology sheaf inherits scalar endomorphisms from its derived object. -/
theorem concentrated_cohomology_scalar_endomorphisms (X : TopCat.{0})
    (B : Ambient X) (q : ℤ)
    (hc : ∀ r : ℤ, r ≠ q → IsZero (cohomologySheaf X B r))
    (hB : ∀ f : B ⟶ B, ∃ r : ℝ, f = r • 𝟙 B) :
    ∀ f : cohomologySheaf X B q ⟶ cohomologySheaf X B q,
      ∃ r : ℝ, f = r • 𝟙 (cohomologySheaf X B q) := by
  let F := cohomologySheaf X B q
  let S := DerivedCategory.Plus.singleFunctor (RealSheaf X) q
  let e : B ≅ S.obj F := Classical.choice
    (Submission.Obl.hs304_semialgebraic_sphere_duality.plus_iso_single_of_homology B q hc)
  let E := plusSingleHomLinearEquiv X q F F
  intro f
  obtain ⟨r, hr⟩ := hB (e.hom ≫ E f ≫ e.inv)
  refine ⟨r, ?_⟩
  apply E.injective
  have hi : E (𝟙 F) = 𝟙 (S.obj F) := CategoryTheory.Functor.map_id S F
  rw [E.map_smul, hi]
  have he := congrArg (fun k => e.inv ≫ k ≫ e.hom) hr
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.id_comp, Category.comp_id, Linear.comp_smul, Linear.smul_comp] using he

/-- A local dual of an actual constant has scalar endomorphisms on a preconnected space. -/
theorem localDual_scalar_endomorphisms {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X : TestSpace) [PreconnectedSpace X.top] (A : LocalCategory (L X))
    (ai : A.obj ≅ realConstantComplex X.top) :
    ∀ f : ((M.duality X).obj A).obj ⟶ ((M.duality X).obj A).obj,
      ∃ r : ℝ, f = r • 𝟙 ((M.duality X).obj A).obj := by
  have hA := Submission.Obl.hs304_local_orientation_underlying_normalization.localConstant_end_scalar
    (L X) A ai
  have hD := dual_scalar_endomorphisms ℝ (M.duality X) (M.linear X) A hA
  intro f
  obtain ⟨r, hr⟩ := hD (ObjectProperty.homMk f)
  exact ⟨r, congrArg (fun k => k.hom) hr⟩

/-- Concentration therefore gives the exact scalar endomorphisms needed for the
closed-support criterion on every preconnected local chart, without point normalization. -/
theorem localDualCohomology_scalar_endomorphisms {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X : TestSpace) [PreconnectedSpace X.top] (A : LocalCategory (L X))
    (ai : A.obj ≅ realConstantComplex X.top) (q : ℤ)
    (hc : ∀ r : ℤ, r ≠ q → IsZero (cohomologySheaf X.top ((M.duality X).obj A).obj r)) :
    ∀ f : cohomologySheaf X.top ((M.duality X).obj A).obj q ⟶
      cohomologySheaf X.top ((M.duality X).obj A).obj q,
      ∃ r : ℝ, f = r • 𝟙 (cohomologySheaf X.top ((M.duality X).obj A).obj q) :=
  concentrated_cohomology_scalar_endomorphisms X.top _ q hc
    (localDual_scalar_endomorphisms M X A ai)

end

end Submission.Obl.hs304_local_point_ball_models
