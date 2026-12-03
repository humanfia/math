import Submission.Obl.hs304_local_ball_dual_interior_constant.FreeOpenSections
import Submission.Obl.hs304_verdier_core_stability.Concentration
import Submission.Obl.hs304_verdier_sphere_line.DerivedHeart

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant

open CategoryTheory Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt
open BasisDefinitions

noncomputable section

local instance concentratedSectionsDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance concentratedSectionsSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) := realSheafLinear X
local instance concentratedSectionsAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X

/-- A fully faithful linear functor identifies Hom modules, including when
the source and target Hom universes differ. -/
def fullyFaithfulHomLinearEquiv {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear ℝ C] [Linear ℝ D]
    (F : C ⥤ D) [F.Additive] [F.Linear ℝ] (hF : F.FullyFaithful) (A B : C) :
    (A ⟶ B) ≃ₗ[ℝ] (F.obj A ⟶ F.obj B) where
  toEquiv := hF.homEquiv
  map_add' _ _ := F.map_add
  map_smul' r a := F.map_smul r a

local instance concentratedSectionsSingleLinear (X : TopCat.{0}) :
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).Linear ℝ := by
  constructor
  intro A B a r
  apply DerivedCategory.Plus.ι.map_injective
  exact (DerivedCategory.singleFunctor (RealSheaf X) 0).map_smul r a

/-- Shift the unique surviving cohomology sheaf into degree zero. -/
def concentratedShiftIso (X : TopCat.{0}) (A : Ambient X) (q : ℤ)
    (hc : ∀ r : ℤ, r ≠ q → CategoryTheory.Limits.IsZero (cohomologySheaf X A r)) :
    A⟦q⟧ ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
      (cohomologySheaf X A q) :=
  (shiftFunctor _ q).mapIso
    (Submission.Obl.hs304_verdier_core_stability.concentratedIsoSingle X A q hc) ≪≫
    ((DerivedCategory.Plus.singleFunctors (RealSheaf X)).shiftIso q 0 q (by simp)).app
      (cohomologySheaf X A q)

/-- Concentration identifies actual sections with derived Hom from the
canonical free-on-open test, without any acyclicity hypothesis on the open. -/
def concentratedSectionLinearEquiv (X : TopCat.{0}) (A : Ambient X) (q : ℤ)
    (hc : ∀ r : ℤ, r ≠ q → CategoryTheory.Limits.IsZero (cohomologySheaf X A r))
    (U : Opens X) :
    (cohomologySheaf X A q).obj.obj (op U) ≃ₗ[ℝ]
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
        ((freeOpenSheaf X).obj U) ⟶ A⟦q⟧) :=
  (freeOpenHomLinearEquiv X U (cohomologySheaf X A q)).symm
    |>.trans (fullyFaithfulHomLinearEquiv
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0)
      (Submission.Obl.hs304_verdier_sphere_line.singleFullyFaithful X) _ _)
    |>.trans (Linear.homCongr ℝ (Iso.refl _) (concentratedShiftIso X A q hc).symm)

/-- The section/Hom comparison carries every restriction to precomposition
with the corresponding canonical map of test objects. -/
theorem concentratedSectionLinearEquiv_naturality
    (X : TopCat.{0}) (A : Ambient X) (q : ℤ)
    (hc : ∀ r : ℤ, r ≠ q → CategoryTheory.Limits.IsZero (cohomologySheaf X A r))
    (U V : Opens X) (a : U ⟶ V) (s : (cohomologySheaf X A q).obj.obj (op V)) :
    concentratedSectionLinearEquiv X A q hc U ((cohomologySheaf X A q).obj.map a.op s) =
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map ((freeOpenSheaf X).map a) ≫
        concentratedSectionLinearEquiv X A q hc V s := by
  let H := cohomologySheaf X A q
  have he : (freeOpenHomLinearEquiv X U H).symm (H.obj.map a.op s) =
      (freeOpenSheaf X).map a ≫ (freeOpenHomLinearEquiv X V H).symm s := by
    apply (freeOpenHomLinearEquiv X U H).injective
    rw [LinearEquiv.apply_symm_apply, freeOpenHomLinearEquiv_naturality,
      LinearEquiv.apply_symm_apply]
  simp only [concentratedSectionLinearEquiv, LinearEquiv.trans_apply,
    Linear.homCongr_apply, Iso.refl_inv, Category.id_comp, Iso.symm_hom]
  change (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map
      ((freeOpenHomLinearEquiv X U H).symm (H.obj.map a.op s)) ≫
      (concentratedShiftIso X A q hc).inv = _
  rw [he, Functor.map_comp, Category.assoc]
  rfl

end
end Submission.Obl.hs304_local_ball_dual_interior_constant
