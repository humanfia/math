import Submission.Obl.hs304_ball_basis_compact_cohomology.FreeOpen
import Submission.Obl.hs304_semialgebraic_sphere_duality.ClosedCover
import Submission.Obl.hs304_semialgebraic_sphere_duality.SingleTriangles

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_sphere_duality

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

theorem freeOpenIdentification_sec (X : TopCat.{0}) (U W : Opens X) (hW : W ≤ U) :
    (freeOpenIdentification X U).sec hW =
      (freeOpenAugmentation X U ≫ (realConstantLCIso X).hom).hom.app (op W) := rfl

/-- The relative sequence uses the canonical augmentation, so its maps
agree with the fixed maps of the free-on-open diagram. -/
theorem freeOpenIdentification_extend (X : TopCat.{0}) (U : Opens X) :
    (freeOpenIdentification X U).extend =
      freeOpenAugmentation X U ≫ (realConstantLCIso X).hom := by
  let D := freeOpenIdentification X U
  let a := freeOpenAugmentation X U ≫ (realConstantLCIso X).hom
  apply (freeOpenHomEquiv X U (LC X)).injective
  rw [freeOpenHomEquiv_apply, freeOpenHomEquiv_apply]
  generalize ((toSheafify (Opens.grothendieckTopology X)
    ((freeOpenPresheaf X).obj U)).app (op U)) (ModuleCat.freeMk (𝟙 U)) = t
  apply LocallyConstant.ext
  intro x
  rw [D.extend_app_apply, D.extendFun_of_mem t x x.property]
  rw [freeOpenIdentification_sec]
  have h := congrArg (fun k => k t)
    (a.hom.naturality (homOfLE (inf_le_left : U ⊓ U ≤ U)).op)
  change (a.hom.app (op (U ⊓ U)))
      ((((freeOpenSheaf X).obj U).obj.map (homOfLE inf_le_left).op) t) =
    (LC X).obj.map (homOfLE inf_le_left).op ((a.hom.app (op U)) t) at h
  rw [h]
  rfl

/-- The canonical relative coefficient sequence for an open set. -/
def freeOpenShortComplex (X : TopCat.{0}) (U : Opens X) : ShortComplex (RealSheaf X) :=
  (freeOpenIdentification X U).shortComplex

theorem freeOpenShortComplex_shortExact (X : TopCat.{0}) (U : Opens X) :
    (freeOpenShortComplex X U).ShortExact := freeOpen_shortExact X U

/-- Inclusion of opens induces the usual map of relative coefficient sequences. -/
def freeOpenShortComplexMap (X : TopCat.{0}) {U V : Opens X} (f : U ⟶ V) :
    freeOpenShortComplex X U ⟶ freeOpenShortComplex X V where
  τ₁ := (freeOpenSheaf X).map f
  τ₂ := 𝟙 _
  τ₃ := subsetCoefficientRestriction (U : Set X)ᶜ (V : Set X)ᶜ
    (Set.compl_subset_compl.mpr f.le)
  comm₁₂ := by
    change (freeOpenSheaf X).map f ≫ (freeOpenIdentification X V).extend =
      (freeOpenIdentification X U).extend ≫ 𝟙 _
    rw [Category.comp_id, freeOpenIdentification_extend, freeOpenIdentification_extend,
      ← Category.assoc, freeOpenAugmentation_naturality]
  comm₂₃ := by
    change 𝟙 _ ≫ ambientCoefficientRestriction (V : Set X)ᶜ =
      ambientCoefficientRestriction (U : Set X)ᶜ ≫ _
    rw [Category.id_comp, ambientCoefficientRestriction_comp]

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
