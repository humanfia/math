import Submission.Obl.hs304_sheet_projector_conjugacy.PhasePush
import Submission.Lib.HS304TestTopology.OpenBaseChange

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

/-- Restricting the concrete complex coefficient sheaf is literal
precomposition along the open inclusion. -/
def complexLcOpenIso (X : TopCat.{0}) (U : Opens X) :
    (coefficientRestriction ℂ U).obj (locallyConstantModuleSheaf ℂ X) ≅
      locallyConstantModuleSheaf ℂ (TopCat.of U) :=
  locallyConstantPushforwardRestrictionIso ℂ ℂ (𝟙 X) U

/-- This comparison respects every globally defined phase, including constants. -/
theorem complexLcOpenIso_phase (X : TopCat.{0}) (U : Opens X)
    (u : LocallyConstant X Circle) :
    (coefficientRestriction ℂ U).map (complexCoefficientMultiplier X u).hom ≫
        (complexLcOpenIso X U).hom =
      (complexLcOpenIso X U).hom ≫
        (complexCoefficientMultiplier (TopCat.of U)
          (u.comap (openInclusion U).hom)).hom := by
  apply ObjectProperty.hom_ext
  ext O s x
  rfl

/-- The restricted canonical real coefficient plane, with the comparison
formed by restricting its actual global constant/LC comparison. -/
def restrictedRealLcIso (X : TopCat.{0}) (U : Opens X) :
    (coefficientRestriction ℝ U).obj
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj
          realComplexPlaneModule) ≅
      complexPlaneModuleSheaf (TopCat.of U) :=
  (coefficientRestriction ℝ U).mapIso
    (restrictedConstantSheafLocallyConstantIso ℂ X (algebraMap ℝ ℂ)) ≪≫
      (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)).mapIso
        (complexLcOpenIso X U)

/-- Its constant-circle square is fixed by the original coefficient matrix. -/
theorem restrictedRealLcIso_const (X : TopCat.{0}) (U : Opens X) (z : Circle) :
    (coefficientRestriction ℝ U).map
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).map
          ((ModuleCat.restrictScalars (algebraMap ℝ ℂ)).map
            ((z : ℂ) • 𝟙 (ModuleCat.of ℂ ℂ)))) ≫ (restrictedRealLcIso X U).hom =
      (restrictedRealLcIso X U).hom ≫
        (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)).map
          (complexCoefficientMultiplier (TopCat.of U) (LocallyConstant.const _ z)).hom := by
  let R := coefficientRestriction ℝ U
  let K := moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)
  let e := restrictedConstantSheafLocallyConstantIso ℂ X (algebraMap ℝ ℂ)
  let d := complexLcOpenIso X U
  have h₁ := congrArg R.map
    (restrictedConstantSheafLocallyConstantIso_scalar ℂ X (algebraMap ℝ ℂ) (z : ℂ))
  simp only [Functor.map_comp] at h₁
  have hz : (z : ℂ) • 𝟙 (locallyConstantModuleSheaf ℂ X) =
      (complexCoefficientMultiplier X (LocallyConstant.const X z)).hom := by
    apply ObjectProperty.hom_ext
    ext O s x
    rfl
  rw [hz] at h₁
  have h₂ := congrArg K.map (complexLcOpenIso_phase X U (LocallyConstant.const X z))
  simp only [Functor.map_comp] at h₂
  change _ ≫ (R.map e.hom ≫ K.map d.hom) =
    (R.map e.hom ≫ K.map d.hom) ≫ _
  rw [← Category.assoc, h₁, Category.assoc]
  exact congrArg (fun a => R.map e.hom ≫ a) h₂

end
end Submission.Obl.hs304_sheet_projector_conjugacy
