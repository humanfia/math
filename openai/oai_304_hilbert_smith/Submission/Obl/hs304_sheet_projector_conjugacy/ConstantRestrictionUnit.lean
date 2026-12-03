-- Adapted from this LOT tree, o004, session x0111, commit 1bae4afe972cc444bbc7c83c7bf7759ec081e256,
-- Submission/Obl/hs304_local_exclusion/ConstantRestrictionUnit.lean.
import Submission.Lib.HS304SheafCharacters.SheafScalarRestriction
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison
import Mathlib.CategoryTheory.Sites.ConstantSheaf

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Compatibility of the actual constant-sheaf coefficient comparison with
the actual sheafification unit. -/

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

variable {R K : Type} [Field R] [Field K]

/-- Coefficient restriction retains the sheafification unit, including the
canonical comparison of constant presheaves. -/
theorem constantRestriction_unit (r : R →+* K) (A : ModuleCat.{0} K)
    (X : TopCat.{0}) :
    toSheafify (Opens.grothendieckTopology X)
        ((Functor.const (Opens X)ᵒᵖ).obj ((ModuleCat.restrictScalars r).obj A)) ≫
        ((constantCommuteCompose (Opens.grothendieckTopology X)
          (ModuleCat.restrictScalars r)).app A).inv.hom =
      (Functor.constComp (Opens X)ᵒᵖ A (ModuleCat.restrictScalars r)).inv ≫
        Functor.whiskerRight
          (toSheafify (Opens.grothendieckTopology X) ((Functor.const (Opens X)ᵒᵖ).obj A))
          (ModuleCat.restrictScalars r) := by
  let J := Opens.grothendieckTopology X
  let S := ModuleCat.restrictScalars r
  let m := (constantCommuteCompose J S).app A
  change _ ≫ ((sheafToPresheaf J (ModuleCat.{0} R)).mapIso m).inv = _
  apply (Iso.comp_inv_eq ((sheafToPresheaf J (ModuleCat.{0} R)).mapIso m)).mpr
  change _ = _ ≫ ((constantCommuteCompose J S).hom.app A).hom
  rw [constantCommuteCompose_hom_app_hom]
  simp only [Category.assoc]
  rw [← Category.assoc (Functor.whiskerRight
      (toSheafify J ((Functor.const (Opens X)ᵒᵖ).obj A)) S),
    sheafComposeIso_inv_fac, ← toSheafify_naturality,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The restricted canonical constant/locally-constant comparison sends
the sheafification unit to the literal constant-function map. -/
theorem restrictedConstantLocallyConstant_unit (r : R →+* K) (X : TopCat.{0}) :
    toSheafify (Opens.grothendieckTopology X)
        ((Functor.const (Opens X)ᵒᵖ).obj ((ModuleCat.restrictScalars r).obj (ModuleCat.of K K))) ≫
        (restrictedConstantSheafLocallyConstantIso K X r).hom.hom =
      (Functor.constComp (Opens X)ᵒᵖ (ModuleCat.of K K)
        (ModuleCat.restrictScalars r)).inv ≫
        Functor.whiskerRight (constantToLocallyConstant K X) (ModuleCat.restrictScalars r) := by
  have hK : toSheafify (Opens.grothendieckTopology X)
      ((Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of K K)) ≫
      (canonicalConstantToLocallyConstant K X).hom = constantToLocallyConstant K X :=
    toSheafify_sheafifyLift _ _ _
  change _ ≫ (((constantCommuteCompose (Opens.grothendieckTopology X)
      (ModuleCat.restrictScalars r)).app (ModuleCat.of K K)).inv.hom ≫
        Functor.whiskerRight (canonicalConstantToLocallyConstant K X).hom
          (ModuleCat.restrictScalars r)) = _
  rw [← Category.assoc, constantRestriction_unit, Category.assoc,
    ← Functor.whiskerRight_comp, hK]

end
end Submission.Obl.hs304_sheet_projector_conjugacy
