import Submission.Obl.hs304_sheet_projector_conjugacy.MultiplierLocality
import Submission.Obl.hs304_sheet_projector_conjugacy.ConstantScalar

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

/-- The specified phase multiplier in Mathlib's canonical real constant
coefficient-plane model, using the prescribed canonical comparison. -/
def canonicalCoefficientMultiplier (X : TopCat.{0}) (u : LocallyConstant X Circle) :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj
        realComplexPlaneModule ≅
      (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj
        realComplexPlaneModule :=
  restrictedConstantSheafLocallyConstantIso ℂ X (algebraMap ℝ ℂ) ≪≫
    (moduleSheafRestrictScalars (algebraMap ℝ ℂ) X).mapIso
      (complexCoefficientMultiplier X u) ≪≫
    (restrictedConstantSheafLocallyConstantIso ℂ X (algebraMap ℝ ℂ)).symm

/-- A constant phase is exactly the canonical constant-sheaf map of its
actual real coefficient matrix. -/
theorem canonicalCoefficientMultiplier_const (X : TopCat.{0}) (z : Circle) :
    (canonicalCoefficientMultiplier X (LocallyConstant.const X z)).hom =
      (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).map
        ((ModuleCat.restrictScalars (algebraMap ℝ ℂ)).map
          ((z : ℂ) • 𝟙 (ModuleCat.of ℂ ℂ))) := by
  let e := restrictedConstantSheafLocallyConstantIso ℂ X (algebraMap ℝ ℂ)
  have hμ : (complexCoefficientMultiplier X (LocallyConstant.const X z)).hom =
      (z : ℂ) • 𝟙 (locallyConstantModuleSheaf ℂ X) := by
    apply (TopCat.Sheaf.forget (ModuleCat.{0} ℂ) X).map_injective
    ext U s x
    rfl
  apply (cancel_mono e.hom).mp
  simp only [canonicalCoefficientMultiplier, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, e, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hμ]
  exact (restrictedConstantSheafLocallyConstantIso_scalar ℂ X (algebraMap ℝ ℂ) (z : ℂ)).symm

/-- The canonical-model coefficient map is determined on an open set by
its phase there, with no compatibility choice between different opens. -/
theorem canonicalCoefficientMultiplier_eq_on_open {X : TopCat.{0}}
    (u v : LocallyConstant X Circle) (U : Opens X)
    (h : ∀ x : X, x ∈ U → u x = v x) :
    (coefficientRestriction ℝ U).map (canonicalCoefficientMultiplier X u).hom =
      (coefficientRestriction ℝ U).map (canonicalCoefficientMultiplier X v).hom := by
  let S := moduleSheafRestrictScalars (algebraMap ℝ ℂ) X
  let S' := moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)
  have hm := congrArg S'.map (coefficientMultiplier_eq_on_open u v U h)
  change (coefficientRestriction ℝ U).map (S.map (complexCoefficientMultiplier X u).hom) =
    (coefficientRestriction ℝ U).map (S.map (complexCoefficientMultiplier X v).hom) at hm
  simp only [canonicalCoefficientMultiplier, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.map_comp]
  rw [hm]

/-- The actual canonical coefficient multiplier is locally one of the
fixed constant real coefficient-circle maps. -/
theorem canonicalCoefficientMultiplier_locally_constant {X : TopCat.{0}}
    (u : LocallyConstant X Circle) (x : X) :
    ∃ U : Opens X, x ∈ U ∧
      (coefficientRestriction ℝ U).map (canonicalCoefficientMultiplier X u).hom =
        (coefficientRestriction ℝ U).map
          ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).map
            ((ModuleCat.restrictScalars (algebraMap ℝ ℂ)).map
              ((u x : ℂ) • 𝟙 (ModuleCat.of ℂ ℂ)))) := by
  obtain ⟨V, hV, hxV, huV⟩ := u.isLocallyConstant.exists_open x
  refine ⟨⟨V, hV⟩, hxV, ?_⟩
  rw [← canonicalCoefficientMultiplier_const]
  apply canonicalCoefficientMultiplier_eq_on_open
  exact fun y hy => huV y hy

end
end Submission.Obl.hs304_sheet_projector_conjugacy
