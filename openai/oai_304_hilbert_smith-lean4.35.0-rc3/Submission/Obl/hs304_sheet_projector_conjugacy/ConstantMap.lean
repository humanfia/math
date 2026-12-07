-- Adapted from this LOT tree, o004, session x0111, commit 1bae4afe972cc444bbc7c83c7bf7759ec081e256,
-- Submission/Obl/hs304_local_exclusion/ConstantMapCompatibility.lean.
import Submission.Lib.HS304TestTopology.CanonicalConstants
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison
import Submission.Obl.hs304_sheet_projector_conjugacy.ConstantRestrictionUnit

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! The canonical coefficient-one map is literal precomposition in the
locally constant model. -/

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

variable (K : Type) [Field K] {X Y : TopCat.{0}}

/-- Pullback of locally constant functions along a continuous map, as an
actual morphism to the direct image sheaf. -/
def locallyConstantSheafPush (f : X ⟶ Y) :
    locallyConstantModuleSheaf K Y ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj
        (locallyConstantModuleSheaf K X) where
  hom :=
    { app := fun U => ModuleCat.ofHom
        (LocallyConstant.comapₗ K (f.hom.restrictPreimage (U.unop : Set Y)))
      naturality := by intros; rfl }

theorem canonicalConstantToLocallyConstant_unit (X : TopCat.{0}) :
    constantModuleUnit K (ModuleCat.of K K) X ≫
        (canonicalConstantToLocallyConstant K X).hom = constantToLocallyConstant K X := by
  exact toSheafify_sheafifyLift _ _ _

/-- The actual canonical constant/locally-constant comparison intertwines
the canonical coefficient-one map with precomposition. -/
theorem constantSheafLocallyConstantIso_push (f : X ⟶ Y) :
    constantModulePush K (ModuleCat.of K K) f ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).map
          (constantSheafLocallyConstantIso K X).hom =
      (constantSheafLocallyConstantIso K Y).hom ≫ locallyConstantSheafPush K f := by
  apply ((sheafificationAdjunction (Opens.grothendieckTopology Y)
    (ModuleCat.{0} K)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change constantModuleUnit K (ModuleCat.of K K) Y ≫
      ((constantModulePush K (ModuleCat.of K K) f).hom ≫ _) =
    constantModuleUnit K (ModuleCat.of K K) Y ≫
      ((canonicalConstantToLocallyConstant K Y).hom ≫ _)
  rw [← Category.assoc, constantModulePush_unit, ← Category.assoc,
    canonicalConstantToLocallyConstant_unit]
  apply NatTrans.ext
  funext U
  have h := congr_app (canonicalConstantToLocallyConstant_unit K X)
    (op ((Opens.map f).obj U.unop))
  change (constantModuleUnit K (ModuleCat.of K K) X).app _ ≫
      (canonicalConstantToLocallyConstant K X).hom.app _ = _ at h
  change (constantModuleUnit K (ModuleCat.of K K) X).app _ ≫
      (canonicalConstantToLocallyConstant K X).hom.app _ = _
  exact h.trans (by rfl)

variable {R : Type} [Field R]

/-- The actual coefficient-restriction comparison preserves the constant
presheaf unit. -/
theorem constantCommuteCompose_inv_unit (r : R →+* K) (A : ModuleCat.{0} K)
    (X : TopCat.{0}) :
    constantModuleUnit R ((ModuleCat.restrictScalars r).obj A) X ≫
        ((constantCommuteCompose (Opens.grothendieckTopology X)
          (ModuleCat.restrictScalars r)).app A).inv.hom =
      (Functor.constComp (Opens X)ᵒᵖ A (ModuleCat.restrictScalars r)).inv ≫
        Functor.whiskerRight (constantModuleUnit K A X) (ModuleCat.restrictScalars r) := by
  exact constantRestriction_unit r A X

/-- The canonical comparison after coefficient restriction still sends
each constant coefficient to its literal constant function. -/
theorem restrictedConstantSheafLocallyConstantIso_unit (r : R →+* K)
    (X : TopCat.{0}) :
    constantModuleUnit R ((ModuleCat.restrictScalars r).obj (ModuleCat.of K K)) X ≫
        (restrictedConstantSheafLocallyConstantIso K X r).hom.hom =
      (Functor.constComp (Opens X)ᵒᵖ (ModuleCat.of K K)
        (ModuleCat.restrictScalars r)).inv ≫
        Functor.whiskerRight (constantToLocallyConstant K X) (ModuleCat.restrictScalars r) := by
  exact restrictedConstantLocallyConstant_unit r X

/-- Restricting the coefficient field does not alter the actual
precomposition map induced by a continuous map of spaces. -/
theorem restrictedConstantSheafLocallyConstantIso_push (r : R →+* K) (f : X ⟶ Y) :
    constantModulePush R ((ModuleCat.restrictScalars r).obj (ModuleCat.of K K)) f ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).map
          (restrictedConstantSheafLocallyConstantIso K X r).hom =
      (restrictedConstantSheafLocallyConstantIso K Y r).hom ≫
        (moduleSheafRestrictScalars r Y).map (locallyConstantSheafPush K f) := by
  apply ((sheafificationAdjunction (Opens.grothendieckTopology Y)
    (ModuleCat.{0} R)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change constantModuleUnit R ((ModuleCat.restrictScalars r).obj (ModuleCat.of K K)) Y ≫
      ((constantModulePush R ((ModuleCat.restrictScalars r).obj (ModuleCat.of K K)) f).hom ≫ _) =
    constantModuleUnit R ((ModuleCat.restrictScalars r).obj (ModuleCat.of K K)) Y ≫
      ((restrictedConstantSheafLocallyConstantIso K Y r).hom.hom ≫ _)
  rw [← Category.assoc, constantModulePush_unit, ← Category.assoc,
    restrictedConstantSheafLocallyConstantIso_unit]
  apply NatTrans.ext
  funext U
  have h := congr_app (restrictedConstantSheafLocallyConstantIso_unit K r X)
    (op ((Opens.map f).obj U.unop))
  change (constantModuleUnit R
      ((ModuleCat.restrictScalars r).obj (ModuleCat.of K K)) X).app _ ≫
      (restrictedConstantSheafLocallyConstantIso K X r).hom.hom.app _ = _ at h
  change (constantModuleUnit R
      ((ModuleCat.restrictScalars r).obj (ModuleCat.of K K)) X).app _ ≫
      (restrictedConstantSheafLocallyConstantIso K X r).hom.hom.app _ = _
  refine h.trans ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply LocallyConstant.ext
  intro x
  rfl

end
end Submission.Obl.hs304_sheet_projector_conjugacy
