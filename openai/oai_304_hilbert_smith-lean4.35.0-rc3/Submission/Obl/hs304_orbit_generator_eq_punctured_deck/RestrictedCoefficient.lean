-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x0994, commit 76d9d887 (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/RestrictedCoefficient.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.OrbitTranslation
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.ConstantComposeUnit

set_option autoImplicit false
set_option maxHeartbeats 30000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

/-- The canonical scalar restriction comparison preserves every constant
coefficient section. -/
theorem restrictedConstantSheafLocallyConstantIso_unit
    {R K : Type} [Field R] [Field K] (ρ : R →+* K) (X : TopCat.{0}) :
    constantModuleUnit R ((ModuleCat.restrictScalars ρ).obj (ModuleCat.of K K)) X ≫
        (restrictedConstantSheafLocallyConstantIso K X ρ).hom.hom =
      Functor.whiskerRight (constantToLocallyConstant K X) (ModuleCat.restrictScalars ρ) := by
  dsimp only [restrictedConstantSheafLocallyConstantIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  rw [ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc]
  erw [constantCommuteCompose_unit]
  have hη : (Functor.constComp (Opens X)ᵒᵖ (ModuleCat.of K K)
      (ModuleCat.restrictScalars ρ)).inv = 𝟙 _ := rfl
  rw [hη, Category.id_comp]
  change Functor.whiskerRight
    (constantModuleUnit K (ModuleCat.of K K) X ≫
      (canonicalConstantToLocallyConstant K X).hom) (ModuleCat.restrictScalars ρ) = _
  rw [show constantModuleUnit K (ModuleCat.of K K) X ≫
      (canonicalConstantToLocallyConstant K X).hom = constantToLocallyConstant K X from
    toSheafify_sheafifyLift _ _ _]

/-- The comparison after restriction of coefficients is still natural in
actual pullback of constant sections along a continuous map. -/
theorem restrictedConstantSheafLocallyConstantIso_push
    {R K : Type} [Field R] [Field K] (ρ : R →+* K)
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    constantModulePush R ((ModuleCat.restrictScalars ρ).obj (ModuleCat.of K K)) f ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).map
          (restrictedConstantSheafLocallyConstantIso K X ρ).hom =
      (restrictedConstantSheafLocallyConstantIso K Y ρ).hom ≫
        (moduleSheafRestrictScalars ρ Y).map (locallyConstantSheafPull K f) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (Opens.grothendieckTopology Y) _ _
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj
      ((moduleSheafRestrictScalars ρ X).obj (locallyConstantModuleSheaf K X))).property
  change constantModuleUnit R ((ModuleCat.restrictScalars ρ).obj (ModuleCat.of K K)) Y ≫
    ((constantModulePush R ((ModuleCat.restrictScalars ρ).obj (ModuleCat.of K K)) f).hom ≫ _)
      = _
  rw [← Category.assoc, constantModulePush_unit]
  change Functor.whiskerLeft (Opens.map f).op
      (constantModuleUnit R ((ModuleCat.restrictScalars ρ).obj (ModuleCat.of K K)) X ≫
        (restrictedConstantSheafLocallyConstantIso K X ρ).hom.hom) =
    constantModuleUnit R ((ModuleCat.restrictScalars ρ).obj (ModuleCat.of K K)) Y ≫
      ((restrictedConstantSheafLocallyConstantIso K Y ρ).hom.hom ≫
        ((moduleSheafRestrictScalars ρ Y).map (locallyConstantSheafPull K f)).hom)
  rw [restrictedConstantSheafLocallyConstantIso_unit, ← Category.assoc,
    restrictedConstantSheafLocallyConstantIso_unit]
  rfl

/-- Equality transport of a direct image changes only the proof that a point
lies over the chosen open set. -/
theorem restrictedLocallyConstant_pushforward_eqToIso_apply
    {R K : Type} [Field R] [Field K] (ρ : R →+* K)
    {X Y : TopCat.{0}} (q q' : X ⟶ Y) (h : q = q') (U : Opens Y)
    (s : LocallyConstant ((Opens.map q).obj U) K) (x : (Opens.map q').obj U) :
    (show LocallyConstant ((Opens.map q').obj U) K from
      (((eqToIso (congrArg (fun f : X ⟶ Y =>
          TopCat.Sheaf.pushforward (ModuleCat.{0} R) f) h)).hom.app
        ((moduleSheafRestrictScalars ρ X).obj (locallyConstantModuleSheaf K X))).hom.app
          (op U)) s) x = s ⟨x.val, by rw [h]; exact x.property⟩ := by
  subst q'
  rfl


end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
