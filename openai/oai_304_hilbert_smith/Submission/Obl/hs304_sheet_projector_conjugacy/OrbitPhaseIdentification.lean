import Submission.Obl.hs304_sheet_projector_conjugacy.OpenPhaseModel

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

/-- The open orbit model is exactly the restriction of the original
constant/LC comparison followed by its literal section-domain comparison. -/
theorem restrictedOrbitPlaneIso_eq {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    restrictedOrbitPlaneIso q U =
      (coefficientRestriction ℝ U).mapIso
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).mapIso
          (restrictedConstantSheafLocallyConstantIso ℂ X (algebraMap ℝ ℂ))) ≪≫
        (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)).mapIso
          (locallyConstantPushforwardRestrictionIso ℂ ℂ q U) := by
  let R := coefficientRestriction ℝ U
  let P := TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (restrictedProjection q U)
  let K := moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)
  let KX := moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of ((Opens.map q).obj U))
  let e := restrictedConstantSheafLocallyConstantIso ℂ X (algebraMap ℝ ℂ)
  let d := complexLcOpenIso X ((Opens.map q).obj U)
  have hn := (pushforwardOpenRestrictionIso ℝ q U).hom.naturality e.hom
  simp only [Functor.comp_map] at hn
  have hlc : (pushforwardOpenRestrictionIso ℝ q U).hom.app
        ((moduleSheafRestrictScalars (algebraMap ℝ ℂ) X).obj
          (locallyConstantModuleSheaf ℂ X)) ≫ P.map (KX.map d.hom) =
      K.map (locallyConstantPushforwardRestrictionIso ℂ ℂ q U).hom := by
    have h := congrArg (fun e => K.map e.hom) (complexLcOpenIso_pushforward q U)
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp] at h
    have hbc : (pushforwardOpenRestrictionIso ℝ q U).hom.app
        ((moduleSheafRestrictScalars (algebraMap ℝ ℂ) X).obj
          (locallyConstantModuleSheaf ℂ X)) =
        K.map ((pushforwardOpenRestrictionIso ℂ q U).hom.app
          (locallyConstantModuleSheaf ℂ X)) := by rfl
    have hpush : P.map (KX.map d.hom) =
        K.map ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ)
          (restrictedProjection q U)).map d.hom) := by rfl
    rw [hbc, hpush]
    exact h
  apply Iso.ext
  simp only [restrictedOrbitPlaneIso, restrictedRealLcIso, Iso.trans_hom,
    Functor.mapIso_hom, Functor.map_comp]
  rw [← Category.assoc]
  erw [← hn]
  rw [Category.assoc, hlc]

variable {j p : ℕ} [Fact p.Prime] (C : Chart j p)
local instance : AddAction (PadicInt p) (OnePoint C.W) := C.compactAction
local instance : ContinuousVAdd (PadicInt p) (OnePoint C.W) := C.continuousCompactAction

/-- The canonical real orbit model in the projector construction has the
same open coefficient comparison. -/
theorem sheetRealModel_open_eq (U : Opens (TopCat.of C.Orbit)) :
    sheetRealModelIso C U ≪≫
        (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)).mapIso
          (locallyConstantPushforwardRestrictionIso ℂ ℂ (TopCat.ofHom C.orbitMap) U) =
      restrictedOrbitPlaneIso (TopCat.ofHom C.orbitMap) U := by
  rw [restrictedOrbitPlaneIso_eq]
  apply Iso.ext
  simp only [sheetRealModelIso, realRestrictionScalarIso,
    canonicalRealOrbitCoefficientSheafIso, realOrbitCoefficientSheafPushforwardIso,
    moduleSheafRestrictScalarsPushforwardIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.map_id, Iso.refl_hom, Iso.refl_inv,
    Iso.app_hom, Iso.app_inv, NatIso.ofComponents_hom_app,
    NatIso.ofComponents_inv_app, Functor.map_comp, Category.comp_id,
    Category.id_comp, Category.assoc]
  rfl

/-- The literal sheet multiplier used in every pinned projector equation
is the canonical restricted orbit phase defined through the original units. -/
theorem sheetRealIso_eq_restrictedOrbitPlanePhase {k : ℕ} {V : Set C.Orbit}
    (U : Opens (TopCat.of C.Orbit)) (hUV : (U : Set C.Orbit) ⊆ V)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p)) (a : ZMod (p ^ k)) :
    sheetRealIso C U hUV hinfty β hβ χ a =
      restrictedOrbitPlanePhase (TopCat.ofHom C.orbitMap) U
        (sheetMultiplierOverOpen C U hUV hinfty β hβ χ a) := by
  rw [restrictedOrbitPlanePhase, ← sheetRealModel_open_eq C U]
  apply Iso.ext
  simp only [sheetRealIso, sheetComplexIso, restrictedCoefficientMultiplier,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Functor.mapIso_hom,
    Functor.mapIso_inv, Functor.map_comp, Category.assoc]
  rfl

end
end Submission.Obl.hs304_sheet_projector_conjugacy
