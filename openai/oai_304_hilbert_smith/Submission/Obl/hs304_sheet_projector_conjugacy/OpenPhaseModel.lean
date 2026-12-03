import Submission.Obl.hs304_sheet_projector_conjugacy.OpenCoefficientPush
import Submission.Obl.hs304_sheet_projector_conjugacy.ChartOrbit

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304TestTopology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

/-- A variable phase on a restricted canonical constant plane. -/
def restrictedConstantPlanePhase (X : TopCat.{0}) (U : Opens X)
    (u : LocallyConstant U Circle) :
    (coefficientRestriction ℝ U).obj (constantModuleSheaf ℝ realComplexPlaneModule X) ≅
      (coefficientRestriction ℝ U).obj (constantModuleSheaf ℝ realComplexPlaneModule X) :=
  restrictedRealLcIso X U ≪≫
    (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)).mapIso
      (complexCoefficientMultiplier (TopCat.of U) u) ≪≫ (restrictedRealLcIso X U).symm

/-- The ordinary canonical orbit coefficient model after open restriction. -/
def restrictedOrbitPlaneIso {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (coefficientRestriction ℝ U).obj
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).obj
          (constantModuleSheaf ℝ realComplexPlaneModule X)) ≅
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (restrictedProjection q U)).obj
        (complexPlaneModuleSheaf (TopCat.of ((Opens.map q).obj U))) :=
  (pushforwardOpenRestrictionIso ℝ q U).app
      (constantModuleSheaf ℝ realComplexPlaneModule X) ≪≫
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (restrictedProjection q U)).mapIso
      (restrictedRealLcIso X ((Opens.map q).obj U))

/-- The corresponding finite-sheet operation on the original ordinary orbit sheaf. -/
def restrictedOrbitPlanePhase {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y)
    (u : LocallyConstant ((Opens.map q).obj U) Circle) :
    (coefficientRestriction ℝ U).obj
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).obj
          (constantModuleSheaf ℝ realComplexPlaneModule X)) ≅
      (coefficientRestriction ℝ U).obj
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).obj
          (constantModuleSheaf ℝ realComplexPlaneModule X)) :=
  restrictedOrbitPlaneIso q U ≪≫
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (restrictedProjection q U)).mapIso
      ((moduleSheafRestrictScalars (algebraMap ℝ ℂ)
        (TopCat.of ((Opens.map q).obj U))).mapIso
          (complexCoefficientMultiplier _ u)) ≪≫ (restrictedOrbitPlaneIso q U).symm

/-- The original open orbit model intertwines its phase with the direct
image of the phase on the restricted canonical source coefficients. -/
theorem restrictedOrbitPlanePhase_unit {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y)
    (u : LocallyConstant ((Opens.map q).obj U) Circle) :
    (restrictedOrbitPlanePhase q U u).hom ≫
        (pushforwardOpenRestrictionIso ℝ q U).hom.app
          (constantModuleSheaf ℝ realComplexPlaneModule X) =
      (pushforwardOpenRestrictionIso ℝ q U).hom.app
          (constantModuleSheaf ℝ realComplexPlaneModule X) ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (restrictedProjection q U)).map
          (restrictedConstantPlanePhase X ((Opens.map q).obj U) u).hom := by
  simp only [restrictedOrbitPlanePhase, restrictedOrbitPlaneIso,
    restrictedConstantPlanePhase, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp,
    Category.assoc, Iso.app_hom, Iso.app_inv, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The canonical coefficient-one map carries a variable phase to its
pullback on the actual restricted source. -/
theorem restrictedConstantPlanePhase_push {X Y : TopCat.{0}} (q : X ⟶ Y)
    (U : Opens Y) (u : LocallyConstant U Circle) :
    (restrictedConstantPlanePhase Y U u).hom ≫
        (coefficientRestriction ℝ U).map (constantModulePush ℝ realComplexPlaneModule q) ≫
        (pushforwardOpenRestrictionIso ℝ q U).hom.app
          (constantModuleSheaf ℝ realComplexPlaneModule X) =
      ((coefficientRestriction ℝ U).map (constantModulePush ℝ realComplexPlaneModule q) ≫
        (pushforwardOpenRestrictionIso ℝ q U).hom.app
          (constantModuleSheaf ℝ realComplexPlaneModule X)) ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (restrictedProjection q U)).map
          (restrictedConstantPlanePhase X ((Opens.map q).obj U)
            (u.comap (restrictedProjection q U).hom)).hom := by
  let P := TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (restrictedProjection q U)
  let KY := moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)
  let KX := moduleSheafRestrictScalars (algebraMap ℝ ℂ)
    (TopCat.of ((Opens.map q).obj U))
  have hm : KY.map (complexCoefficientMultiplier (TopCat.of U) u).hom ≫
      KY.map (locallyConstantSheafPush ℂ (restrictedProjection q U)) =
    KY.map (locallyConstantSheafPush ℂ (restrictedProjection q U)) ≫
      P.map (KX.map (complexCoefficientMultiplier _
        (u.comap (restrictedProjection q U).hom)).hom) := by
    have h := congrArg KY.map (locallyConstantSheafPush_phase (restrictedProjection q U) u)
    simp only [Functor.map_comp] at h
    have hmap : KY.map ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ)
        (restrictedProjection q U)).map (complexCoefficientMultiplier _
          (u.comap (restrictedProjection q U).hom)).hom) =
        P.map (KX.map (complexCoefficientMultiplier _
          (u.comap (restrictedProjection q U).hom)).hom) := by
      apply ObjectProperty.hom_ext
      ext O s x
      rfl
    exact h.trans (congrArg (fun v =>
      KY.map (locallyConstantSheafPush ℂ (restrictedProjection q U)) ≫ v) hmap)
  let e := restrictedRealLcIso X ((Opens.map q).obj U)
  let d := restrictedRealLcIso Y U
  let c := (coefficientRestriction ℝ U).map (constantModulePush ℝ realComplexPlaneModule q) ≫
    (pushforwardOpenRestrictionIso ℝ q U).hom.app
      (constantModuleSheaf ℝ realComplexPlaneModule X)
  let k := KY.map (locallyConstantSheafPush ℂ (restrictedProjection q U))
  let m := KX.map (complexCoefficientMultiplier _
    (u.comap (restrictedProjection q U).hom)).hom
  let n := KY.map (complexCoefficientMultiplier (TopCat.of U) u).hom
  have hc : c ≫ P.map e.hom = d.hom ≫ k :=
    constantModulePush_restrictedRealLcIso q U
  have h := conjugatePushSquare P e d c k m n hc hm
  change (d.hom ≫ n ≫ d.inv) ≫ c = c ≫ P.map (e.hom ≫ m ≫ e.inv)
  exact h

end
end Submission.Obl.hs304_sheet_projector_conjugacy
