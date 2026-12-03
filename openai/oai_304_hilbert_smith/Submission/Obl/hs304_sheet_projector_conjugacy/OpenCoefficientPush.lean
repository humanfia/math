import Submission.Obl.hs304_sheet_projector_conjugacy.RestrictedCoefficientModel

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

/-- Equality transport of section opens leaves the value at the same
underlying point unchanged. -/
theorem locallyConstantSection_eqToHom {X : TopCat.{0}} (O P : Opens X)
    (h : O = P) (s : LocallyConstant O ℂ) (x : P) :
    (show LocallyConstant P ℂ from
      ((locallyConstantModuleSheaf ℂ X).obj.map (eqToHom (congrArg op h))) s).toFun x =
      s ⟨x.1, by simpa only [h] using x.2⟩ := by
  subst P
  rfl

/-- The general ordinary open base-change map, followed by literal open
restriction of the coefficient sheaf, is the prescribed section-domain map. -/
theorem complexLcOpenIso_pushforward {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (pushforwardOpenRestrictionIso ℂ q U).app (locallyConstantModuleSheaf ℂ X) ≪≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) (restrictedProjection q U)).mapIso
          (complexLcOpenIso X ((Opens.map q).obj U)) =
      locallyConstantPushforwardRestrictionIso ℂ ℂ q U := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  ext O s
  apply LocallyConstant.ext
  intro x
  change (show LocallyConstant _ ℂ from
    ((locallyConstantModuleSheaf ℂ X).obj.map
      (eqToHom (congrArg op (openBaseChange_sectionOpens q U O.unop)))) s).toFun _ = _
  rw [locallyConstantSection_eqToHom _ _ (openBaseChange_sectionOpens q U O.unop)]
  rfl

/-- The restriction of literal precomposition is still literal
precomposition for the restricted map. -/
theorem locallyConstantSheafPush_open {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (coefficientRestriction ℂ U).map (locallyConstantSheafPush ℂ q) ≫
        (locallyConstantPushforwardRestrictionIso ℂ ℂ q U).hom =
      (complexLcOpenIso Y U).hom ≫
        locallyConstantSheafPush ℂ (restrictedProjection q U) := by
  apply ObjectProperty.hom_ext
  ext O s x
  rfl

/-- The actual canonical constant coefficient map has the same open square
in the comparison obtained by restricting its global LC model. -/
theorem constantModulePush_restrictedRealLcIso {X Y : TopCat.{0}}
    (q : X ⟶ Y) (U : Opens Y) :
    (coefficientRestriction ℝ U).map (constantModulePush ℝ realComplexPlaneModule q) ≫
        (pushforwardOpenRestrictionIso ℝ q U).hom.app
          (constantModuleSheaf ℝ realComplexPlaneModule X) ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (restrictedProjection q U)).map
          (restrictedRealLcIso X ((Opens.map q).obj U)).hom =
      (restrictedRealLcIso Y U).hom ≫
        (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)).map
          (locallyConstantSheafPush ℂ (restrictedProjection q U)) := by
  let R := coefficientRestriction ℝ U
  let P := TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (restrictedProjection q U)
  let K := moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of U)
  let eX := restrictedConstantSheafLocallyConstantIso ℂ X (algebraMap ℝ ℂ)
  let eY := restrictedConstantSheafLocallyConstantIso ℂ Y (algebraMap ℝ ℂ)
  let dX := complexLcOpenIso X ((Opens.map q).obj U)
  let dY := complexLcOpenIso Y U
  have hn := (pushforwardOpenRestrictionIso ℝ q U).hom.naturality eX.hom
  have hc := congrArg R.map
    (restrictedConstantSheafLocallyConstantIso_push ℂ (algebraMap ℝ ℂ) q)
  simp only [Functor.map_comp] at hc
  have hlc : (pushforwardOpenRestrictionIso ℝ q U).hom.app
        ((moduleSheafRestrictScalars (algebraMap ℝ ℂ) X).obj
          (locallyConstantModuleSheaf ℂ X)) ≫
      P.map ((moduleSheafRestrictScalars (algebraMap ℝ ℂ)
        (TopCat.of ((Opens.map q).obj U))).map dX.hom) =
      K.map (locallyConstantPushforwardRestrictionIso ℂ ℂ q U).hom := by
    have h := congrArg (fun e => K.map e.hom) (complexLcOpenIso_pushforward q U)
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp] at h
    have hbc : (pushforwardOpenRestrictionIso ℝ q U).hom.app
        ((moduleSheafRestrictScalars (algebraMap ℝ ℂ) X).obj
          (locallyConstantModuleSheaf ℂ X)) =
        K.map ((pushforwardOpenRestrictionIso ℂ q U).hom.app
          (locallyConstantModuleSheaf ℂ X)) := by
      rfl
    have hpush : P.map ((moduleSheafRestrictScalars (algebraMap ℝ ℂ)
        (TopCat.of ((Opens.map q).obj U))).map dX.hom) =
        K.map ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ)
          (restrictedProjection q U)).map dX.hom) := by
      rfl
    rw [hbc, hpush]
    exact h
  change R.map _ ≫ _ ≫ P.map
      ((coefficientRestriction ℝ ((Opens.map q).obj U)).map eX.hom ≫
        (moduleSheafRestrictScalars (algebraMap ℝ ℂ)
          (TopCat.of ((Opens.map q).obj U))).map dX.hom) =
    (R.map eY.hom ≫ K.map dY.hom) ≫ _
  simp only [Functor.comp_map] at hn
  rw [Functor.map_comp]
  calc
    _ = (R.map (constantModulePush ℝ realComplexPlaneModule q) ≫
        R.map ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).map eX.hom)) ≫
        ((pushforwardOpenRestrictionIso ℝ q U).hom.app _ ≫
          P.map ((moduleSheafRestrictScalars (algebraMap ℝ ℂ)
            (TopCat.of ((Opens.map q).obj U))).map dX.hom)) := by
      simpa only [R, P, constantModuleSheaf, realComplexPlaneModule, Category.assoc] using
        (congrArg (fun a => R.map
          (constantModulePush ℝ realComplexPlaneModule q) ≫ a ≫
            P.map ((moduleSheafRestrictScalars (algebraMap ℝ ℂ)
              (TopCat.of ((Opens.map q).obj U))).map dX.hom)) hn).symm
    _ = (R.map eY.hom ≫
        R.map ((moduleSheafRestrictScalars (algebraMap ℝ ℂ) Y).map
          (locallyConstantSheafPush ℂ q))) ≫
        K.map (locallyConstantPushforwardRestrictionIso ℂ ℂ q U).hom := by
      exact (congrArg₂ (fun a b => a ≫ b) hc hlc)
    _ = _ := by
      have h := congrArg K.map (locallyConstantSheafPush_open q U)
      simp only [Functor.map_comp] at h
      simp only [Category.assoc]
      exact congrArg (fun a => R.map eY.hom ≫ a) h

end
end Submission.Obl.hs304_sheet_projector_conjugacy
