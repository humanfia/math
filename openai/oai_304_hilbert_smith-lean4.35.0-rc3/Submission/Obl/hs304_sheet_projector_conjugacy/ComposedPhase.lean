import Submission.Obl.hs304_sheet_projector_conjugacy.ComposedOpenPush
import Submission.Obl.hs304_sheet_projector_conjugacy.OpenPhaseTransport

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Functor TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters

noncomputable section

local instance composedPhaseDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance composedPhaseRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive := ⟨by intros; rfl⟩
local instance composedPhaseSourceAdditive {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (sourcePreimageRestriction ℝ q U).Additive := ⟨by intros; rfl⟩
local instance composedPhaseRestrictionExact {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)

/-- The two original coefficient units in exactly the order of the
canonical orbitComparison and collapseComparison. -/
def orbitCollapseUnit {X₀ X₁ X₂ X₃ : TopCat.{0}}
    (c : X₀ ⟶ X₁) (q : X₁ ⟶ X₂) (t : X₂ ⟶ X₃) :
    (derivedPush t).obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf X₂) 0).obj
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).obj
            (constantModuleSheaf ℝ realComplexPlaneModule X₁))) ⟶
      (derivedPush (c ≫ q ≫ t)).obj (Chart.coefficient X₀) :=
  (derivedPush t).map
      (canonicalDegreeZeroPushUnit ℝ q (constantModuleSheaf ℝ realComplexPlaneModule X₁)) ≫
    (derivedPushforwardCompIso ℝ q t).inv.app (Chart.coefficient X₁) ≫
    (derivedPush (q ≫ t)).map (canonicalConstantDerivedPush ℝ realComplexPlaneModule c) ≫
    (derivedPushforwardCompIso ℝ c (q ≫ t)).inv.app (Chart.coefficient X₀)

/-- The test push of the literal open orbit coefficient phase. -/
def testOpenOrbitPhase {X₁ X₂ X₃ : TopCat.{0}}
    (q : X₁ ⟶ X₂) (t : X₂ ⟶ X₃) (U : Opens X₃)
    (u : LocallyConstant ((Opens.map q).obj ((Opens.map t).obj U)) Circle) :
    (topologicalRestriction ℝ U).rightDerivedFunctorPlus.obj
        ((derivedPush t).obj
          ((DerivedCategory.Plus.singleFunctor (RealSheaf X₂) 0).obj
            ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).obj
              (constantModuleSheaf ℝ realComplexPlaneModule X₁)))) ≅
      (topologicalRestriction ℝ U).rightDerivedFunctorPlus.obj
        ((derivedPush t).obj
          ((DerivedCategory.Plus.singleFunctor (RealSheaf X₂) 0).obj
            ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).obj
              (constantModuleSheaf ℝ realComplexPlaneModule X₁)))) :=
  (derivedPushforwardOpenRestrictionIso ℝ t U).app _ ≪≫
    (derivedPush (restrictedProjection t U)).mapIso
      (derivedRestrictedOrbitPlanePhase q ((Opens.map t).obj U) u) ≪≫
    ((derivedPushforwardOpenRestrictionIso ℝ t U).app _).symm

/-- The composed open comparison factors the original two-unit morphism
into precisely the two restricted canonical unit maps. -/
theorem composedOpenPush_units_factor {X₀ X₁ X₂ X₃ : TopCat.{0}}
    (c : X₀ ⟶ X₁) (q : X₁ ⟶ X₂) (t : X₂ ⟶ X₃) (U : Opens X₃) :
    let U₂ := (Opens.map t).obj U
    let U₁ := (Opens.map q).obj U₂
    let U₀ := (Opens.map c).obj U₁
    let c' := restrictedProjection c U₁
    let q' := restrictedProjection q U₂
    let t' := restrictedProjection t U
    let P := (DerivedCategory.Plus.singleFunctor (RealSheaf X₂) 0).obj
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).obj
        (constantModuleSheaf ℝ realComplexPlaneModule X₁))
    let A := Chart.coefficient X₁
    let B := Chart.coefficient X₀
    let kq := (topologicalRestriction ℝ U₂).rightDerivedFunctorPlus.map
        (canonicalDegreeZeroPushUnit ℝ q (constantModuleSheaf ℝ realComplexPlaneModule X₁)) ≫
      (derivedPushforwardOpenRestrictionIso ℝ q U₂).hom.app A
    let kc := (topologicalRestriction ℝ U₁).rightDerivedFunctorPlus.map
        (canonicalConstantDerivedPush ℝ realComplexPlaneModule c) ≫
      (derivedPushforwardOpenRestrictionIso ℝ c U₁).hom.app B
    (topologicalRestriction ℝ U).rightDerivedFunctorPlus.map (orbitCollapseUnit c q t) ≫
        (composedOpenPushIso c q t U).hom.app B =
      (derivedPushforwardOpenRestrictionIso ℝ t U).hom.app P ≫
        (derivedPush t').map (kq ≫ (derivedPush q').map kc) ≫
        (threePushIso c' q' t').inv.app
          ((topologicalRestriction ℝ U₀).rightDerivedFunctorPlus.obj B) := by
  dsimp only
  let U₂ := (Opens.map t).obj U
  let U₁ := (Opens.map q).obj U₂
  let U₀ := (Opens.map c).obj U₁
  let P := (DerivedCategory.Plus.singleFunctor (RealSheaf X₂) 0).obj
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).obj
      (constantModuleSheaf ℝ realComplexPlaneModule X₁))
  let A := Chart.coefficient X₁
  let B := Chart.coefficient X₀
  let u := canonicalDegreeZeroPushUnit ℝ q (constantModuleSheaf ℝ realComplexPlaneModule X₁)
  let v := canonicalConstantDerivedPush ℝ realComplexPlaneModule c
  let R := (topologicalRestriction ℝ U).rightDerivedFunctorPlus
  have hm := threePushIso_comparison c q t P A B u v
  have hf := twoOpenUnits_factor (derivedPush c) (derivedPush q) (derivedPush t)
    (topologicalRestriction ℝ U₀).rightDerivedFunctorPlus
    (topologicalRestriction ℝ U₁).rightDerivedFunctorPlus
    (topologicalRestriction ℝ U₂).rightDerivedFunctorPlus R
    (derivedPush (restrictedProjection c U₁)) (derivedPush (restrictedProjection q U₂))
    (derivedPush (restrictedProjection t U))
    (derivedPushforwardOpenRestrictionIso ℝ c U₁)
    (derivedPushforwardOpenRestrictionIso ℝ q U₂)
    (derivedPushforwardOpenRestrictionIso ℝ t U) u v
  let w := (derivedPushforwardOpenRestrictionIso ℝ t U).hom.app
      ((derivedPush q).obj ((derivedPush c).obj B)) ≫
    (derivedPush (restrictedProjection t U)).map
      ((derivedPushforwardOpenRestrictionIso ℝ q U₂).hom.app ((derivedPush c).obj B)) ≫
    (derivedPush (restrictedProjection t U)).map
      ((derivedPush (restrictedProjection q U₂)).map
        ((derivedPushforwardOpenRestrictionIso ℝ c U₁).hom.app B))
  let ε := (threePushIso (restrictedProjection c U₁) (restrictedProjection q U₂)
    (restrictedProjection t U)).inv.app
      ((topologicalRestriction ℝ U₀).rightDerivedFunctorPlus.obj B)
  have h₁ := congrArg (fun a => a ≫ w ≫ ε) (congrArg R.map hm)
  have h₂ : R.map ((derivedPush t).map (u ≫ (derivedPush q).map v)) ≫ w ≫ ε =
      ((derivedPushforwardOpenRestrictionIso ℝ t U).hom.app P ≫
        (derivedPush (restrictedProjection t U)).map
          (((topologicalRestriction ℝ U₂).rightDerivedFunctorPlus.map u ≫
            (derivedPushforwardOpenRestrictionIso ℝ q U₂).hom.app A) ≫
            (derivedPush (restrictedProjection q U₂)).map
              ((topologicalRestriction ℝ U₁).rightDerivedFunctorPlus.map v ≫
                (derivedPushforwardOpenRestrictionIso ℝ c U₁).hom.app B))) ≫ ε := by
    simpa only [w, P, A, B, Chart.coefficient, constantComplexFunctor,
      Functor.comp_obj, Category.assoc] using congrArg (fun a => a ≫ ε) hf
  simpa only [composedOpenPushIso, orbitCollapseUnit, R, U₂, U₁, U₀, P, A, B, u, v, w, ε,
    Iso.trans_hom, Iso.symm_hom, Iso.app_hom, NatTrans.comp_app,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app,
    Functor.comp_obj, Functor.comp_map, Functor.map_comp, Category.assoc] using h₁.trans h₂

/-- The literal orbit phase is carried by the original two coefficient
units to its literal source pullback under the composed natural comparison. -/
theorem composedOrbitCollapse_phase {X₀ X₁ X₂ X₃ : TopCat.{0}}
    (c : X₀ ⟶ X₁) (q : X₁ ⟶ X₂) (t : X₂ ⟶ X₃) (U : Opens X₃)
    (u : LocallyConstant ((Opens.map q).obj ((Opens.map t).obj U)) Circle) :
    let U₁ := (Opens.map q).obj ((Opens.map t).obj U)
    let U₀ := (Opens.map c).obj U₁
    (testOpenOrbitPhase q t U u).hom ≫
        (topologicalRestriction ℝ U).rightDerivedFunctorPlus.map (orbitCollapseUnit c q t) ≫
        (composedOpenPushIso c q t U).hom.app (Chart.coefficient X₀) =
      (topologicalRestriction ℝ U).rightDerivedFunctorPlus.map (orbitCollapseUnit c q t) ≫
        (composedOpenPushIso c q t U).hom.app (Chart.coefficient X₀) ≫
        (derivedPush (restrictedProjection (c ≫ q ≫ t) U)).map
          (derivedRestrictedConstantPlanePhase X₀ U₀
            (u.comap (restrictedProjection c U₁).hom)).hom := by
  dsimp only
  let U₂ := (Opens.map t).obj U
  let U₁ := (Opens.map q).obj U₂
  let U₀ := (Opens.map c).obj U₁
  let c' := restrictedProjection c U₁
  let q' := restrictedProjection q U₂
  let t' := restrictedProjection t U
  let P := (DerivedCategory.Plus.singleFunctor (RealSheaf X₂) 0).obj
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).obj
      (constantModuleSheaf ℝ realComplexPlaneModule X₁))
  let A := Chart.coefficient X₁
  let B := Chart.coefficient X₀
  let kq := (topologicalRestriction ℝ U₂).rightDerivedFunctorPlus.map
      (canonicalDegreeZeroPushUnit ℝ q (constantModuleSheaf ℝ realComplexPlaneModule X₁)) ≫
    (derivedPushforwardOpenRestrictionIso ℝ q U₂).hom.app A
  let kc := (topologicalRestriction ℝ U₁).rightDerivedFunctorPlus.map
      (canonicalConstantDerivedPush ℝ realComplexPlaneModule c) ≫
    (derivedPushforwardOpenRestrictionIso ℝ c U₁).hom.app B
  let φP := (derivedRestrictedOrbitPlanePhase q U₂ u).hom
  let φA := (derivedRestrictedConstantPlanePhase X₁ U₁ u).hom
  let φB := (derivedRestrictedConstantPlanePhase X₀ U₀
    (u.comap (restrictedProjection c U₁).hom)).hom
  let L := kq ≫ (derivedPush q').map kc
  let m := (derivedPushforwardOpenRestrictionIso ℝ t U).hom.app P ≫ (derivedPush t').map L
  let ε := (threePushIso c' q' t').inv.app
    ((topologicalRestriction ℝ U₀).rightDerivedFunctorPlus.obj B)
  have hq : φP ≫ kq = kq ≫ (derivedPush q').map φA := orbitPhase_open_push q U₂ u
  have hc : φA ≫ kc = kc ≫ (derivedPush c').map φB := constantPhase_open_push c U₁ u
  have hmix := twoUnits_phase (derivedPush c') (derivedPush q') kq kc φP φA φB hq hc
  have ht := congrArg (derivedPush t').map hmix
  simp only [Functor.map_comp] at ht
  have hm : (testOpenOrbitPhase q t U u).hom ≫ m =
      m ≫ (derivedPush t').map ((derivedPush q').map ((derivedPush c').map φB)) := by
    simpa only [testOpenOrbitPhase, derivedRestrictedOrbitPlanePhase, m, L, φP,
      P, U₂, t', Functor.map_comp, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
      Category.assoc, Iso.inv_hom_id_app_assoc] using
        congrArg (fun a => (derivedPushforwardOpenRestrictionIso ℝ t U).hom.app P ≫ a) ht
  have hε := (threePushIso c' q' t').inv.naturality φB
  simp only [Functor.comp_map] at hε
  have hfull : (testOpenOrbitPhase q t U u).hom ≫ (m ≫ ε) =
      (m ≫ ε) ≫ (derivedPush (X := TopCat.of U₀) (Y := TopCat.of U)
        (restrictedProjection (c ≫ q ≫ t) U)).map φB := by
    calc
      _ = ((testOpenOrbitPhase q t U u).hom ≫ m) ≫ ε := by
        simp only [m, Category.assoc]
      _ = (m ≫ (derivedPush t').map ((derivedPush q').map ((derivedPush c').map φB))) ≫ ε :=
        congrArg (fun a => a ≫ ε) hm
      _ = _ := by
        have he := congrArg (fun a => m ≫ a) hε
        simp only [ε, B, Chart.coefficient, constantComplexFunctor, Functor.comp_obj,
          Category.assoc] at he ⊢
        convert he using 1 <;> rfl
  have hf : (topologicalRestriction ℝ U).rightDerivedFunctorPlus.map
      (orbitCollapseUnit c q t) ≫ (composedOpenPushIso c q t U).hom.app B = m ≫ ε := by
    simpa only [m, L, ε, kq, kc, U₂, U₁, U₀, c', q', t', P, A, B,
      Category.assoc] using composedOpenPush_units_factor c q t U
  rw [← hf] at hfull
  simpa only [φB, U₀, U₁, U₂, B, Category.assoc] using hfull

end
end Submission.Obl.hs304_sheet_projector_conjugacy
