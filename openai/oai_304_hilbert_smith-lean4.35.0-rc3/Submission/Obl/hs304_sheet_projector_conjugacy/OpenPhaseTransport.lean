import Submission.Obl.hs304_sheet_projector_conjugacy.DerivedOpenPhase
import Submission.Obl.hs304_sheet_projector_conjugacy.FunctorPhaseTransport

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters

noncomputable section

local instance openPhaseTransportDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance openPhaseTransportRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive := ⟨by intros; rfl⟩
local instance openPhaseTransportSourceAdditive {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (sourcePreimageRestriction ℝ q U).Additive := ⟨by intros; rfl⟩
local instance openPhaseTransportSourceExact {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (sourcePreimageRestriction ℝ q U).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion ((Opens.map q).obj U))
    (openInclusion_isOpenEmbedding ((Opens.map q).obj U))
local instance openPhaseTransportTargetExact {Y : TopCat.{0}} (U : Opens Y) :
    (topologicalRestriction ℝ U).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)

/-- The variable phase on the actual derived restriction of canonical constants. -/
def derivedRestrictedConstantPlanePhase (X : TopCat.{0}) (U : Opens X)
    (u : LocallyConstant U Circle) :
    (topologicalRestriction ℝ U).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
          (constantModuleSheaf ℝ realComplexPlaneModule X)) ≅
      (topologicalRestriction ℝ U).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
          (constantModuleSheaf ℝ realComplexPlaneModule X)) :=
  exactDerivedSingleIso (topologicalRestriction ℝ U) 0
      (constantModuleSheaf ℝ realComplexPlaneModule X) ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).mapIso
      (restrictedConstantPlanePhase X U u) ≪≫
    (exactDerivedSingleIso (topologicalRestriction ℝ U) 0
      (constantModuleSheaf ℝ realComplexPlaneModule X)).symm

/-- The orbit phase before moving the restricted orbit sheaf into degree zero. -/
def derivedRestrictedOrbitPlanePhase {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y)
    (u : LocallyConstant ((Opens.map q).obj U) Circle) :
    (topologicalRestriction ℝ U).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).obj
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).obj
            (constantModuleSheaf ℝ realComplexPlaneModule X))) ≅
      (topologicalRestriction ℝ U).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).obj
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).obj
            (constantModuleSheaf ℝ realComplexPlaneModule X))) :=
  exactDerivedSingleIso (topologicalRestriction ℝ U) 0
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).obj
        (constantModuleSheaf ℝ realComplexPlaneModule X)) ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).mapIso
      (restrictedOrbitPlanePhase q U u) ≪≫
    (exactDerivedSingleIso (topologicalRestriction ℝ U) 0
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).obj
        (constantModuleSheaf ℝ realComplexPlaneModule X))).symm

/-- The original orbit unit carries the actual restricted orbit phase to
the actual derived restriction of its source phase. -/
theorem orbitPhase_open_push {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y)
    (u : LocallyConstant ((Opens.map q).obj U) Circle) :
    (derivedRestrictedOrbitPlanePhase q U u).hom ≫
        ((topologicalRestriction ℝ U).rightDerivedFunctorPlus.map
          (canonicalDegreeZeroPushUnit ℝ q (constantModuleSheaf ℝ realComplexPlaneModule X)) ≫
          (derivedPushforwardOpenRestrictionIso ℝ q U).hom.app
            ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
              (constantModuleSheaf ℝ realComplexPlaneModule X))) =
      ((topologicalRestriction ℝ U).rightDerivedFunctorPlus.map
          (canonicalDegreeZeroPushUnit ℝ q (constantModuleSheaf ℝ realComplexPlaneModule X)) ≫
          (derivedPushforwardOpenRestrictionIso ℝ q U).hom.app
            ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
              (constantModuleSheaf ℝ realComplexPlaneModule X))) ≫
        (derivedPush (restrictedProjection q U)).map
          (derivedRestrictedConstantPlanePhase X ((Opens.map q).obj U) u).hom := by
  let P := derivedPush (restrictedProjection q U)
  let σ := exactDerivedSingleIso (sourcePreimageRestriction ℝ q U) 0
    (constantModuleSheaf ℝ realComplexPlaneModule X)
  have h := restrictedOrbitDerivedUnit_phase q U u
  let k := (topologicalRestriction ℝ U).rightDerivedFunctorPlus.map
      (canonicalDegreeZeroPushUnit ℝ q (constantModuleSheaf ℝ realComplexPlaneModule X)) ≫
    (derivedPushforwardOpenRestrictionIso ℝ q U).hom.app
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
        (constantModuleSheaf ℝ realComplexPlaneModule X))
  let b := P.map ((DerivedCategory.Plus.singleFunctor
    (RealSheaf (TopCat.of ((Opens.map q).obj U))) 0).map
      (restrictedConstantPlanePhase X ((Opens.map q).obj U) u).hom)
  have h' : (derivedRestrictedOrbitPlanePhase q U u).hom ≫
      (k ≫ (P.mapIso σ).hom) = (k ≫ (P.mapIso σ).hom) ≫ b := by
    simpa only [derivedRestrictedOrbitPlanePhase, restrictedOrbitDerivedUnit, k, b, P, σ,
      Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc] using h
  have hr := intertwines_of_postcompose_iso k (P.mapIso σ) _ b h'
  simpa only [k, b, restrictedOrbitDerivedUnit, derivedRestrictedOrbitPlanePhase,
    derivedRestrictedConstantPlanePhase, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, P, σ, Category.assoc] using hr

/-- The prescribed collapse constant unit carries the actual restricted
coefficient phase to its literal pullback on the open sphere source. -/
theorem constantPhase_open_push {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y)
    (u : LocallyConstant U Circle) :
    (derivedRestrictedConstantPlanePhase Y U u).hom ≫
        ((topologicalRestriction ℝ U).rightDerivedFunctorPlus.map
          (canonicalConstantDerivedPush ℝ realComplexPlaneModule q) ≫
          (derivedPushforwardOpenRestrictionIso ℝ q U).hom.app
            ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
              (constantModuleSheaf ℝ realComplexPlaneModule X))) =
      ((topologicalRestriction ℝ U).rightDerivedFunctorPlus.map
          (canonicalConstantDerivedPush ℝ realComplexPlaneModule q) ≫
          (derivedPushforwardOpenRestrictionIso ℝ q U).hom.app
            ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
              (constantModuleSheaf ℝ realComplexPlaneModule X))) ≫
        (derivedPush (restrictedProjection q U)).map
          (derivedRestrictedConstantPlanePhase X ((Opens.map q).obj U)
            (u.comap (restrictedProjection q U).hom)).hom := by
  let P := derivedPush (restrictedProjection q U)
  let σ := exactDerivedSingleIso (sourcePreimageRestriction ℝ q U) 0
    (constantModuleSheaf ℝ realComplexPlaneModule X)
  have h := restrictedConstantDerivedUnit_phase q U u
  let k := (topologicalRestriction ℝ U).rightDerivedFunctorPlus.map
      (canonicalConstantDerivedPush ℝ realComplexPlaneModule q) ≫
    (derivedPushforwardOpenRestrictionIso ℝ q U).hom.app
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
        (constantModuleSheaf ℝ realComplexPlaneModule X))
  let b := P.map ((DerivedCategory.Plus.singleFunctor
    (RealSheaf (TopCat.of ((Opens.map q).obj U))) 0).map
      (restrictedConstantPlanePhase X ((Opens.map q).obj U)
        (u.comap (restrictedProjection q U).hom)).hom)
  have h' : (derivedRestrictedConstantPlanePhase Y U u).hom ≫
      (k ≫ (P.mapIso σ).hom) = (k ≫ (P.mapIso σ).hom) ≫ b := by
    simpa only [derivedRestrictedConstantPlanePhase, restrictedConstantDerivedUnit, k, b, P, σ,
      Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc] using h
  have hr := intertwines_of_postcompose_iso k (P.mapIso σ) _ b h'
  simpa only [k, b, restrictedConstantDerivedUnit, derivedRestrictedConstantPlanePhase,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
    Functor.map_comp, P, σ, Category.assoc] using hr

end
end Submission.Obl.hs304_sheet_projector_conjugacy
