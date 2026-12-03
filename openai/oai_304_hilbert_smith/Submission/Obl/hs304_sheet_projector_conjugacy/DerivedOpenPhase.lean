import Submission.Obl.hs304_sheet_projector_conjugacy.OpenPhaseModel
import Submission.Obl.hs304_sheet_projector_conjugacy.OpenConstantUnit

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters

noncomputable section

local instance derivedOpenPhaseDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance derivedOpenPhaseRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive := ⟨by intros; rfl⟩
local instance derivedOpenPhaseSourceAdditive {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (sourcePreimageRestriction ℝ q U).Additive := ⟨by intros; rfl⟩
local instance derivedOpenPhaseSourceExact {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (sourcePreimageRestriction ℝ q U).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion ((Opens.map q).obj U))
    (openInclusion_isOpenEmbedding ((Opens.map q).obj U))
local instance derivedOpenPhaseTargetExact {Y : TopCat.{0}} (U : Opens Y) :
    (topologicalRestriction ℝ U).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)

/-- An ordinary intertwining square remains exact after the ORIGINAL
push unit, without an exactness hypothesis on direct image. -/
theorem singlePushUnit_intertwines {X Y : TopCat.{0}} (q : X ⟶ Y)
    (A : RealSheaf Y) (B : RealSheaf X)
    (c : A ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).obj B)
    (a : A ⟶ A) (b : B ⟶ B)
    (h : a ≫ c = c ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).map b) :
    (DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).map a ≫
        ((DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).map c ≫
          canonicalDegreeZeroPushUnit ℝ q B) =
      ((DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).map c ≫
        canonicalDegreeZeroPushUnit ℝ q B) ≫
      (derivedPush q).map ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map b) := by
  let S := DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0
  rw [← Category.assoc, ← S.map_comp, h, S.map_comp, Category.assoc,
    ← canonicalDegreeZeroPushUnit_naturality ℝ q]
  simp only [Category.assoc]
  rfl

/-- The restricted orbit-unit comparison before its exact source
single-object comparison is discarded. -/
def restrictedOrbitDerivedUnit {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (topologicalRestriction ℝ U).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).obj
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).obj
            (constantModuleSheaf ℝ realComplexPlaneModule X))) ⟶
      (derivedPush (restrictedProjection q U)).obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of ((Opens.map q).obj U))) 0).obj
          ((sourcePreimageRestriction ℝ q U).obj
            (constantModuleSheaf ℝ realComplexPlaneModule X))) :=
  (topologicalRestriction ℝ U).rightDerivedFunctorPlus.map
      (canonicalDegreeZeroPushUnit ℝ q (constantModuleSheaf ℝ realComplexPlaneModule X)) ≫
    (derivedPushforwardOpenRestrictionIso ℝ q U).hom.app
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
        (constantModuleSheaf ℝ realComplexPlaneModule X)) ≫
    (derivedPush (restrictedProjection q U)).map
      (exactDerivedSingleIso (sourcePreimageRestriction ℝ q U) 0
        (constantModuleSheaf ℝ realComplexPlaneModule X)).hom

/-- The exact restricted orbit unit intertwines the ordinary orbit
multiplier with the pushed restricted source coefficient multiplier. -/
theorem restrictedOrbitDerivedUnit_phase {X Y : TopCat.{0}}
    (q : X ⟶ Y) (U : Opens Y) (u : LocallyConstant ((Opens.map q).obj U) Circle) :
    let σ := exactDerivedSingleIso (topologicalRestriction ℝ U) 0
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).obj
        (constantModuleSheaf ℝ realComplexPlaneModule X))
    let S := DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0
    (σ.hom ≫ S.map (restrictedOrbitPlanePhase q U u).hom ≫ σ.inv) ≫
        restrictedOrbitDerivedUnit q U =
      restrictedOrbitDerivedUnit q U ≫
        (derivedPush (restrictedProjection q U)).map
          ((DerivedCategory.Plus.singleFunctor
            (RealSheaf (TopCat.of ((Opens.map q).obj U))) 0).map
              (restrictedConstantPlanePhase X ((Opens.map q).obj U) u).hom) := by
  dsimp only
  rw [restrictedOrbitDerivedUnit, derivedPushforwardOpenRestrictionIso_single_unit]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have h := singlePushUnit_intertwines
    (X := TopCat.of ((Opens.map q).obj U)) (Y := TopCat.of U)
    (restrictedProjection q U)
    _ _ ((pushforwardOpenRestrictionIso ℝ q U).hom.app
      (constantModuleSheaf ℝ realComplexPlaneModule X)) _ _
    (restrictedOrbitPlanePhase_unit q U u)
  simpa only [derivedPush, RealSheaf, sourcePreimageRestriction, Opens.map_coe,
    Category.assoc] using
    congrArg (fun a => (exactDerivedSingleIso (topologicalRestriction ℝ U) 0 _).hom ≫ a) h

/-- The same normalized comparison for the prescribed collapse constant map. -/
def restrictedConstantDerivedUnit {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (topologicalRestriction ℝ U).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).obj
          (constantModuleSheaf ℝ realComplexPlaneModule Y)) ⟶
      (derivedPush (restrictedProjection q U)).obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of ((Opens.map q).obj U))) 0).obj
          ((sourcePreimageRestriction ℝ q U).obj
            (constantModuleSheaf ℝ realComplexPlaneModule X))) :=
  (topologicalRestriction ℝ U).rightDerivedFunctorPlus.map
      (canonicalConstantDerivedPush ℝ realComplexPlaneModule q) ≫
    (derivedPushforwardOpenRestrictionIso ℝ q U).hom.app
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
        (constantModuleSheaf ℝ realComplexPlaneModule X)) ≫
    (derivedPush (restrictedProjection q U)).map
      (exactDerivedSingleIso (sourcePreimageRestriction ℝ q U) 0
        (constantModuleSheaf ℝ realComplexPlaneModule X)).hom

/-- The original collapse constant unit intertwines the phase with its
literal source pullback through the actual open base-change comparison. -/
theorem restrictedConstantDerivedUnit_phase {X Y : TopCat.{0}}
    (q : X ⟶ Y) (U : Opens Y) (u : LocallyConstant U Circle) :
    let σ := exactDerivedSingleIso (topologicalRestriction ℝ U) 0
      (constantModuleSheaf ℝ realComplexPlaneModule Y)
    let S := DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0
    (σ.hom ≫ S.map (restrictedConstantPlanePhase Y U u).hom ≫ σ.inv) ≫
        restrictedConstantDerivedUnit q U =
      restrictedConstantDerivedUnit q U ≫
        (derivedPush (restrictedProjection q U)).map
          ((DerivedCategory.Plus.singleFunctor
            (RealSheaf (TopCat.of ((Opens.map q).obj U))) 0).map
              (restrictedConstantPlanePhase X ((Opens.map q).obj U)
                (u.comap (restrictedProjection q U).hom)).hom) := by
  dsimp only
  rw [restrictedConstantDerivedUnit, canonicalConstantDerivedPush_open_unit]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have h := singlePushUnit_intertwines
    (X := TopCat.of ((Opens.map q).obj U)) (Y := TopCat.of U)
    (restrictedProjection q U) _ _
    ((topologicalRestriction ℝ U).map (constantModulePush ℝ realComplexPlaneModule q) ≫
      (pushforwardOpenRestrictionIso ℝ q U).hom.app
        (constantModuleSheaf ℝ realComplexPlaneModule X)) _ _
    (restrictedConstantPlanePhase_push q U u)
  simpa only [derivedPush, RealSheaf, sourcePreimageRestriction, Opens.map_coe,
    Category.assoc] using
    congrArg (fun a => (exactDerivedSingleIso (topologicalRestriction ℝ U) 0 _).hom ≫ a) h

end
end Submission.Obl.hs304_sheet_projector_conjugacy
