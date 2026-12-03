import Submission.Obl.hs304_sheet_projector_conjugacy.OpenSingleUnit
import Submission.Obl.hs304_sheet_projector_conjugacy.ExactSingleNaturality

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance openConstantUnitDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance openConstantUnitRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive := ⟨by intros; rfl⟩
local instance openConstantUnitSourceAdditive {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (sourcePreimageRestriction ℝ q U).Additive := ⟨by intros; rfl⟩
local instance openConstantUnitSourceExact {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (sourcePreimageRestriction ℝ q U).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion ((Opens.map q).obj U))
    (openInclusion_isOpenEmbedding ((Opens.map q).obj U))
local instance openConstantUnitTargetExact {Y : TopCat.{0}} (U : Opens Y) :
    (topologicalRestriction ℝ U).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)

/-- Restrict the prescribed constant derived push map through the named
open comparison. Both ordinary constants and the derived unit remain fixed. -/
theorem canonicalConstantDerivedPush_open_unit {X Y : TopCat.{0}}
    (q : X ⟶ Y) (U : Opens Y) (A : ModuleCat.{0} ℝ) :
    (topologicalRestriction ℝ U).rightDerivedFunctorPlus.map
        (canonicalConstantDerivedPush ℝ A q) ≫
      (derivedPushforwardOpenRestrictionIso ℝ q U).hom.app
        ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
          (constantModuleSheaf ℝ A X)) ≫
      (derivedPush (restrictedProjection q U)).map
        (exactDerivedSingleIso (sourcePreimageRestriction ℝ q U) 0
          (constantModuleSheaf ℝ A X)).hom =
    (exactDerivedSingleIso (topologicalRestriction ℝ U) 0
        (constantModuleSheaf ℝ A Y)).hom ≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).map
        ((topologicalRestriction ℝ U).map (constantModulePush ℝ A q) ≫
          (pushforwardOpenRestrictionIso ℝ q U).hom.app
            (constantModuleSheaf ℝ A X)) ≫
      canonicalDegreeZeroPushUnit ℝ (restrictedProjection q U)
        ((sourcePreimageRestriction ℝ q U).obj (constantModuleSheaf ℝ A X)) := by
  let R := (topologicalRestriction ℝ U).rightDerivedFunctorPlus
  let S := DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0
  let P := DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0
  rw [canonicalConstantDerivedPush, R.map_comp]
  simp only [Category.assoc]
  rw [derivedPushforwardOpenRestrictionIso_single_unit]
  rw [← Category.assoc, exactDerivedSingleIso_naturality]
  simp only [RealSheaf, Functor.map_comp, Category.assoc]

end
end Submission.Obl.hs304_sheet_projector_conjugacy
