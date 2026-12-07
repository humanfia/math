import Submission.Obl.hs304_sheet_projector_conjugacy.SingleSquareUnit
import Submission.Obl.hs304_sheet_projector_conjugacy.CanonicalPushNaturality
import Submission.Lib.HS304TestTopology.DerivedOpenBaseChange
import Submission.Lib.HS304SheafWitt.Basic

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance openSingleDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance openSingleRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (coefficientRestriction ℝ U).Additive := ⟨by intros; rfl⟩
local instance openSingleTopologicalAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive := ⟨by intros; rfl⟩
local instance openSingleSourceAdditive {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (sourcePreimageRestriction ℝ q U).Additive := ⟨by intros; rfl⟩
local instance openSingleSourceExact {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (sourcePreimageRestriction ℝ q U).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion ((Opens.map q).obj U))
    (openInclusion_isOpenEmbedding ((Opens.map q).obj U))
local instance openSingleTargetExact {Y : TopCat.{0}} (U : Opens Y) :
    (topologicalRestriction ℝ U).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)

/-- The prescribed sheaf-push unit is exactly the general degree-zero derived unit. -/
theorem canonicalDegreeZeroPushUnit_eq_singleDerivedUnit {X Y : TopCat.{0}}
    (q : X ⟶ Y) (A : RealSheaf X) :
    canonicalDegreeZeroPushUnit ℝ q A =
      singleDerivedUnit (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q) A := by
  simp only [canonicalDegreeZeroPushUnit, degreeZeroComparison_inv_eq_id,
    degreeZeroComparison_hom_eq_id, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [Category.comp_id]
  rfl

/-- The exact original orbit unit restricts to the exact unit of the
restricted projection, through the actual derived open base-change comparison. -/
theorem derivedPushforwardOpenRestrictionIso_single_unit {X Y : TopCat.{0}}
    (q : X ⟶ Y) (U : Opens Y) (A : RealSheaf X) :
    (topologicalRestriction ℝ U).rightDerivedFunctorPlus.map
        (canonicalDegreeZeroPushUnit ℝ q A) ≫
      (derivedPushforwardOpenRestrictionIso ℝ q U).hom.app
        ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj A) ≫
      (derivedPush (restrictedProjection q U)).map
        (exactDerivedSingleIso (sourcePreimageRestriction ℝ q U) 0 A).hom =
    (exactDerivedSingleIso (topologicalRestriction ℝ U) 0
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).obj A)).hom ≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).map
        ((pushforwardOpenRestrictionIso ℝ q U).hom.app A) ≫
      canonicalDegreeZeroPushUnit ℝ (restrictedProjection q U)
        ((sourcePreimageRestriction ℝ q U).obj A) := by
  let F := TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q
  let G := topologicalRestriction ℝ U
  let J := sourcePreimageRestriction ℝ q U
  let K := TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (restrictedProjection q U)
  letI : (F ⋙ G).Additive := ⟨by intros; rfl⟩
  letI : (J ⋙ K).Additive := ⟨by intros; rfl⟩
  letI : J.PreservesInjectiveObjects := openRestriction_preservesInjectiveObjects ℝ
    (openInclusion ((Opens.map q).obj U))
    (openInclusion_isOpenEmbedding ((Opens.map q).obj U))
  let e : F ⋙ G ≅ J ⋙ K := pushforwardOpenRestrictionIso ℝ q U
  have h := singleDerivedUnit_square F G J K e A
  simpa only [canonicalDegreeZeroPushUnit_eq_singleDerivedUnit,
    derivedPushforwardOpenRestrictionIso, derivedPush, RealSheaf, e, F, G, J, K] using h

end
end Submission.Obl.hs304_sheet_projector_conjugacy
