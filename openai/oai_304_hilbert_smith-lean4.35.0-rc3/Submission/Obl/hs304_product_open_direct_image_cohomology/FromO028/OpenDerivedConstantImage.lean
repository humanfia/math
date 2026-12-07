-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/OpenDerivedConstantImage.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.DerivedConstantPullback
import Submission.Lib.HS304TestTopology.DerivedOpenBaseChange
import Submission.Lib.HS304TestTopology.OpenSquareBaseChange
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.ExactDerivedHomology
import Submission.Lib.HS304SheafWitt.Basic

/-! Actual restriction of constant-coefficient derived images and their cohomology. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

local instance openImageDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance openImageRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive where
  map_add := by intros; rfl

local instance openImageRestrictionExact {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)

/-- Actual chosen derived open restriction sends canonical coefficients to
canonical coefficients via the specified inverse-image comparisons. -/
def derivedOpenConstantIso (X : TopCat.{0}) (U : Opens X) :
    (topologicalRestriction ℝ U).rightDerivedFunctorPlus.obj (realConstantComplex X) ≅
      realConstantComplex (TopCat.of U) :=
  (derivedOpenRestrictionPullbackIso ℝ (openInclusion U)
    (openInclusion_isOpenEmbedding U)).app (realConstantComplex X) ≪≫
    derivedConstantPullbackIso ℝ (ModuleCat.of ℝ ℝ) (openInclusion U)

/-- Accepted actual open base change, with its constant coefficient endpoint
identified by the normalized inverse-image map. -/
def derivedConstantImageOpenIso {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (topologicalRestriction ℝ U).rightDerivedFunctorPlus.obj
        ((derivedPush q).obj (realConstantComplex X)) ≅
      (derivedPush (restrictedProjection q U)).obj
        (realConstantComplex (TopCat.of ((Opens.map q).obj U))) :=
  (derivedPushforwardOpenRestrictionIso ℝ q U).app (realConstantComplex X) ≪≫
    (derivedPush (restrictedProjection q U)).mapIso
      (derivedOpenConstantIso X ((Opens.map q).obj U))

/-- Ordinary open restriction of every actual cohomology sheaf is computed
by the actual derived image over that open subset. -/
def constantImageOpenCohomologyIso {X Y : TopCat.{0}} (q : X ⟶ Y)
    (U : Opens Y) (i : ℤ) :
    (topologicalRestriction ℝ U).obj
        (cohomologySheaf Y ((derivedPush q).obj (realConstantComplex X)) i) ≅
      cohomologySheaf (TopCat.of U)
        ((derivedPush (restrictedProjection q U)).obj
          (realConstantComplex (TopCat.of ((Opens.map q).obj U)))) i :=
  Submission.Obl.hs304_open_core_image_duality.AmbientSupport.exactDerivedHomologyObjIso
      (topologicalRestriction ℝ U) ((derivedPush q).obj (realConstantComplex X)) i ≪≫
    (DerivedCategory.Plus.homologyFunctor (RealSheaf (TopCat.of U)) i).mapIso
      (derivedConstantImageOpenIso q U)

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
