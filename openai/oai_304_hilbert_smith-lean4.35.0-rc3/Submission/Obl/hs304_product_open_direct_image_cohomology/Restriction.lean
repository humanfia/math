import Submission.Obl.hs304_product_open_direct_image_cohomology.DegreeZero
import Submission.Lib.HS304TestTopology.DerivedOpenBaseChange
import Submission.Lib.HS304TestTopology.DerivedCanonicalConstants
import Submission.Lib.HS304DerivedSheaves.SheafComposition
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.ExactDerivedHomology
import Submission.Obl.hs304_verdier_sphere_line.ConstantSheaf

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_product_open_direct_image_cohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance restrictionDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance restrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive where
  map_add := by intros; rfl
local instance restrictionExact {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)
local instance restrictionPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive where
  map_add := by intros; rfl

/-- Restricting the actual constant complex to an open gives the actual constant complex. -/
def openConstantComplexIso (X : TopCat.{0}) (U : Opens X) :
    (topologicalRestriction ℝ U).rightDerivedFunctorPlus.obj (realConstantComplex X) ≅
      realConstantComplex (TopCat.of U) :=
  exactDerivedSingleIso (topologicalRestriction ℝ U) 0 (realConstant X) ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).mapIso
      ((topologicalRestriction ℝ U).mapIso
          (Submission.Obl.hs304_verdier_sphere_line.realConstantIsoLC X) ≪≫
        Submission.Obl.hs304_verdier_sphere_line.pullbackLC
          (ι := openInclusion U) (openInclusion_isOpenEmbedding U) ≪≫
        (Submission.Obl.hs304_verdier_sphere_line.realConstantIsoLC (TopCat.of U)).symm)

/-- Open base change and a product trivialization identify the actual derived images. -/
def restrictedDerivedProductIso {X Y : TopCat.{0}} (f : X ⟶ Y) (W : Opens Y)
    (F : TopCat.{0}) (e : {x : X // f x ∈ W} ≃ₜ (W × F))
    (he : ∀ x : {x : X // f x ∈ W}, ((e x).1 : Y) = f x.1) :
    (topologicalRestriction ℝ W).rightDerivedFunctorPlus.obj
        ((derivedPush f).obj (realConstantComplex X)) ≅
      (derivedPush (productProjection (TopCat.of W) F)).obj
        (realConstantComplex (TopCat.of (W × F))) := by
  let Q := TopCat.of {x : X // f x ∈ W}
  let E : Q ≅ TopCat.of (W × F) := TopCat.isoOfHomeo e
  let p := productProjection (TopCat.of W) F
  have hp : E.hom ≫ p = restrictedProjection f W := by
    ext x
    exact he x
  haveI := canonicalConstantDerivedPush_isIso_of_iso ℝ (ModuleCat.of ℝ ℝ) E
  let eC : (derivedPush E.hom).obj (realConstantComplex Q) ≅
      realConstantComplex (TopCat.of (W × F)) :=
    (asIso (canonicalConstantDerivedPush ℝ (ModuleCat.of ℝ ℝ) E.hom)).symm
  let eP : (derivedPush (restrictedProjection f W)).obj (realConstantComplex Q) ≅
      (derivedPush p).obj (realConstantComplex (TopCat.of (W × F))) :=
    (eqToIso (congrArg (fun k : Q ⟶ TopCat.of W => derivedPush k) hp)).symm.app
        (realConstantComplex Q) ≪≫
      (derivedPushforwardCompIso ℝ E.hom p).app (realConstantComplex Q) ≪≫
      (derivedPush p).mapIso eC
  exact (derivedPushforwardOpenRestrictionIso ℝ f W).app (realConstantComplex X) ≪≫
    (derivedPush (restrictedProjection f W)).mapIso
      (openConstantComplexIso X ((Opens.map f).obj W)) ≪≫ eP

/-- The cohomology-level comparison uses exact ordinary restriction on the left. -/
def restrictedCohomologyProductIso {X Y : TopCat.{0}} (f : X ⟶ Y) (W : Opens Y)
    (F : TopCat.{0}) (e : {x : X // f x ∈ W} ≃ₜ (W × F))
    (he : ∀ x : {x : X // f x ∈ W}, ((e x).1 : Y) = f x.1) (r : ℤ) :
    (W.isOpenEmbedding.sheafPullback (ModuleCat.{0} ℝ)).obj
      (cohomologySheaf Y ((derivedPush f).obj (realConstantComplex X)) r) ≅
      cohomologySheaf (TopCat.of W)
        ((derivedPush (productProjection (TopCat.of W) F)).obj
          (realConstantComplex (TopCat.of (W × F)))) r :=
  Submission.Obl.hs304_open_core_image_duality.AmbientSupport.exactDerivedHomologyObjIso
      (topologicalRestriction ℝ W) ((derivedPush f).obj (realConstantComplex X)) r ≪≫
    (DerivedCategory.Plus.homologyFunctor (RealSheaf (TopCat.of W)) r).mapIso
      (restrictedDerivedProductIso f W F e he)

end

end Submission.Obl.hs304_product_open_direct_image_cohomology
