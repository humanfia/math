import Submission.Obl.hs304_compact_character_class_covariance.LocalStalkSpanning
import Submission.Obl.hs304_compact_character_class_covariance.ModuleRoofs
import Submission.Lib.HS304TestTopology.OpenSquareBaseChange
import Submission.Lib.HS304DerivedSheaves.DerivedPullback

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Lib.HS304DerivedSheaves
open Submission.Obl.hs304_verdier_sphere_line
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance realStalkSpanningChoice (X : TopCat.{0}) :
    HasDerivedCategory.{1} (RealSheaf X) := derivedChoice X
local instance realStalkSpanningRawChoice (X : Type) [TopologicalSpace X] :
    HasDerivedCategory.{1}
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)) :=
  derivedChoice (TopCat.of X)
local instance realStalkSpanningAdditive {X : TopCat.{0}} (U : Opens X) :
    (coefficientRestriction ℝ U).Additive := cycleRestrictionAdditive U
local instance realStalkSpanningExact {X : TopCat.{0}} (U : Opens X) :
    (coefficientRestriction ℝ U).PreservesHomology := cycleRestrictionExact U

/-- The natural stalk comparison expressed on actual inverse image,
using the section-pinned open-restriction comparison. -/
def actualOpenCohomologyStalkIso (X : TopCat.{0}) (U : Opens X) (x : U) (q : ℤ) :
    derivedPullback (R := ℝ) (openInclusion U) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (TopCat.of U)) q ⋙
        Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x ≅
      DerivedCategory.Plus.homologyFunctor (RealSheaf X) q ⋙
        Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x.val :=
  Functor.isoWhiskerRight
      (derivedOpenRestrictionPullbackIso ℝ (openInclusion U)
        (openInclusion_isOpenEmbedding U)).symm _ ≪≫
    derivedOpenCohomologyStalkIso X U x q

theorem actualOpenCohomologyStalkIso_hom (X : TopCat.{0}) (U : Opens X)
    (x : U) (q : ℤ) (A : Ambient X) :
    (actualOpenCohomologyStalkIso X U x q).hom.app A =
      (DerivedCategory.Plus.homologyFunctor (RealSheaf (TopCat.of U)) q ⋙
        Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x).map
          ((derivedOpenRestrictionPullbackIso ℝ (openInclusion U)
            (openInclusion_isOpenEmbedding U)).inv.app A) ≫
        (derivedOpenCohomologyStalkIso X U x q).hom.app A := rfl

/-- Local classes from the canonical real constant single span every
actual stalk, using actual inverse image throughout. -/
theorem cohomology_stalk_local_real_single_spans (X : TopCat.{0})
    (A : Ambient X) (q : ℤ) (y : X) (x : sheafStalk X (cohomologySheaf X A q) y) :
    ∃ (U : Opens X) (hy : y ∈ U)
      (g : (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) q).obj
        (realConstant (TopCat.of U)) ⟶
          (derivedPullback (R := ℝ) (openInclusion U)).obj A)
      (w : (DerivedCategory.Plus.homologyFunctor (RealSheaf (TopCat.of U)) q ⋙
        Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) (⟨y, hy⟩ : U)).obj
          ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) q).obj
            (realConstant (TopCat.of U)))),
      (actualOpenCohomologyStalkIso X U ⟨y, hy⟩ q).hom.app A
        (((DerivedCategory.Plus.homologyFunctor (RealSheaf (TopCat.of U)) q ⋙
          Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) (⟨y, hy⟩ : U)).map g) w) = x := by
  obtain ⟨U, hy, g, w, hx⟩ := cohomology_stalk_local_single_spans X A q y x
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf (TopCat.of U)) q ⋙
    Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) (⟨y, hy⟩ : U)
  let eP := (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) q).mapIso
    (realConstantIsoLC (TopCat.of U))
  let eA := (derivedOpenRestrictionPullbackIso ℝ (openInclusion U)
    (openInclusion_isOpenEmbedding U)).app A
  refine ⟨U, hy, eP.hom ≫ g ≫ eA.hom, H.map eP.inv w, ?_⟩
  rw [actualOpenCohomologyStalkIso_hom]
  change (derivedOpenCohomologyStalkIso X U ⟨y, hy⟩ q).hom.app A
    (H.map eA.inv (H.map (eP.hom ≫ g ≫ eA.hom) (H.map eP.inv w))) = x
  rw [mapped_class_transport H eP eA g w]
  exact hx

end
end Submission.Obl.hs304_compact_character_class_covariance
