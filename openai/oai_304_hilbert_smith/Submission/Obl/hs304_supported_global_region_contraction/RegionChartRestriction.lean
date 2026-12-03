-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/RegionChartRestriction.lean. Existing attributions below are retained.
-- Adapted from this LOT tree, o242/x1196, Submission/Obl/hs304_translated_pole_localization_data/RegionChartRestriction.lean.
-- Existing attribution follows; source-model APIs are imported from accepted o241.
-- Generalized from this LOT tree, o242/x1074 PoleChartRestriction.lean (3834baac),
-- itself adapted from o194/x0978 337be569. The open region is now arbitrary.
import Submission.Obl.hs304_supported_global_region_contraction.RegionChartPush
import Submission.Lib.HS304ProperSheaves.DerivedEmbeddingCounit
import Submission.Obl.hs304_semialgebraic_sphere_duality.ClosedCover

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_supported_global_region_contraction.Region

open TopologicalSpace
open Submission.Obl.hs304_native_cover_cofinality
open CategoryTheory CategoryTheory.Limits Set
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304ProperSheaves
open Submission.Obl.hs304_semialgebraic_sphere_duality
open scoped ZeroObject

noncomputable section

variable {n : ℕ} (W : Opens (TestSpace.sphere n).top)

local instance regionRestrictionDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance regionRestrictionGeneratorsNonempty  : (regionGenerators W).Nonempty :=
  ⟨0, Or.inl rfl⟩
local instance regionRestrictionChartTriangulated  : (regionObjects W).IsTriangulated := by
  dsimp [regionObjects]
  infer_instance
local instance regionRestrictionChartRetracts  : (regionObjects W).IsStableUnderRetracts := by
  dsimp [regionObjects]
  infer_instance

def regionRestriction  :
    Ambient (TestSpace.sphere n).top ⥤ Ambient (TopCat.of (W)) :=
  derivedPullback (R := ℝ) (regionInclusionTop W)

def restrictionObjects  : ObjectProperty (Ambient (TestSpace.sphere n).top) :=
  (regionObjects W).inverseImage (regionRestriction W)

local instance regionRestrictionShift  : (regionRestriction W).CommShift ℤ := by
  dsimp [regionRestriction]
  infer_instance
local instance regionRestrictionTriangulated  : (regionRestriction W).IsTriangulated := by
  dsimp [regionRestriction]
  infer_instance
local instance regionRestrictionObjectsTriangulated  : (restrictionObjects W).IsTriangulated := by
  dsimp [restrictionObjects]
  infer_instance
local instance regionRestrictionObjectsIso  :
    (restrictionObjects W).IsClosedUnderIsomorphisms := by
  dsimp [restrictionObjects]
  infer_instance
local instance regionRestrictionObjectsRetracts  :
    (restrictionObjects W).IsStableUnderRetracts :=
  ⟨fun r hr => (regionObjects W).prop_of_retract (r.map (regionRestriction W)) hr⟩

/-- The actual inducing-map adjunction counit recovers a chart object
after pushing it into the sphere and restricting it back. -/
theorem restriction_of_regionPush 
    (A : Ambient (TopCat.of (W))) (hA : regionObjects W A) :
    restrictionObjects W ((regionPush W).obj A) := by
  let e := Embeddings.derivedInducingImageIso ℝ (regionInclusionTop W)
    (W.isOpen.isOpenEmbedding_subtypeVal).isEmbedding.isInducing
  exact (regionObjects W).prop_of_iso (e.app A).symm hA

/-- A closed coefficient piece which is an actual chart direct image has
chart-generated restriction. This uses the accepted actual closed-source
constant comparison and the canonical push-composition isomorphisms. -/
theorem restriction_of_closed_source  (X : TopCat.{0}) [T2Space X]
    (C : Set X) (hC : IsClosed C) (f : C(X, (TestSpace.sphere n).top))
    (g : C(C, W)) (hg : ∀ x : C, f x.val = (g x).val)
    (hchart : regionObjects W ((derivedPush (TopCat.ofHom g)).obj
      (realConstantComplex (TopCat.of C)))) :
    restrictionObjects W ((derivedPush (TopCat.ofHom f)).obj
      (subsetCoefficientComplex X C)) := by
  let i : TopCat.of C ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hc : i ≫ TopCat.ofHom f = TopCat.ofHom g ≫ regionInclusionTop W := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    exact hg
  let e : (derivedPush (TopCat.ofHom f)).obj (subsetCoefficientComplex X C) ≅
      (regionPush W).obj ((derivedPush (TopCat.ofHom g)).obj
        (realConstantComplex (TopCat.of C))) :=
    (derivedPush (TopCat.ofHom f)).mapIso (closedSubsetConstantIso C hC).symm ≪≫
      (derivedPushforwardCompIso ℝ i (TopCat.ofHom f)).symm.app _ ≪≫
      eqToIso (congrArg (fun h => (derivedPush h).obj
        (realConstantComplex (TopCat.of C))) hc) ≪≫
      (derivedPushforwardCompIso ℝ (TopCat.ofHom g) (regionInclusionTop W)).app _
  exact (restrictionObjects W).prop_of_iso e.symm (restriction_of_regionPush W _ hchart)

end

end Submission.Obl.hs304_supported_global_region_contraction.Region
