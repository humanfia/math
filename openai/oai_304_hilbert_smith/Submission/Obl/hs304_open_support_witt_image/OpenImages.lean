import Submission.Obl.hs304_open_support_witt_image.Image
import Submission.Obl.hs304_open_core_image_duality.TestSubspaces
import Submission.Obl.hs304_compact_form_lift.ThickImage
import Submission.Lib.HS304TestTopology.OpenRestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_open_support_witt_image

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CompactSourceFunctors
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_open_core_image_duality
open scoped Submission.Lib.HS304DerivedSheaves
open scoped Submission.Obl.hs304_open_core_image_duality

noncomputable section

local instance openImagesDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance openImagesModuleChoice : HasDerivedCategory (ModuleCat.{0} ℝ) := HasDerivedCategory.standard _
local instance openImagesTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance openImagesTestRetracts (X : TopCat.{0}) : (testObjects X).IsStableUnderRetracts := by
  dsimp [testObjects]
  infer_instance
local instance openImagesPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (derivedPush f).Additive := by
  dsimp [derivedPush]
  infer_instance
local instance openImagesPushShift {X Y : TopCat.{0}} (f : X ⟶ Y) : (derivedPush f).CommShift ℤ := by
  dsimp [derivedPush]
  infer_instance
local instance openImagesPushTriangulated {X Y : TopCat.{0}} (f : X ⟶ Y) : (derivedPush f).IsTriangulated := by
  dsimp [derivedPush]
  infer_instance

/-- Actual compact-source objects extended from the specified open subspace. -/
def openImage (X : TestSpace) (U : Opens X.top) : ObjectProperty (Ambient X.top) :=
  (testObjects (TopCat.of U)).map (derivedPush (openInclusion U))

scoped instance openImage_triangulated (X : TestSpace) (U : Opens X.top) :
    (openImage X U).IsTriangulated := by
  let ff := Submission.Obl.hs304_compact_form_lift.derivedPushFullyFaithful
    (openInclusion U) (openInclusion_isOpenEmbedding U).isEmbedding.isInducing
  letI := ff.full
  letI := ff.faithful
  dsimp [openImage]
  infer_instance

scoped instance openImage_retracts (X : TestSpace) (U : Opens X.top) :
    (openImage X U).IsStableUnderRetracts := by
  let ff := Submission.Obl.hs304_compact_form_lift.derivedPushFullyFaithful
    (openInclusion U) (openInclusion_isOpenEmbedding U).isEmbedding.isInducing
  letI := ff.full
  letI := ff.faithful
  exact Submission.Obl.hs304_compact_form_lift.rightAdjoint_image_retracts
    (testObjects (TopCat.of U)) (derivedPullback (R := ℝ) (openInclusion U))
    (derivedPush (openInclusion U)) (derivedPullbackPushforwardAdjunction (R := ℝ) _)

/-- An inclusion of open subsets factors the actual source construction. -/
theorem openImage_mono (X : TestSpace) {U V : Opens X.top} (h : U ≤ V) :
    openImage X U ≤ openImage X V := by
  rintro A ⟨B, hB, ⟨e⟩⟩
  let k : TopCat.of U ⟶ TopCat.of V := TopCat.ofHom (ContinuousMap.inclusion h)
  refine ⟨(derivedPush k).obj B, derivedPush_testObjects k B hB, ⟨?_⟩⟩
  exact (derivedPushforwardCompIso ℝ k (openInclusion V)).symm.app B ≪≫ e

/-- Every object extended from an open has compact support within that open. -/
theorem openImage_supported {j : ℕ} (T : Geometry j) (X : TestSpace)
    (U : Opens X.top) (A : Ambient X.top) (hA : openImage X U A) :
    compactSupportIn X.top U A := by
  obtain ⟨B, hB, ⟨e⟩⟩ := hA
  have h := testPush_supportIn_range X (testOpenSubspace X U)
    (T.localData (testOpenSubspace X U)) (openInclusion U).hom ⟨B, hB⟩
  have hr : Set.range (openInclusion U).hom = (U : Set X.top) := by
    exact Subtype.range_coe
  change compactSupportIn X.top (Set.range (openInclusion U).hom)
    ((derivedPush (openInclusion U)).obj B) at h
  rw [hr] at h
  exact (compactSupportIn X.top U).prop_of_iso e h

/-- The literal open-image category is independent of the chosen embedding onto it. -/
theorem source_of_openImage {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A : TestCategory X.top)
    (hA : openImage X ⟨Set.range i, hi.isOpen_range⟩ A.obj) :
    ∃ B : TestCategory U.top, Nonempty ((T.push U X i).functor.obj B ≅ A) := by
  let O : Opens X.top := ⟨Set.range i, hi.isOpen_range⟩
  obtain ⟨C, hC, ⟨e⟩⟩ := hA
  let g : TopCat.of O ⟶ U.top :=
    TopCat.ofHom ⟨hi.isEmbedding.toHomeomorph.symm,
      hi.isEmbedding.toHomeomorph.symm.continuous⟩
  have hg : g ≫ TopCat.ofHom i = openInclusion O := by
    ext x
    exact congrArg Subtype.val (hi.isEmbedding.toHomeomorph.apply_symm_apply x)
  let B : TestCategory U.top := ⟨(derivedPush g).obj C, derivedPush_testObjects g C hC⟩
  refine ⟨B, ⟨ObjectProperty.isoMk (testObjects X.top) ?_⟩⟩
  exact (T.underlyingPush U X i).app B ≪≫
    (derivedPushforwardCompIso ℝ g (TopCat.ofHom i)).symm.app C ≪≫
    (eqToIso (congrArg (fun f : TopCat.of O ⟶ X.top => (derivedPush f).obj C) hg)) ≪≫ e

end
end Submission.Obl.hs304_open_support_witt_image
