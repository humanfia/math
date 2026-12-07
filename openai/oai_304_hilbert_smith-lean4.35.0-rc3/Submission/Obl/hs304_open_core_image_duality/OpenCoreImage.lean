-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/OpenCoreImage.lean. Earlier source credits are retained below.
import Submission.Obl.hs304_open_core_image_duality.SupportSubcategory
import Submission.Obl.hs304_open_core_image_duality.SupportDuality
import Submission.Obl.hs304_open_core_image_duality.FunctorComparisons

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_open_core_image_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Functor
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CompactSourceFunctors

noncomputable section

local instance openCoreChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
  (D : ∀ X : TestSpace, Duality (TestCategory X.top))
  (e : ∀ X : TestSpace, ExactDualityFunctor (D X) (M.duality X))
  (ce : ∀ X : TestSpace, (e X).functor ≅ coreToLocal (L X))
  (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)

abbrev supportedCoreDuality :=
  SupportDuality.restrictedDuality (D X) (coreSupportIn X.top (Set.range i))
    (coreSupportIn_dual M D e ce X (Set.range i))

abbrev supportedCoreInclusion :=
  SupportDuality.restrictedExactInclusion (D X) (coreSupportIn X.top (Set.range i))
    (coreSupportIn_dual M D e ce X (Set.range i))

/-- Local restriction, restricted to the supported, dual-stable compact core. -/
def supportedLocalRestriction :
    ExactDualityFunctor (supportedCoreDuality M D e ce X U i) (M.duality U) :=
  composeExact (supportedCoreInclusion M D e ce X U i)
    (composeExact (e X) (M.restrict X U i hi))

/-- Here the restriction is fully faithful on every Hom set. -/
def supportedRestrictionFullyFaithful :
    (supportedLocalRestriction M D e ce X U i hi).functor.FullyFaithful := by
  apply Classical.choice
  apply (Functor.FullyFaithful.nonempty_iff_map_bijective _).mpr
  intro A B
  obtain ⟨S, hS, hSi, hB⟩ :=
    (compactSupportIn_iff_cohomology X.top (Set.range i) B.obj.obj).mp B.property
  have h := localRestriction_core_map_bijective i hi M D e ce A.obj B.obj S hS hSi hB
  exact h.comp ((coreSupportIn X.top (Set.range i)).fullyFaithfulι.map_bijective A B)

/-- The actual core direct image lands in that supported full subcategory. -/
def supportedOpenPush : TestCategory U.top ⥤
    (coreSupportIn X.top (Set.range i)).FullSubcategory :=
  (coreSupportIn X.top (Set.range i)).lift (testPush (TopCat.ofHom i))
    (testPush_supportIn_range X U (L U) i)

/-- Its restriction is identified with the given inclusion e_U. -/
def supportedOpenComparison :
    supportedOpenPush (L := L) X U i ⋙
        (supportedLocalRestriction M D e ce X U i hi).functor ≅ (e U).functor := by
  apply ((whiskeringRight _ _ _).obj (localInclusion (L U))).preimageIso
  exact isoWhiskerLeft (testPush (TopCat.ofHom i)) (coreRestrictionUnderlying M D e ce X U i hi) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (testPushUnderlying (TopCat.ofHom i)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (testInclusion U.top)
      (openRestrictionCounitIso i hi (M.ambientRestriction X U i hi)) ≪≫
    (testInclusion U.top).rightUnitor ≪≫
    (isoWhiskerRight (ce U) (localInclusion (L U))).symm

/-- Reflect e_U through local restriction on the supported subcategory. -/
def openCorePushToSupport :
    ExactDualityFunctor (D U) (supportedCoreDuality M D e ce X U i) :=
  reflectExact (supportedLocalRestriction M D e ce X U i hi)
    (supportedRestrictionFullyFaithful M D e ce X U i hi)
    (supportedOpenPush (L := L) X U i) (e U)
    (supportedOpenComparison M D e ce X U i hi)

/-- Actual direct image along an open embedding, preserving the original duality. -/
def openCorePush : ExactDualityFunctor (D U) (D X) :=
  composeExact (openCorePushToSupport M D e ce X U i hi)
    (supportedCoreInclusion M D e ce X U i)

def openCorePushUnderlying :
    (openCorePush M D e ce X U i hi).functor ⋙ testInclusion X.top ≅
      testInclusion U.top ⋙ derivedPush (TopCat.ofHom i) :=
  testPushUnderlying (TopCat.ofHom i)

def openCorePushFullyFaithful :
    (openCorePush M D e ce X U i hi).functor.FullyFaithful :=
  actualTestEmbeddingFullyFaithful (TopCat.ofHom i) hi.isEmbedding

/-- Restriction retracts this image as a comparison of the actual pairings. -/
def openCorePushRetraction :
    DualityFunctor.CompatibleIso
      (((openCorePush M D e ce X U i hi).toDualityFunctor.comp (e X).toDualityFunctor).comp
        (M.restrict X U i hi).toDualityFunctor) (e U).toDualityFunctor := by
  let F := (openCorePushToSupport M D e ce X U i hi).toDualityFunctor
  let I := (supportedCoreInclusion M D e ce X U i).toDualityFunctor
  let E := (e X).toDualityFunctor
  let R := (M.restrict X U i hi).toDualityFunctor
  let c := reflectDualityFunctorComparison
    (supportedLocalRestriction M D e ce X U i hi).toDualityFunctor
    (supportedRestrictionFullyFaithful M D e ce X U i hi)
    (supportedOpenPush (L := L) X U i) (e U).toDualityFunctor
    (supportedOpenComparison M D e ce X U i hi)
  exact comparisonTrans (comparisonAssociator (F.comp I) E R)
    (comparisonTrans (comparisonAssociator F I (E.comp R)) c)

include M e ce in
/-- All three coordinates of the open-image theorem hold for the same functor. -/
theorem openCoreImage_exists :
    ∃ F : ExactDualityFunctor (D U) (D X),
      Nonempty (F.functor ⋙ testInclusion X.top ≅
        testInclusion U.top ⋙ derivedPush (TopCat.ofHom i)) ∧
      Nonempty F.functor.FullyFaithful ∧
      Nonempty (DualityFunctor.CompatibleIso
        ((F.toDualityFunctor.comp (e X).toDualityFunctor).comp
          (M.restrict X U i hi).toDualityFunctor) (e U).toDualityFunctor) :=
  ⟨openCorePush M D e ce X U i hi, ⟨openCorePushUnderlying M D e ce X U i hi⟩,
    ⟨openCorePushFullyFaithful M D e ce X U i hi⟩,
    ⟨openCorePushRetraction M D e ce X U i hi⟩⟩

end
end Submission.Obl.hs304_open_core_image_duality
