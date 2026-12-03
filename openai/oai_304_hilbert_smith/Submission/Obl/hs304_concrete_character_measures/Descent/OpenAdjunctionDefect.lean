-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/OpenAdjunctionDefect.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.PlaneCoreApproximation
import Submission.Obl.hs304_concrete_character_measures.Descent.OpenLiftPairings
import Submission.Lib.HS304ProperSheaves.DerivedEmbeddingCounit

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 600000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterRefinement
open Submission.Lib.HS304ProperSheaves
open Submission.Obl.hs304_open_core_image_duality
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance openDefectDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance openDefectCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance openDefectLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The actual ambient counit comparison, using the specified global
push and restriction comparisons before choosing a compatible witness. -/
def canonicalOpenAdjunctionAmbientIso {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) :
    ((T.push U X i).functor ⋙ nativeCoreOpenRestriction T X U i hi) ⋙
        localInclusion (T.localData U) ≅
      (T.inclusionDuality U).functor ⋙ localInclusion (T.localData U) :=
  Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (T.push U X i).functor (nativeCoreOpenAmbientIso T X U i hi) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (T.underlyingPush U X i) (derivedPullback (R := ℝ) (TopCat.ofHom i)) ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (testInclusion U.top)
      (Embeddings.derivedInducingImageIso ℝ (TopCat.ofHom i) hi.isEmbedding.isInducing) ≪≫
    (testInclusion U.top).rightUnitor ≪≫ (coreInclusionAmbientIso T U).symm

/-- The canonical local open-adjunction comparison is the full preimage
of the actual ambient derived counit. It is not asserted compatible. -/
def canonicalOpenAdjunctionIso {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) :
    (T.push U X i).functor ⋙ nativeCoreOpenRestriction T X U i hi ≅
      (T.inclusionDuality U).functor :=
  ((Functor.whiskeringRight _ _ _).obj (localInclusion (T.localData U))).preimageIso
    (canonicalOpenAdjunctionAmbientIso T X U i hi)

theorem canonicalOpenAdjunctionIso_map {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) (B : TestCategory U.top) :
    (localInclusion (T.localData U)).map ((canonicalOpenAdjunctionIso T X U i hi).app B).hom =
      (canonicalOpenAdjunctionAmbientIso T X U i hi).hom.app B := by
  exact congrArg (fun η => η.app B)
    (((Functor.whiskeringRight _ _ _).obj (localInclusion (T.localData U))).map_preimage
      (canonicalOpenAdjunctionAmbientIso T X U i hi).hom)

/-- The chosen compatible open adjunction differs from the actual
ambient counit by a natural automorphism of the identity on ALL core
objects of the whole source chart. -/
def openAdjunctionDefect {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) :
    𝟭 (TestCategory U.top) ≅ 𝟭 (TestCategory U.top) := by
  let ff := systemComparisonFullyFaithful T.localTheory T.duality T.inclusionDuality
    T.inclusionUnderlying U
  exact (ff.whiskeringRight (TestCategory U.top)).preimageIso
    ((canonicalOpenAdjunctionIso T X U i hi).symm ≪≫
      (nativeOpenAdjunctionComparison T X U i hi).iso)

theorem openAdjunctionDefect_map {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) (B : TestCategory U.top) :
    (T.inclusionDuality U).functor.map ((openAdjunctionDefect T X U i hi).app B).hom =
      ((canonicalOpenAdjunctionIso T X U i hi).app B).inv ≫
        ((nativeOpenAdjunctionComparison T X U i hi).iso.app B).hom := by
  let ff := systemComparisonFullyFaithful T.localTheory T.duality T.inclusionDuality
    T.inclusionUnderlying U
  exact congrArg (fun η => η.app B)
    ((ff.whiskeringRight (TestCategory U.top)).map_preimage
      (X := 𝟭 (TestCategory U.top)) (Y := 𝟭 (TestCategory U.top))
      (((canonicalOpenAdjunctionIso T X U i hi).symm ≪≫
        (nativeOpenAdjunctionComparison T X U i hi).iso).hom))

/-- The compatible adjunction component is the actual counit followed
by the whole-source identity-functor defect. -/
theorem nativeOpenAdjunctionComparison_defect {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) (B : TestCategory U.top) :
    ((nativeOpenAdjunctionComparison T X U i hi).iso.app B).hom =
      ((canonicalOpenAdjunctionIso T X U i hi).app B).hom ≫
        (T.inclusionDuality U).functor.map ((openAdjunctionDefect T X U i hi).app B).hom := by
  rw [openAdjunctionDefect_map, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The actual canonical local class of the chosen global lift retains
the open-adjunction defect at that exact compact test object. -/
theorem canonicalOpenSourceClass_defect {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (B : TestCategory U.top) (A : TestCategory X.top)
    (a : (T.inclusionDuality U).functor.obj B ⟶
      (nativeCoreOpenRestriction T X U i hi).obj A) :
    ((canonicalOpenAdjunctionIso T X U i hi).app B).inv ≫
        (nativeCoreOpenRestriction T X U i hi).map
          ((nativeOpenSourceClassEquiv T X U i hi B A).symm a) =
      (T.inclusionDuality U).functor.map ((openAdjunctionDefect T X U i hi).app B).hom ≫ a := by
  rw [nativeOpenSourceClassEquiv_symm_restrict, ← Category.assoc, openAdjunctionDefect_map]

end
end Submission.hs304_concrete_character_measures.Descent
