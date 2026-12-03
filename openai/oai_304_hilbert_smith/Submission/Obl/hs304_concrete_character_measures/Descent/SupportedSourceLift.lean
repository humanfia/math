-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/SupportedSourceLift.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Lib.HS304CharacterRefinement.CanonicalNativeOpenPush
import Submission.Obl.hs304_compact_source_germ_calculus.Extension
import Submission.Obl.hs304_open_support_witt_image.Image
import Submission.Obl.hs304_open_core_image_duality.FunctorComparisons
import Submission.Obl.hs304_regular_ball_global_form_normalization.PairingVanishing

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open Submission.Lib.HS304CharacterRefinement
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_open_core_image_duality
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance supportedSourceDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance supportedSourceCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance supportedSourceLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Actual native restriction is bijective on morphisms from an object
supported in the source open. The target need not be supported there. -/
theorem nativeCoreOpenRestriction_map_bijective_of_supported_source
    {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (A B : TestCategory X.top) (S : Set X.top) (hSi : S ⊆ Set.range i)
    (hA : SupportedIn X.top A.obj S) :
    Function.Bijective ((nativeCoreOpenRestriction T X U i hi).map : (A ⟶ B) → _) := by
  have h₀ := derivedRestriction_map_bijective (TopCat.ofHom i) hi A.obj B.obj S hSi hA
  have h₁ := map_bijective_of_natIso
    (derivedOpenRestrictionPullbackIso ℝ (TopCat.ofHom i) hi).symm A.obj B.obj h₀
  have h₂ : Function.Bijective
      ((testInclusion X.top ⋙ derivedPullback (R := ℝ) (TopCat.ofHom i)).map : (A ⟶ B) → _) :=
    h₁.comp ((testObjects X.top).fullyFaithfulι.map_bijective A B)
  have h₃ := map_bijective_of_natIso (nativeCoreOpenAmbientIso T X U i hi) A B h₂
  exact (Function.Bijective.of_comp_iff'
    ((T.localData U).objects.fullyFaithfulι.map_bijective _ _)
    (nativeCoreOpenRestriction T X U i hi).map).mp h₃

/-- This applies in particular to every specified core push from the open. -/
theorem nativeCoreOpenRestriction_map_bijective_on_openPush
    {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (C : TestCategory U.top) (A : TestCategory X.top) :
    Function.Bijective ((nativeCoreOpenRestriction T X U i hi).map :
      ((T.push U X i).functor.obj C ⟶ A) → _) := by
  obtain ⟨K, _hK, hC⟩ := Submission.Obl.hs304_open_support_witt_image.push_openSupport T X U i C
  exact nativeCoreOpenRestriction_map_bijective_of_supported_source T X U i hi _ A (i '' K)
    (Set.image_subset_range i K) hC

/-- The supplied compatible open adjunction, regrouped around the
single native core restriction functor. -/
def nativeOpenAdjunctionComparison {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) :
    ((T.push U X i).comp
      ((T.inclusionDuality X).toDualityFunctor.comp
        (T.localTheory.restrict X U i hi).toDualityFunctor)).CompatibleIso
      (T.inclusionDuality U).toDualityFunctor :=
  comparisonTrans
    (comparisonSymm (comparisonAssociator (T.push U X i)
      (T.inclusionDuality X).toDualityFunctor
      (T.localTheory.restrict X U i hi).toDualityFunctor))
    (Classical.choice (T.openAdjunction U X i hi))

/-- Local maps from a chart core object into a restricted global core
object lift uniquely to global core maps from its open direct image.
The exact chosen compatible adjunction is retained in the equivalence. -/
def nativeOpenSourceClassEquiv {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (C : TestCategory U.top) (A : TestCategory X.top) :
    ((T.push U X i).functor.obj C ⟶ A) ≃
      ((T.inclusionDuality U).functor.obj C ⟶
        (nativeCoreOpenRestriction T X U i hi).obj A) :=
  (Equiv.ofBijective _ (nativeCoreOpenRestriction_map_bijective_on_openPush T X U i hi C A)).trans
    (Iso.homCongr ((nativeOpenAdjunctionComparison T X U i hi).iso.app C) (Iso.refl _))

/-- The lifted map satisfies the literal native restriction equation. -/
theorem nativeOpenSourceClassEquiv_symm_restrict {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (C : TestCategory U.top) (A : TestCategory X.top)
    (a : (T.inclusionDuality U).functor.obj C ⟶
      (nativeCoreOpenRestriction T X U i hi).obj A) :
    (nativeCoreOpenRestriction T X U i hi).map
        ((nativeOpenSourceClassEquiv T X U i hi C A).symm a) =
      ((nativeOpenAdjunctionComparison T X U i hi).iso.app C).hom ≫ a := by
  have h := (nativeOpenSourceClassEquiv T X U i hi C A).apply_symm_apply a
  change ((nativeOpenAdjunctionComparison T X U i hi).iso.app C).inv ≫
    (nativeCoreOpenRestriction T X U i hi).map
      ((nativeOpenSourceClassEquiv T X U i hi C A).symm a) ≫ 𝟙 _ = a at h
  rw [Category.comp_id] at h
  have h' := congrArg
    (fun z => ((nativeOpenAdjunctionComparison T X U i hi).iso.app C).hom ≫ z) h
  simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using h'

end
end Submission.hs304_concrete_character_measures.Descent
