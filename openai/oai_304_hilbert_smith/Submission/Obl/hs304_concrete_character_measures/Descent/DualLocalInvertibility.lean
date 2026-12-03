-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/DualLocalInvertibility.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_open_core_image_duality.OpenRestrictionUniqueness
import Submission.Obl.hs304_compact_character_class_covariance.PullbackStalks
import Submission.Obl.hs304_compact_character_class_covariance.SourceRoofNeighborhood
import Submission.Lib.HS304CharacterGeometry.Basic

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304ProperSheaves Submission.Lib.HS304TestTopology
open Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_compact_character_class_covariance
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance dualLocalInvertibilityDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance dualLocalInvertibilityTriangulated {X : TestSpace}
    (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

/-- The supplied native local restriction is the actual inverse image
under the fully faithful ambient inclusions. -/
def localRestrictionActualPullbackIso {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) :
    (M.restrict X U i hi).functor ⋙ localInclusion (L U) ≅
      localInclusion (L X) ⋙ derivedPullback (R := ℝ) (TopCat.ofHom i) :=
  M.restrictionUnderlying X U i hi ≪≫
    Functor.isoWhiskerLeft (localInclusion (L X))
      (Submission.Obl.hs304_open_core_image_duality.openRestrictionPullbackComparison
        i hi (M.ambientRestriction X U i hi))

theorem localRestriction_map_isIso_iff_pullback {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    {A B : LocalCategory (L X)} (a : A ⟶ B) :
    IsIso ((M.restrict X U i hi).functor.map a) ↔
      IsIso ((derivedPullback (R := ℝ) (TopCat.ofHom i)).map
        ((localInclusion (L X)).map a)) := by
  rw [← isIso_iff_of_reflects_iso
    ((M.restrict X U i hi).functor.map a) (localInclusion (L U))]
  exact NatIso.isIso_map_iff (localRestrictionActualPullbackIso M X U i hi) a

/-- Actual duality preserves invertibility on the same open neighborhood.
No assertion about how duality acts on individual cohomology degrees is used. -/
theorem localDuality_pullback_map_isIso {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    {A B : LocalCategory (L X)} (a : A ⟶ B)
    (ha : IsIso ((derivedPullback (R := ℝ) (TopCat.ofHom i)).map
      ((localInclusion (L X)).map a))) :
    IsIso ((derivedPullback (R := ℝ) (TopCat.ofHom i)).map
      ((localInclusion (L X)).map ((M.duality X).map a))) := by
  let F := (M.restrict X U i hi).toDualityFunctor
  haveI : IsIso (F.functor.map a) :=
    (localRestriction_map_isIso_iff_pullback M X U i hi a).mpr ha
  haveI : IsIso ((F.functor.op ⋙ (M.duality U).functor).map a.op) := by
    change IsIso ((M.duality U).functor.map (F.functor.map a).op)
    infer_instance
  haveI : IsIso (F.functor.map ((M.duality X).map a)) :=
    (NatIso.isIso_map_iff F.comparison a.op).mpr inferInstance
  exact (localRestriction_map_isIso_iff_pullback M X U i hi
    ((M.duality X).map a)).mp inferInstance

/-- An arrow invertible on an actual neighborhood is invertible on every
cohomology stalk at a point in that neighborhood. -/
theorem local_stalk_map_isIso_of_pullback {X U : TestSpace}
    (L : LocalCategoryData X) (i : C(U.top, X.top)) (x : U.top)
    {A B : LocalCategory L} (a : A ⟶ B)
    (ha : IsIso ((derivedPullback (R := ℝ) (TopCat.ofHom i)).map
      ((localInclusion L).map a))) (q : ℤ) :
    IsIso ((DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) q ⋙
      Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) (i x)).map
        ((localInclusion L).map a)) := by
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf U.top) q ⋙
    Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x
  haveI := ha
  haveI : IsIso (((derivedPullback (R := ℝ) (TopCat.ofHom i)) ⋙ H).map
      ((localInclusion L).map a)) := by
    change IsIso (H.map ((derivedPullback (R := ℝ) (TopCat.ofHom i)).map
      ((localInclusion L).map a)))
    infer_instance
  exact (NatIso.isIso_map_iff (derivedPullbackCohomologyStalkIso
    (TopCat.ofHom i) x q) ((localInclusion L).map a)).mp inferInstance

/-- The same stalk cancellation holds for the actual native dual arrow. -/
theorem localDuality_stalk_map_isIso_of_pullback {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) (x : U.top)
    {A B : LocalCategory (L X)} (a : A ⟶ B)
    (ha : IsIso ((derivedPullback (R := ℝ) (TopCat.ofHom i)).map
      ((localInclusion (L X)).map a))) (q : ℤ) :
    IsIso ((DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) q ⋙
      Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) (i x)).map
        ((localInclusion (L X)).map ((M.duality X).map a))) :=
  local_stalk_map_isIso_of_pullback (L X) i x ((M.duality X).map a)
    (localDuality_pullback_map_isIso M X U i hi a ha) q

-- Extended from this LOT tree, o254/x1268, commit 719f941e,
-- Submission/Obl/hs304_punctured_deck_transport_descent/ProperLocalInvertibility.lean.
-- That file proved the direct stalk conclusion; here the actual target
-- neighborhood is retained so native target duality may also be applied.
/-- Invertibility on a whole closed-map fibre persists on a target open
neighborhood, before taking cohomology or stalks. -/
theorem pushforward_exists_restriction_isIso_of_source_neighborhood
    {X Y N : TopCat.{0}} (f : X ⟶ Y) (hf : IsClosedMap f) (y : Y)
    (k : N ⟶ X) (hk : IsOpenEmbedding k) (hfiber : f ⁻¹' {y} ⊆ Set.range k)
    {A B : Ambient X} (a : A ⟶ B)
    (ha : IsIso ((derivedPullback (R := ℝ) k).map a)) :
    ∃ V : Opens Y, y ∈ V ∧ IsIso ((derivedPullback (R := ℝ) (openInclusion V)).map
      ((derivedPushforward (R := ℝ) f).map a)) := by
  obtain ⟨V₀, hV₀, hy, hpre⟩ :=
    Submission.Lib.HS304CoefficientSheaf.closedMap_exists_open_preimage_subset
      f hf y (Set.range k) hk.isOpen_range hfiber
  let V : Opens Y := ⟨V₀, hV₀⟩
  let u := openInclusion ((Opens.map f).obj V)
  have hrange : Set.range u ⊆ Set.range k := by
    rintro x ⟨z, rfl⟩
    exact hpre z.property
  haveI : IsIso ((derivedPullback (R := ℝ) u).map a) :=
    (derivedPullback_roof_of_range_subset k hk.isEmbedding u hrange a a (𝟙 B) ha
      (by rw [CategoryTheory.Functor.map_id, Category.comp_id])).1
  let e := canonicalOpenBaseChangeIso ℝ f (restrictedProjection f V) u (openInclusion V)
    (openInclusion_isOpenEmbedding ((Opens.map f).obj V))
    (openInclusion_isOpenEmbedding V) (preimageOpen_isPullback f V)
  haveI : IsIso (((derivedPullback (R := ℝ) u) ⋙
      derivedPushforward (R := ℝ) (restrictedProjection f V)).map a) := by
    change IsIso ((derivedPushforward (R := ℝ) (restrictedProjection f V)).map
      ((derivedPullback (R := ℝ) u).map a))
    infer_instance
  exact ⟨V, hy, (NatIso.isIso_map_iff e a).mpr inferInstance⟩

/-- Proper-fibre cutoff arrows may be cancelled on the outgoing actual
dual stalk as well as on the incoming direct-image stalk. The ambient
presentation is any actual natural isomorphism, kept explicitly. -/
theorem nativePush_dual_stalk_isIso_of_source_neighborhood {j : ℕ}
    {L : ∀ Z : TestSpace, LocalCategoryData Z} (M : LocalTheory j L)
    (Y : TestSpace) {X N : TopCat.{0}} (f : X ⟶ Y.top)
    (hf : IsClosedMap f) (y : Y.top) (k : N ⟶ X) (hk : IsOpenEmbedding k)
    (hfiber : f ⁻¹' {y} ⊆ Set.range k)
    {C : Type*} [Category* C] (F : C ⥤ LocalCategory (L Y)) (P : C ⥤ Ambient X)
    (e : F ⋙ localInclusion (L Y) ≅ P ⋙ derivedPushforward (R := ℝ) f)
    {A B : C} (a : A ⟶ B)
    (ha : IsIso ((derivedPullback (R := ℝ) k).map (P.map a))) (q : ℤ) :
    IsIso ((DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q ⋙
      Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y).map
        ((localInclusion (L Y)).map ((M.duality Y).map (F.map a)))) := by
  obtain ⟨V, hy, hV⟩ := pushforward_exists_restriction_isIso_of_source_neighborhood
    f hf y k hk hfiber (P.map a) ha
  let eV := Functor.isoWhiskerRight e (derivedPullback (R := ℝ) (openInclusion V))
  haveI : IsIso (((P ⋙ derivedPushforward (R := ℝ) f) ⋙
      derivedPullback (R := ℝ) (openInclusion V)).map a) := hV
  have hu : IsIso ((derivedPullback (R := ℝ) (openInclusion V)).map
      ((localInclusion (L Y)).map (F.map a))) :=
    (NatIso.isIso_map_iff eV a).mpr inferInstance
  exact localDuality_stalk_map_isIso_of_pullback M Y (openSpace Y V)
    ⟨Subtype.val, continuous_subtype_val⟩ V.isOpen.isOpenEmbedding_subtypeVal
    ⟨y, hy⟩ (F.map a) hu q

end
end Submission.hs304_concrete_character_measures.Descent
