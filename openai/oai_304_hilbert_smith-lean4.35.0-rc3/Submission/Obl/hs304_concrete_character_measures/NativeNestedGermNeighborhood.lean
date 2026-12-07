-- The restriction inversion lemmas are adapted from this LOT tree,
-- o217/x0861/2c1602e, NativeRestrictionIso.lean, retaining the accepted
-- ambient-restriction comparison and cone/stalk argument.
import Submission.Obl.hs304_concrete_character_measures.NativeProperGermNeighborhood
import Submission.Obl.hs304_open_core_image_duality.OpenRestrictionUniqueness

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance nestedGermDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nestedGermTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance nestedGermLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The fully faithful image of native open restriction is the actual
chosen derived restriction, on all local objects. -/
def nativeOpenRestrictionAmbientDerivedIso {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X V : TestSpace) (k : C(V.top, X.top)) (hk : Topology.IsOpenEmbedding k) :
    (M.restrict X V k hk).functor ⋙ localInclusion (L V) ≅
      localInclusion (L X) ⋙ derivedRestriction (TopCat.ofHom k) hk :=
  M.restrictionUnderlying X V k hk ≪≫
    Functor.isoWhiskerLeft (localInclusion (L X))
      (Submission.Obl.hs304_open_core_image_duality.openRestrictionCanonicalIso k hk
        (M.ambientRestriction X V k hk))

theorem nativeOpenRestriction_map_isIso_iff {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X V : TestSpace) (k : C(V.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    {A B : LocalCategory (L X)} (s : A ⟶ B) :
    IsIso ((M.restrict X V k hk).functor.map s) ↔
      IsIso ((derivedRestriction (TopCat.ofHom k) hk).map
        ((localInclusion (L X)).map s)) := by
  rw [← isIso_iff_of_reflects_iso
    ((M.restrict X V k hk).functor.map s) (localInclusion (L V))]
  exact NatIso.isIso_map_iff (nativeOpenRestrictionAmbientDerivedIso M X V k hk) s

/-- A native map invertible over one open is inverted by every supplied
native restriction whose image lies in that open. -/
theorem nativeOpenRestriction_map_isIso_of_image_subset {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X V : TestSpace) (k : C(V.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    {A B : LocalCategory (L X)} (s : A ⟶ B)
    (O : Opens X.top) (hO : ∀ v, k v ∈ O)
    (hs : IsIso ((M.restrict X (openTestSpace X O) (openTestInclusion X O)
      (openTestInclusion_isOpenEmbedding X O)).functor.map s)) :
    IsIso ((M.restrict X V k hk).functor.map s) := by
  apply (nativeOpenRestriction_map_isIso_iff M X V k hk s).mpr
  have h := (nativeOpenRestriction_map_isIso_iff M X (openTestSpace X O)
    (openTestInclusion X O) (openTestInclusion_isOpenEmbedding X O) s).mp hs
  obtain ⟨Cn, g, t, hT⟩ := distinguished_cocone_triangle ((localInclusion (L X)).map s)
  apply (isIso_derivedRestriction_map_iff (TopCat.ofHom k) hk
    (Triangle.mk ((localInclusion (L X)).map s) g t) hT).mpr
  intro v r
  exact (isIso_derivedRestriction_map_iff (TopCat.ofHom (openTestInclusion X O))
    (openTestInclusion_isOpenEmbedding X O)
    (Triangle.mk ((localInclusion (L X)).map s) g t) hT).mp h ⟨k v, hO v⟩ r

/-- The same inversion survives a specified first restriction and any
further native open restriction inside the original inversion locus. -/
theorem nativeNestedRestriction_map_isIso_of_image_subset {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X V W : TestSpace) (k : C(V.top, X.top)) (l : C(W.top, V.top))
    (hk : Topology.IsOpenEmbedding k) (hl : Topology.IsOpenEmbedding l)
    {A B : LocalCategory (L X)} (s : A ⟶ B)
    (O : Opens X.top) (hO : ∀ w, k (l w) ∈ O)
    (hs : IsIso ((M.restrict X (openTestSpace X O) (openTestInclusion X O)
      (openTestInclusion_isOpenEmbedding X O)).functor.map s)) :
    IsIso ((M.restrict V W l hl).functor.map ((M.restrict X V k hk).functor.map s)) := by
  have h := nativeOpenRestriction_map_isIso_of_image_subset M X W (k.comp l)
    (hk.comp hl) s O hO hs
  let c := Classical.choice (M.restrictionComposition X V W k l hk hl (hk.comp hl))
  exact (NatIso.isIso_map_iff c.iso s).mpr h

/-- One neighborhood of an arbitrary WHOLE target subset inside a
specified open target inverts the pushed denominator. -/
theorem exists_native_nested_denominator_neighborhood {j : ℕ} (T : Geometry j)
    (X Y V : TestSpace) (f : C(X.top, Y.top)) (hf : IsClosedMap f)
    (k : C(V.top, Y.top)) (hk : Topology.IsOpenEmbedding k)
    (N : Opens X.top) {A B : TestCategory X.top} (s : A ⟶ B)
    (hN : IsIso ((restrictTo N).map ((testInclusion X.top).map s)))
    (K : Set V.top) (hK : f ⁻¹' (k '' K) ⊆ N) :
    ∃ W : Opens V.top, K ⊆ W ∧
      IsIso (((nativeRestrictedCorePush T X Y V f k hk) ⋙
        (T.localTheory.restrict V (openTestSpace V W) (openTestInclusion V W)
          (openTestInclusion_isOpenEmbedding V W)).functor).map s) := by
  obtain ⟨O, hO, hiso⟩ :=
    exists_native_denominator_neighborhood T X Y f hf N s hN (k '' K) hK
  let W : Opens V.top := (Opens.map (TopCat.ofHom k)).obj O
  let v := (T.inclusionDuality Y).functor.map ((T.push X Y f).functor.map s)
  have h₀ : IsIso ((T.localTheory.restrict Y (openTestSpace Y O) (openTestInclusion Y O)
      (openTestInclusion_isOpenEmbedding Y O)).functor.map v) := hiso
  refine ⟨W, fun x hx => hO ⟨x, hx, rfl⟩, ?_⟩
  exact nativeNestedRestriction_map_isIso_of_image_subset T.localTheory Y V
    (openTestSpace V W) k (openTestInclusion V W) hk
    (openTestInclusion_isOpenEmbedding V W) v O (fun w => w.2) h₀

end
end Submission.Obl.hs304_concrete_character_measures
