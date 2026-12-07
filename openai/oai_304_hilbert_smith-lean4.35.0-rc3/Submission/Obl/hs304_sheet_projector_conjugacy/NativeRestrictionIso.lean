import Submission.Obl.hs304_sheet_projector_conjugacy.SupportedRestriction
import Submission.Obl.hs304_sheet_projector_conjugacy.NativeOpenPush

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
  CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance nativeRestrictionIsoDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nativeRestrictionIsoTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Native open restriction is the actual derived open restriction under
the fully faithful ambient inclusions. -/
def nativeRestrictionAmbientIso {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (M.restrict X U i hi).functor ⋙ localInclusion (L U) ≅
      localInclusion (L X) ⋙ derivedRestriction (TopCat.ofHom i) hi :=
  M.restrictionUnderlying X U i hi ≪≫
    isoWhiskerLeft (localInclusion (L X))
      (Submission.Obl.hs304_open_core_image_duality.openRestrictionCanonicalIso i hi
        (M.ambientRestriction X U i hi))

theorem nativeRestriction_map_isIso_iff {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    {A B : LocalCategory (L X)} (s : A ⟶ B) :
    IsIso ((M.restrict X U i hi).functor.map s) ↔
      IsIso ((derivedRestriction (TopCat.ofHom i) hi).map ((localInclusion (L X)).map s)) := by
  rw [← isIso_iff_of_reflects_iso
    ((M.restrict X U i hi).functor.map s) (localInclusion (L U))]
  exact NatIso.isIso_map_iff (nativeRestrictionAmbientIso M X U i hi) s

/-- Invertibility on one open persists under restriction along any open
embedding with image contained in it. -/
theorem isIso_derivedRestriction_map_of_image_subset {X Y : TopCat.{0}}
    (i : Y ⟶ X) (hi : Topology.IsOpenEmbedding i) {A B : Ambient X} (s : A ⟶ B)
    (O : Opens X) (hO : ∀ y : Y, i y ∈ O)
    (hs : IsIso ((derivedRestriction (openInclusion O) (openInclusion_isOpenEmbedding O)).map s)) :
    IsIso ((derivedRestriction i hi).map s) := by
  obtain ⟨Cn, g, k, hT⟩ := CategoryTheory.Pretriangulated.distinguished_cocone_triangle s
  apply (isIso_derivedRestriction_map_iff i hi (Triangle.mk s g k) hT).2
  intro y r
  exact (isIso_derivedRestriction_map_iff (openInclusion O) (openInclusion_isOpenEmbedding O)
    (Triangle.mk s g k) hT).1 hs ⟨i y, hO y⟩ r

/-- The same image criterion holds for the actual native restriction. -/
theorem nativeRestriction_map_isIso_of_image_subset {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    {A B : LocalCategory (L X)} (s : A ⟶ B) (O : Opens X.top) (hO : ∀ y, i y ∈ O)
    (hs : IsIso ((M.restrict X (openSpace X O) (localOpenInclusion X O)
      (localOpenInclusion_open X O)).functor.map s)) :
    IsIso ((M.restrict X U i hi).functor.map s) := by
  apply (nativeRestriction_map_isIso_iff M X U i hi s).2
  exact isIso_derivedRestriction_map_of_image_subset (TopCat.ofHom i) hi
    ((localInclusion (L X)).map s) O hO
    ((nativeRestriction_map_isIso_iff M X (openSpace X O)
      (localOpenInclusion X O) (localOpenInclusion_open X O) s).1 hs)

/-- An invertible cutoff denominator remains invertible after passing
first to an open target and then to a sufficiently small open inside it. -/
theorem nativeNestedRestriction_map_isIso_of_image_subset {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X U V : TestSpace) (i : C(U.top, X.top)) (k : C(V.top, U.top))
    (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k)
    {A B : LocalCategory (L X)} (s : A ⟶ B) (O : Opens X.top)
    (hO : ∀ y, i (k y) ∈ O)
    (hs : IsIso ((M.restrict X (openSpace X O) (localOpenInclusion X O)
      (localOpenInclusion_open X O)).functor.map s)) :
    IsIso ((M.restrict U V k hk).functor.map ((M.restrict X U i hi).functor.map s)) := by
  have hik : Topology.IsOpenEmbedding (i.comp k) := hi.comp hk
  have hiso := nativeRestriction_map_isIso_of_image_subset M X V (i.comp k) hik s O hO hs
  let c := Classical.choice (M.restrictionComposition X U V i k hi hk hik)
  exact (NatIso.isIso_map_iff c.iso s).2 hiso

end
end Submission.Obl.hs304_sheet_projector_conjugacy
