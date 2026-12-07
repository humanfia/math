-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/DeckCutoffExistence.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.DeckPairingDetection
import Submission.Obl.hs304_concrete_character_measures.Descent.PuncturedCoreApproximation

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 400000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304CharacterRefinement
open Submission.Lib.HS304PuncturedDeck Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_character_class_covariance
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance deckCutoffExistenceDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance deckCutoffExistenceCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance deckCutoffExistenceLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance deckCutoffExistenceRestrictionAdditive {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) :
    (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi

/-- Restrict a whole-sphere source neighborhood to the actual region,
retaining the specified derived restriction in the cutoff detector. -/
def DeckCutoff.ofSphereNeighborhood {j : ℕ} (D : Data j) (T : Geometry j)
    (y : (puncture D.target D.omitted).top)
    (B : TestCategory (TestSpace.sphere (2 * j + 3)).top) (p : B ⟶ (spherePlane T).obj)
    (N : TopCat.{0}) (k : N ⟶ (TestSpace.sphere (2 * j + 3)).top)
    (hk : IsOpenEmbedding k) (hwhole : D.map ⁻¹' {y.val} ⊆ Set.range k)
    (hp : IsIso ((derivedPullback (R := ℝ) k).map ((testInclusion _).map p))) :
    DeckCutoff D T y := by
  let i := TopCat.ofHom D.regionInclusion
  let O : Opens D.region.top :=
    ⟨i ⁻¹' Set.range k, hk.isOpen_range.preimage i.hom.continuous⟩
  let l := openInclusion O
  have hrange : Set.range (l ≫ i) ⊆ Set.range k := by
    rintro _ ⟨z, rfl⟩
    exact z.property
  let a := (testInclusion (TestSpace.sphere (2 * j + 3)).top).map p
  haveI : IsIso ((derivedPullback (R := ℝ) (l ≫ i)).map a) :=
    (derivedPullback_roof_of_range_subset k hk.isEmbedding (l ≫ i) hrange a a (𝟙 _) hp
      (by rw [CategoryTheory.Functor.map_id, Category.comp_id])).1
  haveI : IsIso ((derivedPullback (R := ℝ) l).map ((derivedPullback (R := ℝ) i).map a)) :=
    (NatIso.isIso_map_iff (derivedPullbackCompIso ℝ l i) a).mp inferInstance
  let e := isoWhiskerRight
    (derivedOpenRestrictionPullbackIso ℝ i D.regionInclusion_open) (derivedPullback (R := ℝ) l)
  have hi : IsIso ((derivedPullback (R := ℝ) l).map ((deckSourceRestriction D).map p)) :=
    (NatIso.isIso_map_iff e a).mpr
      (show IsIso ((derivedPullback (R := ℝ) l).map ((derivedPullback (R := ℝ) i).map a))
        from inferInstance)
  refine ⟨B, p, TopCat.of O, l, openInclusion_isOpenEmbedding O, ?_, hi⟩
  intro z hz
  have hs : D.regionInclusion z ∈ D.map ⁻¹' {y.val} := congrArg Subtype.val hz
  exact ⟨⟨z, hwhole hs⟩, rfl⟩

/-- The compact plane cutoff required by the literal native metric
detector exists for every punctured point under the frozen properness
and source coefficient-frame assumptions. -/
theorem deckCutoff_exists_of_chart_frame {j : ℕ} (D : Data j) (T : Geometry j)
    (hprojection : IsProperMap D.projection)
    (c : ((nativeCoreOpenRestriction T (TestSpace.sphere (2 * j + 3))
        (TestSpace.euclideanOpen (2 * j + 3) D.chart) D.inclusion D.inclusion_open).obj
          (spherePlane T).obj).obj ≅ Chart.coefficient (TopCat.of D.chart))
    (y : (puncture D.target D.omitted).top) : Nonempty (DeckCutoff D T y) := by
  obtain ⟨B, p, N, k, hk, hwhole, hp⟩ :=
    exists_punctured_core_plane_lift T D hprojection y c
  exact ⟨DeckCutoff.ofSphereNeighborhood D T y _ p N k hk hwhole hp⟩

end
end Submission.hs304_concrete_character_measures.Descent
