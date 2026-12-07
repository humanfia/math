-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CanonicalDeckCutoffs.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.DeckCutoffExistence
import Submission.Obl.hs304_concrete_character_measures.Descent.CanonicalOpenSourceLift

/-! The cutoff detector may use the canonical global open lifts that
occur in the exact nativeSourceMap identity, rather than arbitrary
compatible-adjunction lifts. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304CharacterRefinement
open Submission.Lib.HS304PuncturedDeck Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance canonicalDeckCutoffDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance canonicalDeckCutoffCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance canonicalDeckCutoffLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance canonicalDeckCutoffRestrictionAdditive {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) :
    (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi

/-- Changing from the compatible lift to the actual canonical lift
preserves local invertibility on the same source neighborhood. -/
theorem canonicalOpenSourceClassEquiv_symm_pullback_isIso {j : ℕ} (T : Geometry j)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (B : TestCategory U.top) (A : TestCategory X.top)
    (a : (T.inclusionDuality U).functor.obj B ⟶
      (nativeCoreOpenRestriction T X U i hi).obj A)
    {N : TopCat.{0}} (k : N ⟶ U.top)
    (ha : IsIso ((derivedPullback (R := ℝ) k).map
      ((localInclusion (T.localData U)).map a))) :
    IsIso ((derivedPullback (R := ℝ) (k ≫ TopCat.ofHom i)).map
      ((testInclusion X.top).map ((canonicalOpenSourceClassEquiv T X U i hi B A).symm a))) := by
  rw [canonicalOpenSourceClassEquiv_symm_eq]
  apply nativeOpenSourceClassEquiv_symm_pullback_isIso T X U i hi B A _ k
  simp only [Functor.map_comp]
  letI := ha
  infer_instance

/-- A proper-fibre cutoff with a named chart core object and chart class.
Its global map is the canonical lift used in the exact native transport. -/
structure CanonicalDeckCutoff {j : ℕ} (D : Data j) (T : Geometry j)
    (y : (puncture D.target D.omitted).top) where
  source : TestCategory (TestSpace.euclideanOpen (2 * j + 3) D.chart).top
  sourceMap : (T.inclusionDuality (TestSpace.euclideanOpen (2 * j + 3) D.chart)).functor.obj source ⟶
    (nativeCoreOpenRestriction T (TestSpace.sphere (2 * j + 3))
      (TestSpace.euclideanOpen (2 * j + 3) D.chart) D.inclusion D.inclusion_open).obj
      (spherePlane T).obj
  neighborhood : TopCat.{0}
  inclusion : neighborhood ⟶ (TestSpace.sphere (2 * j + 3)).top
  open_embedding : IsOpenEmbedding inclusion
  contains_fiber : D.map ⁻¹' {y.val} ⊆ Set.range inclusion
  invertible : IsIso ((derivedPullback (R := ℝ) inclusion).map
    ((testInclusion (TestSpace.sphere (2 * j + 3)).top).map
      ((canonicalOpenSourceClassEquiv T (TestSpace.sphere (2 * j + 3))
        (TestSpace.euclideanOpen (2 * j + 3) D.chart) D.inclusion D.inclusion_open
        source (spherePlane T).obj).symm sourceMap)))

namespace CanonicalDeckCutoff

/-- The canonical global lift is an actual cutoff accepted by the full
native cohomological metric detector. -/
def toDeckCutoff {j : ℕ} {D : Data j} {T : Geometry j}
    {y : (puncture D.target D.omitted).top} (C : CanonicalDeckCutoff D T y) :
    DeckCutoff D T y :=
  DeckCutoff.ofSphereNeighborhood D T y
    ((T.push (TestSpace.euclideanOpen (2 * j + 3) D.chart)
      (TestSpace.sphere (2 * j + 3)) D.inclusion).functor.obj C.source)
    ((canonicalOpenSourceClassEquiv T (TestSpace.sphere (2 * j + 3))
      (TestSpace.euclideanOpen (2 * j + 3) D.chart) D.inclusion D.inclusion_open
      C.source (spherePlane T).obj).symm C.sourceMap)
    C.neighborhood C.inclusion C.open_embedding C.contains_fiber C.invertible

theorem toDeckCutoff_map {j : ℕ} {D : Data j} {T : Geometry j}
    {y : (puncture D.target D.omitted).top} (C : CanonicalDeckCutoff D T y) :
    C.toDeckCutoff.map =
      (canonicalOpenSourceClassEquiv T (TestSpace.sphere (2 * j + 3))
        (TestSpace.euclideanOpen (2 * j + 3) D.chart) D.inclusion D.inclusion_open
        C.source (spherePlane T).obj).symm C.sourceMap := rfl

end CanonicalDeckCutoff

/-- Every punctured target point has a canonical global cutoff, with its
chart class retained explicitly for the nativeSourceMap block formulas. -/
theorem canonicalDeckCutoff_exists_of_chart_frame {j : ℕ} (D : Data j) (T : Geometry j)
    (hprojection : IsProperMap D.projection)
    (c : ((nativeCoreOpenRestriction T (TestSpace.sphere (2 * j + 3))
        (TestSpace.euclideanOpen (2 * j + 3) D.chart) D.inclusion D.inclusion_open).obj
          (spherePlane T).obj).obj ≅ Chart.coefficient (TopCat.of D.chart))
    (y : (puncture D.target D.omitted).top) : Nonempty (CanonicalDeckCutoff D T y) := by
  let S := TestSpace.sphere (2 * j + 3)
  let W := TestSpace.euclideanOpen (2 * j + 3) D.chart
  let A := (nativeCoreOpenRestriction T S W D.inclusion D.inclusion_open).obj (spherePlane T).obj
  obtain ⟨O, B, a, hFO, ha⟩ := exists_chart_plane_core_approximation T (2 * j + 3) D.chart
    (puncturedChartFiber D y) (puncturedChartFiber_compact D hprojection y) A c
  refine ⟨{
    source := B
    sourceMap := a
    neighborhood := TopCat.of O
    inclusion := openInclusion O ≫ TopCat.ofHom D.inclusion
    open_embedding := D.inclusion_open.comp (openInclusion_isOpenEmbedding O)
    contains_fiber := sphereFiber_subset_chartOpen D y O hFO
    invertible := ?_ }⟩
  exact canonicalOpenSourceClassEquiv_symm_pullback_isIso T S W D.inclusion D.inclusion_open
    B (spherePlane T).obj a (openInclusion O) ha

end
end Submission.hs304_concrete_character_measures.Descent
