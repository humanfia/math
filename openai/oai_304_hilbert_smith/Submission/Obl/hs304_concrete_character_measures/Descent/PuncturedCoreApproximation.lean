-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/PuncturedCoreApproximation.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.PlaneCoreApproximation
import Submission.Lib.HS304PuncturedDeck

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304CharacterRefinement
open Submission.Lib.HS304PuncturedDeck Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance puncturedApproxDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance puncturedApproxCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance puncturedApproxLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The entire fibre written in whole-chart coordinates. -/
def puncturedChartFiber {j : ℕ} (D : Data j) (y : (puncture D.target D.omitted).top) :
    Set D.chart := {w | D.map (D.inclusion w) = y.val}

theorem puncturedChartFiber_compact {j : ℕ} (D : Data j)
    (hprojection : IsProperMap D.projection) (y : (puncture D.target D.omitted).top) :
    IsCompact (puncturedChartFiber D y) := by
  have hK : IsCompact (D.projection ⁻¹' {y}) :=
    hprojection.isCompact_preimage isCompact_singleton
  have he : (Subtype.val : D.region.top → D.chart) '' (D.projection ⁻¹' {y}) =
      puncturedChartFiber D y := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact congrArg Subtype.val hz
    · intro hw
      let z : D.region.top := ⟨w, by
        change D.map (D.inclusion w) ≠ D.omitted
        rw [hw]
        exact y.property⟩
      refine ⟨z, ?_, rfl⟩
      apply Subtype.ext
      exact hw
  rw [← he]
  exact hK.image continuous_subtype_val

/-- A chart neighborhood of that compact fibre contains the entire
original sphere fibre, through the literal composed open embedding. -/
theorem sphereFiber_subset_chartOpen {j : ℕ} (D : Data j)
    (y : (puncture D.target D.omitted).top) (O : Opens D.chart)
    (hO : puncturedChartFiber D y ⊆ O) :
    D.map ⁻¹' {y.val} ⊆ Set.range (openInclusion O ≫ TopCat.ofHom D.inclusion) := by
  intro s hs
  obtain ⟨w, hw⟩ := D.covers s (by rw [hs]; exact y.property)
  have hyw : w ∈ puncturedChartFiber D y := by
    change D.map (D.inclusion w) = y.val
    rw [hw]
    exact hs
  exact ⟨⟨w, hO hyw⟩, hw⟩

/-- The actual chart coefficient plane admits a global compact-source
lift which is invertible on an actual neighborhood of every whole
punctured sphere fibre. This supplies a concrete map for metric testing. -/
theorem exists_punctured_core_plane_lift {j : ℕ} (T : Geometry j) (D : Data j)
    (hprojection : IsProperMap D.projection) (y : (puncture D.target D.omitted).top)
    (c : ((nativeCoreOpenRestriction T (TestSpace.sphere (2 * j + 3))
        (TestSpace.euclideanOpen (2 * j + 3) D.chart) D.inclusion D.inclusion_open).obj
          (spherePlane T).obj).obj ≅ Chart.coefficient (TopCat.of D.chart)) :
    ∃ (B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) D.chart).top)
      (p : (T.push (TestSpace.euclideanOpen (2 * j + 3) D.chart)
        (TestSpace.sphere (2 * j + 3)) D.inclusion).functor.obj B ⟶ (spherePlane T).obj)
      (N : TopCat.{0}) (k : N ⟶ (TestSpace.sphere (2 * j + 3)).top),
      IsOpenEmbedding k ∧ D.map ⁻¹' {y.val} ⊆ Set.range k ∧
        IsIso ((derivedPullback (R := ℝ) k).map
          ((testInclusion (TestSpace.sphere (2 * j + 3)).top).map p)) := by
  let S := TestSpace.sphere (2 * j + 3)
  let W := TestSpace.euclideanOpen (2 * j + 3) D.chart
  let A := (nativeCoreOpenRestriction T S W D.inclusion D.inclusion_open).obj (spherePlane T).obj
  obtain ⟨O, B, a, hFO, ha⟩ := exists_chart_plane_core_approximation T (2 * j + 3) D.chart
    (puncturedChartFiber D y) (puncturedChartFiber_compact D hprojection y) A c
  let p := (nativeOpenSourceClassEquiv T S W D.inclusion D.inclusion_open B (spherePlane T).obj).symm a
  let k := openInclusion O ≫ TopCat.ofHom D.inclusion
  have hk : IsOpenEmbedding k := D.inclusion_open.comp (openInclusion_isOpenEmbedding O)
  have hwhole := sphereFiber_subset_chartOpen D y O hFO
  have hsrc : IsIso ((derivedPullback (R := ℝ) (openInclusion O)).map
      ((localInclusion (T.localData W)).map a)) :=
    ha
  exact ⟨B, p, TopCat.of O, k, hk, hwhole,
    nativeOpenSourceClassEquiv_symm_pullback_isIso T S W D.inclusion D.inclusion_open
      B (spherePlane T).obj a (openInclusion O) hsrc⟩

end
end Submission.hs304_concrete_character_measures.Descent
