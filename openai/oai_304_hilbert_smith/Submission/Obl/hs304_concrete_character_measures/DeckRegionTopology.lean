-- Adapted from this LOT tree, o247 `hs304_punctured_square_deck_isometry`, split session
-- x1214, commit 8b34a2c7 (branch x1214), Submission/Obl/hs304_punctured_square_deck_isometry/
-- RegionTopology.lean, which says it comes from o247/x1187, 9eb853ce, RegionTopology.lean.
-- Only the namespace and the local instance name were changed.
import Submission.Lib.HS304PuncturedDeck
import Submission.Obl.hs304_test_map_compactifications.Pullback

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures.DeckRegion

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304PuncturedDeck

noncomputable section

local instance deckRegionTestT2 (X : TestSpace) : T2Space X.top := testT2 X

variable {j : ℕ} (D : Data j)

/-- The region is precisely the part of the sphere over the puncture. -/
theorem regionInclusion_range :
    Set.range D.regionInclusion = {s | D.map s ≠ D.omitted} := by
  ext s
  constructor
  · rintro ⟨w, rfl⟩
    exact w.property
  · intro hs
    obtain ⟨w, hw⟩ := D.covers s hs
    refine ⟨⟨w, ?_⟩, hw⟩
    change D.map (D.inclusion w) ≠ D.omitted
    rwa [hw]

/-- The chart model of the region is homeomorphic to the literal sphere preimage. -/
def regionSphereHomeomorph :
    D.region.top ≃ₜ {s : (TestSpace.sphere (2 * j + 3)).top | D.map s ≠ D.omitted} :=
  D.regionInclusion_open.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (regionInclusion_range D))

/-- Compactness of the sphere makes the punctured projection proper. -/
theorem regionProjection_proper : IsProperMap D.projection := by
  let : CompactSpace (TestSpace.sphere (2 * j + 3)).top := by
    change CompactSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * j + 3 + 1))) 1)
    infer_instance
  have hp := D.map.continuous.isProperMap.restrictPreimage
    (puncturedOpen D.target D.omitted : Set D.target.top)
  have he : (D.projection : D.region.top → (puncture D.target D.omitted).top) =
      (fun s : {s : (TestSpace.sphere (2 * j + 3)).top | D.map s ≠ D.omitted} =>
        (⟨D.map s, s.property⟩ : (puncture D.target D.omitted).top)) ∘
        regionSphereHomeomorph D := by
    funext w
    rfl
  rw [he]
  exact hp.comp (regionSphereHomeomorph D).isProperMap

/-- The literal region inclusion into the connected chart. -/
def regionChartInclusion :
    C(D.region.top, (TestSpace.euclideanOpen (2 * j + 3) D.chart).top) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem regionChartInclusion_open : IsOpenEmbedding (regionChartInclusion D) :=
  D.regionOpen.isOpen.isOpenEmbedding_subtypeVal

/-- Translation restricts through a cartesian open square without any
connectedness assumption on the region. -/
theorem regionTranslation_isPullback :
    IsPullback (TopCat.ofHom (regionChartInclusion D))
      (TopCat.ofHom (D.regionTranslation : C(D.region.top, D.region.top)))
      (TopCat.ofHom (D.translation : C(D.chart, D.chart)))
      (TopCat.ofHom (regionChartInclusion D)) := by
  apply Submission.Obl.hs304_test_map_compactifications.isPullback_of_isEmbedding
    (regionChartInclusion D) (D.regionTranslation : C(D.region.top, D.region.top))
    (D.translation : C(D.chart, D.chart)) (regionChartInclusion D)
  · rfl
  · exact (regionChartInclusion_open D).isEmbedding
  · exact Subtype.val_injective
  · rintro w ⟨v, hv⟩
    refine ⟨⟨w, ?_⟩, rfl⟩
    change D.map (D.inclusion w) ≠ D.omitted
    have h := v.property
    change D.map (D.inclusion v.val) ≠ D.omitted at h
    change v.val = D.translation w at hv
    rwa [hv, D.invariant] at h

end
end Submission.Obl.hs304_concrete_character_measures.DeckRegion
