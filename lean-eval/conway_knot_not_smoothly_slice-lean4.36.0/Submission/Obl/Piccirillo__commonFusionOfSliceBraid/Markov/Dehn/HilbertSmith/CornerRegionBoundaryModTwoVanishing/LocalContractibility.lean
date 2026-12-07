import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
open Set Topology Filter

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.stronglyLocallyContractible_convex, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/LocalContractibility.lean:13-24, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
--   where it stands there: section | namespace Submission.Obl.hs_corner_region_boundary_mod_two_vanishing | open Set Topology Filter
/-- Convex subspaces of real normed spaces have contractible metric-ball bases. -/
theorem stronglyLocallyContractible_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) : StronglyLocallyContractibleSpace S := by
  refine StronglyLocallyContractibleSpace.of_bases
    (fun x : S => Metric.nhds_basis_ball) ?_
  intro x r hr
  let h := Topology.IsEmbedding.subtypeVal.homeomorphImage (Metric.ball x r)
  apply h.contractibleSpace_iff.mpr
  rw [Subtype.image_ball]
  exact ((convex_ball x.val r).inter hS).contractibleSpace
    ⟨x.val, Metric.mem_ball_self hr, x.property⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
end

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
open Set Topology Filter

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.stronglyLocallyContractible_normed, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/LocalContractibility.lean:26-33, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
--   where it stands there: section | namespace Submission.Obl.hs_corner_region_boundary_mod_two_vanishing | open Set Topology Filter
/-- Real normed spaces have contractible neighborhood bases. -/
theorem stronglyLocallyContractible_normed
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    StronglyLocallyContractibleSpace E := by
  refine StronglyLocallyContractibleSpace.of_bases
    (fun x : E => Metric.nhds_basis_ball) ?_
  intro x r hr
  exact (convex_ball x r).contractibleSpace ⟨x, Metric.mem_ball_self hr⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
end

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
open Set Topology Filter

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.stronglyLocallyContractible_chartedSpace, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/LocalContractibility.lean:35-56, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
--   where it stands there: section | namespace Submission.Obl.hs_corner_region_boundary_mod_two_vanishing | open Set Topology Filter
/-- Strong local contractibility transfers from a chart model to a charted space. -/
theorem stronglyLocallyContractible_chartedSpace
    (H X : Type*) [TopologicalSpace H] [TopologicalSpace X]
    [StronglyLocallyContractibleSpace H] [ChartedSpace H X] :
    StronglyLocallyContractibleSpace X := by
  constructor
  intro x
  rw [hasBasis_self]
  intro U hU
  let e := chartAt H x
  let x' : e.source := ⟨x, mem_chart_source H x⟩
  let : StronglyLocallyContractibleSpace e.target := e.open_target.stronglyLocallyContractibleSpace
  let : StronglyLocallyContractibleSpace e.source :=
    e.toHomeomorphSourceTarget.isOpenEmbedding.stronglyLocallyContractibleSpace
  have hpre : (Subtype.val : e.source → X) ⁻¹' U ∈ 𝓝 x' :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hU
  obtain ⟨s, ⟨hs, hsc⟩, hsU⟩ := (contractible_basis x').mem_iff.mp hpre
  refine ⟨Subtype.val '' s, ?_, ?_, image_subset_iff.mpr hsU⟩
  · have himage : Subtype.val '' s ∈ Filter.map (Subtype.val : e.source → X) (𝓝 x') :=
      Filter.image_mem_map hs
    rwa [e.open_source.isOpenEmbedding_subtypeVal.map_nhds_eq] at himage
  · exact (Topology.IsEmbedding.subtypeVal.homeomorphImage s).contractibleSpace_iff.mp hsc

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
end

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
open Set Topology Filter

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.stronglyLocallyContractible_halfSpace_three, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/LocalContractibility.lean:58-62, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
--   where it stands there: section | namespace Submission.Obl.hs_corner_region_boundary_mod_two_vanishing | open Set Topology Filter
/-- The three-dimensional half-space has contractible neighborhood bases, also at its boundary. -/
theorem stronglyLocallyContractible_halfSpace_three :
    StronglyLocallyContractibleSpace (EuclideanHalfSpace 3) := by
  exact stronglyLocallyContractible_convex (EuclideanHalfSpace.convex (n := 3))

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
end

end
