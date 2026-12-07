-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/CyclicBranchDiskNeighborhoods.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.CyclicBranchDiskNeighborhoods
section

open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_cyclic_branch_disk_neighborhoods.exists_pointed_chart_subset, obligation o041, Submission/Obl/hs_cyclic_branch_disk_neighborhoods/LocalChart.lean:7-36, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_cyclic_branch_disk_neighborhoods | open Set Topology
/-- A chart can be shrunk inside a prescribed open neighborhood, with its
whole source homeomorphic to the model space and its marked point at zero. -/
theorem exists_pointed_chart_subset
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (x : M) {O : Set M} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ (V : Set M) (hxV : x ∈ V), IsOpen V ∧ V ⊆ O ∧
      ∃ e : V ≃ₜ E, e ⟨x, hxV⟩ = 0 := by
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source E x
  have hcx : c x ∈ c.target ∩ c.symm ⁻¹' O :=
    ⟨c.map_source hx, by simpa only [mem_preimage, c.left_inv hx] using hxO⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (c.isOpen_inter_preimage_symm hO) (c x) hcx
  have hbt : Metric.ball (c x) r ⊆ c.target := fun _ hy => (hball hy).1
  let V := c.symm '' Metric.ball (c x) r
  have hxV : x ∈ V := ⟨c x, Metric.mem_ball_self hr, c.left_inv hx⟩
  have hVo : IsOpen V := c.isOpen_image_symm_of_subset_target Metric.isOpen_ball hbt
  have hVO : V ⊆ O := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hball hy).2
  let b : E ≃ₜ Metric.ball (c x) r :=
    Homeomorph.unitBall.trans
      (OpenPartialHomeomorph.unitBallBall (c x) r hr).toHomeomorphSourceTarget
  let d : V ≃ₜ E :=
    (c.symm.homeomorphOfImageSubsetSource hbt rfl).symm.trans b.symm
  let e : V ≃ₜ E := d.trans (Homeomorph.addRight (-d ⟨x, hxV⟩))
  refine ⟨V, hxV, hVo, hVO, e, ?_⟩
  change d ⟨x, hxV⟩ + -d ⟨x, hxV⟩ = 0
  exact add_neg_cancel _

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.CyclicBranchDiskNeighborhoods
