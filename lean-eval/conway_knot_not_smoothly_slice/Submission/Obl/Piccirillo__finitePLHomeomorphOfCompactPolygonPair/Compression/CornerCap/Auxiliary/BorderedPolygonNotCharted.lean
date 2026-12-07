-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/BorderedPolygonNotCharted.lean.
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.Domain
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Brouwer

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BorderedPolygonNotCharted
section

open Set Topology
open Submission.Obl.Piccirillo__productTubeOfEdgeCircle.Domain

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bordered_polygon_not_charted.isOpen_range_plane_charted, obligation o033, Submission/Obl/hs_bordered_polygon_not_charted/LocalTopology.lean:54-70, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Local quotient arguments adapted from the tree's session x0046, branch x0046
--     of o021: `QuotientLocal.lean`, `PlaneEmbedding.lean`, and `QuotientBoundary.lean`.
--   where it stands there: namespace Submission.Obl.hs_bordered_polygon_not_charted | open Set Topology | open Submission.Obl.Piccirillo__productTubeOfEdgeCircle.Domain
/-- Invariance of domain in each chart makes a continuous plane injection open. -/
theorem isOpen_range_plane_charted {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (f : M → EuclideanSpace ℝ (Fin 2)) (hf : Continuous f)
    (hi : Function.Injective f) : IsOpen (range f) := by
  let : BrouwerFixedPoint (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.exists_fixed_point_closedBall 2⟩
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨x, rfl⟩
  let e := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have hopen : IsOpen ((f ∘ e.symm) '' e.target) :=
    invariance_of_domain_open_map _ _ e.open_target
      (hf.comp_continuousOn e.continuousOn_symm)
      (fun y hy z hz h => e.symm.injOn hy hz (hi h))
  refine ⟨(f ∘ e.symm) '' e.target, ?_, hopen, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    exact mem_range_self _
  · refine ⟨e x, e.map_source (mem_chart_source _ x), ?_⟩
    exact congrArg f (e.left_inv (mem_chart_source _ x))

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BorderedPolygonNotCharted
