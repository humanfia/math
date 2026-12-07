-- Adapted from this LOT tree, o154/0382086 at 0382086, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RegionIncidence.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SeamOwners
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SeamCounting

open Set Geometry SimpleGraph LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

noncomputable def side (g : D.GluedSeam) (b : Bool) : D.Tile :=
  D.seamTile g.1.val g.2 (bothPages g.1 b)

theorem side_distinct (g : D.GluedSeam) : D.side g false ≠ D.side g true := by
  intro eq
  have pages : bothPages g.1 false = bothPages g.1 true :=
    Subtype.ext (congrArg Sigma.fst eq)
  exact Bool.false_ne_true ((bothPages g.1).injective pages)

noncomputable abbrev graph := seamIncidenceGraph D.side
abbrev Region := D.graph.ConnectedComponent

noncomputable def region (v : D.Tile) : D.Region := D.graph.connectedComponentMk (Sum.inl v)

theorem same_region (e : TwoPage K) (j : D.EdgeGap e.val) (p q : e.val.Page) :
    D.region (D.seamTile e.val j p) = D.region (D.seamTile e.val j q) := by
  obtain ⟨a,rfl⟩ := (bothPages e).surjective p
  obtain ⟨b,rfl⟩ := (bothPages e).surjective q
  let g : D.GluedSeam := ⟨e,j⟩
  have link (b : Bool) : D.graph.Adj (Sum.inl (D.side g b)) (Sum.inr g) :=
    (SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨⟨g,b⟩,rfl⟩,Sum.inl_ne_inr⟩
  exact (ConnectedComponent.connectedComponentMk_eq_of_adj (link a)).trans
    (ConnectedComponent.connectedComponentMk_eq_of_adj (link b)).symm

/-- The surplus of polygon disks over glued seams in the physical surface.
The intermediate seam crossings have canceled from the bound. -/
theorem many_tree_regions (fin : K.faces.Finite)
    (pages : ∀ a : D.Hit, D.hitTime a ∈ Ioo 0 1 ↔ Nat.card (D.hitEdge a).Page = 2) :
    Nat.card (CoarseTriangle K) + n ≤ Nat.card (TwoPage K) +
      Nat.card {r : D.Region // r.toSimpleGraph.IsTree} := by
  classical
  let := finite_coarse_edges fin
  let := finite_coarse_triangles fin
  exact count_tree_regions D.side (D.side_distinct) (D.tile_count fin) (D.seam_count fin pages)

/-- A connected component of the bipartite graph contains an actual tile,
including when it has just one isolated vertex. -/
theorem region_has_tile (r : D.Region) : ∃ v : D.Tile, D.region v = r := by
  obtain ⟨x,rfl⟩ := r.exists_rep
  cases x with
  | inl v => exact ⟨v,rfl⟩
  | inr g =>
    refine ⟨D.side g false,ConnectedComponent.connectedComponentMk_eq_of_adj ?_⟩
    exact (SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨⟨g,false⟩,rfl⟩,Sum.inl_ne_inr⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts
