-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/MeshFrontier.lean.
-- Adapted from o150/x0392 at 715ed45, MeshFrontier.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.BoundaryGraph
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CyclePolygons

open Set Function
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (TriangleMesh PolygonalCircle)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- A cycle of a straight-edge graph determines a polygon even if other edges
of the graph branch at the vertices of the cycle. -/
theorem polygon_of_drawn_cycle {V : Type*} [Finite V] {G : SimpleGraph V}
    {q : V → SlicePlane} (inj : Injective q) (cross : MeetsAtEndpoints G q)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    ∃ J : PolygonalCircle, J.carrier ⊆ {x | ∃ a b, G.Adj a b ∧ x ∈ segment ℝ (q a) (q b)} := by
  classical
  let H := p.toSubgraph
  let pos (a : H.verts) := q a.val
  have pi : Injective pos := inj.comp Subtype.val_injective
  have deg (a : H.verts) : ∃ b c, b ≠ c ∧ H.coe.neighborSet a = {b,c} := by
    apply ncard_eq_two.mp
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective,H.image_neighborSet_coe]
    exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp a.property)
  have dis : MeetsAtEndpoints H.coe pos := by
    intro a b u w ab uw hd x hx hy
    have ne : ({a.val,b.val} : Set V) ≠ {u.val,w.val} := by
      intro h
      apply hd
      ext z
      simpa only [mem_insert_iff,mem_singleton_iff,Subtype.coe_inj] using
        (congrArg (z.val ∈ ·) h).to_iff
    obtain ⟨s,h₁,h₂,rfl⟩ := cross (H.adj_sub ab) (H.adj_sub uw) ne hx hy
    have hs : s ∈ H.verts := h₁.elim (fun h => h ▸ a.property) (fun h => h ▸ b.property)
    refine ⟨⟨s,hs⟩,h₁.imp Subtype.ext Subtype.ext,h₂.imp Subtype.ext Subtype.ext,rfl⟩
  obtain ⟨family,_,hf⟩ := cycle_polygons deg pi dis
  let a : H.verts := ⟨v,p.mem_verts_toSubgraph.mpr p.start_mem_support⟩
  let c := H.coe.connectedComponentMk a
  refine ⟨family c,fun x hx => ?_⟩
  obtain ⟨i,j,hij,hx⟩ := (hf x).mpr (mem_iUnion.mpr ⟨c,hx⟩)
  exact ⟨i.val,j.val,H.adj_sub hij,hx⟩

private theorem mesh_segment (M : TriangleMesh) (a b : M.Vertex) :
    convexHull ℝ (M.position '' (({a,b} : Finset M.Vertex) : Set M.Vertex)) =
      segment ℝ (M.position a) (M.position b) := by simp [convexHull_pair]

private theorem boundary_edges_meet (M : TriangleMesh) :
    MeetsAtEndpoints (meshBoundaryGraph M) M.position := by
  classical
  intro a b u v ab uv hd x hx hy
  let T := ({a,b} : Finset M.Vertex) ∩ {u,v}
  have small : (T : Set M.Vertex).Subsingleton := by
    intro p hp r hr
    simp only [T,Finset.mem_coe,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton] at hp hr
    by_contra h
    apply hd
    ext k
    simp only [mem_insert_iff,mem_singleton_iff]
    grind
  have hi := M.edgeCarrier_inter_edgeCarrier ab.1 uv.1
  rw [mesh_segment,mesh_segment] at hi
  have mem : x ∈ convexHull ℝ (M.position '' (T : Set M.Vertex)) := hi ▸ ⟨hx,hy⟩
  have co : Convex ℝ (M.position '' (T : Set M.Vertex)) := (small.image M.position).convex
  obtain ⟨s,hs,rfl⟩ := convexHull_min (Subset.rfl) co mem
  simp only [T,Finset.mem_coe,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton] at hs
  exact ⟨s,hs.1,hs.2,rfl⟩

/-- Every nonempty finite mesh of plane triangles contains a simple polygon
entirely in its frontier. -/
theorem polygon_on_mesh_frontier (M : TriangleMesh) (hn : M.triangles.Nonempty) :
    ∃ J : PolygonalCircle, J.carrier ⊆ frontier M.toPlaneComplex.support := by
  obtain ⟨_,p,hp⟩ := mesh_boundary_cycle M hn
  obtain ⟨J,hJ⟩ := polygon_of_drawn_cycle M.position_injective (boundary_edges_meet M) p hp
  refine ⟨J,fun x hx => ?_⟩
  obtain ⟨a,b,ab,hm⟩ := hJ hx
  exact M.boundaryEdgeCarrier_subset_frontier ab ((mesh_segment M a b).symm ▸ hm)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
