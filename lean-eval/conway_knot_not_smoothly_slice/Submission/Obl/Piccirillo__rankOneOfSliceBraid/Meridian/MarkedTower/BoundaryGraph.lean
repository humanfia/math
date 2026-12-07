-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/BoundaryGraph.lean.
-- Adapted from o150/x0392 at 715ed45, BoundaryGraph.lean.
import Mathlib
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.Common

open Set Function
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (TriangleMesh)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- The incidence-one edges of a planar mesh, with the original vertex set. -/
def meshBoundaryGraph (M : TriangleMesh) : SimpleGraph M.Vertex where
  Adj v w := M.IsBoundaryEdge {v,w}
  symm := ⟨fun v w h => by simpa only [Finset.pair_comm w v] using h⟩
  loopless := ⟨fun v hv => by simpa using M.card_of_mem_edges hv.1⟩

private theorem boundary_graph_adj (M : TriangleMesh) {v w : M.Vertex} :
    (meshBoundaryGraph M).Adj v w ↔ v ≠ w ∧ (M.incidentTriangles {v,w}).card = 1 := by
  change M.IsBoundaryEdge _ ↔ _
  constructor
  · intro h
    exact ⟨fun e => by subst w; simpa using M.card_of_mem_edges h.1,h.2⟩
  · rintro ⟨hvw,hc⟩
    obtain ⟨t,ht⟩ := Finset.card_pos.mp (hc ▸ one_pos)
    obtain ⟨ht,het⟩ := M.mem_incidentTriangles_iff.mp ht
    exact ⟨Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_powersetCard.mpr ⟨het,Finset.card_pair hvw⟩⟩,hc⟩

private theorem incidence_sum (M : TriangleMesh) (v : M.Vertex) :
    ∑ w : M.Vertex, (if w = v then 0 else ((M.incidentTriangles {v,w}).card : ZMod 2)) = 0 := by
  classical
  let a (w : M.Vertex) (t : Finset M.Vertex) : ZMod 2 :=
    if v ∈ t ∧ w ∈ t.erase v then 1 else 0
  have count (w : M.Vertex) :
      (if w = v then 0 else ((M.incidentTriangles {v,w}).card : ZMod 2)) =
        ∑ t ∈ M.triangles, a w t := by
    by_cases he : w = v
    · subst w
      simp [a]
    · simp only [ite_eq_right he]
      rw [show M.incidentTriangles {v,w} = M.triangles.filter (fun t => v ∈ t ∧ w ∈ t.erase v) by
        ext t
        simp [LeanEval.Topology.ClassificationOfSurfaces.Moise.TriangleMesh.incidentTriangles,
              Finset.insert_subset_iff,he]]
      simp [a]
  simp_rw [count]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t ht
  by_cases hv : v ∈ t
  · have size : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv,M.card_triangle t ht]
    have eq : Finset.univ.filter (fun w => w ≠ v ∧ w ∈ t) = t.erase v := by ext; simp
    simpa [a,hv,eq,size] using (show (2 : ZMod 2) = 0 by decide)
  · simp [a,hv]

/-- Every vertex on an incidence-one edge has another incidence-one edge.
The mod-two boundary of the triangular two-chain has zero boundary. -/
theorem mesh_boundary_no_leaf (M : TriangleMesh) (v : M.Vertex) :
    ¬ ∃! w, (meshBoundaryGraph M).Adj v w := by
  classical
  rintro ⟨a,ha,hu⟩
  have total := incidence_sum M v
  let f (w : M.Vertex) : ZMod 2 :=
    if w = v then 0 else ((M.incidentTriangles {v,w}).card : ZMod 2)
  have fa : f a = 1 := by
    obtain ⟨ne,sz⟩ := (boundary_graph_adj M).mp ha
    simp [f,ne.symm,sz]
  have elsewhere (w) (hn : w ≠ a) : f w = 0 := by
    by_cases hv : w = v
    · simp [f,hv]
    · have two := M.card_incidentTriangles_le_two (Finset.card_pair (Ne.symm hv))
      have notone : (M.incidentTriangles {v,w}).card ≠ 1 :=
        fun h => hn (hu w ((boundary_graph_adj M).mpr ⟨Ne.symm hv,h⟩))
      have cases : (M.incidentTriangles {v,w}).card = 0 ∨
          (M.incidentTriangles {v,w}).card = 2 := by omega
      rcases cases with h|h
      · simp [f,hv,h]
      · simpa [f,hv,h] using (show (2 : ZMod 2) = 0 by decide)
  have only : (∑ w, f w) = f a :=
    Finset.sum_eq_single a (fun w _ hw => elsewhere w hw) (by simp)
  exact zero_ne_one (total.symm.trans (only.trans fa))

private theorem exists_cycle_of_no_leaf {V : Type*} [Finite V] {G : SimpleGraph V}
    {a b : V} (hab : G.Adj a b) (hf : ∀ v, ¬ ∃! w, G.Adj v w) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle := by
  classical
  apply SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp
  intro ac
  let C := G.connectedComponentMk a
  have ha : a ∈ C.supp := rfl
  have hb := (C.mem_supp_congr_adj hab).mp ha
  have : Nontrivial C.supp := ⟨⟨⟨a,ha⟩,⟨b,hb⟩,fun h => hab.ne (congrArg Subtype.val h)⟩⟩
  let := Fintype.ofFinite C.supp
  have ht := ac.isTree_connectedComponent C
  obtain ⟨x,hx⟩ := ht.exists_vert_degree_one_of_nontrivial
  obtain ⟨z,hz,uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hx
  apply hf x
  exact ⟨z.val,hz,fun w hw => congrArg Subtype.val (uniq ⟨w,(C.mem_supp_congr_adj hw).mp x.property⟩ hw)⟩

theorem mesh_boundary_cycle (M : TriangleMesh) (hn : M.triangles.Nonempty) :
    ∃ (v : M.Vertex) (p : (meshBoundaryGraph M).Walk v v), p.IsCycle := by
  obtain ⟨_,_,e,he,_⟩ := M.exists_free_triangle (M.frontier_infinite_of_triangles_nonempty hn)
  obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp (M.card_of_mem_edges he.1)
  exact exists_cycle_of_no_leaf (G := meshBoundaryGraph M) (a := a) (b := b) he (mesh_boundary_no_leaf M)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
