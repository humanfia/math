-- Adapted from this LOT tree, o061/x0175, Submission/Obl/Piccirillo__fillPolyhedralExterior/VertexLink.lean at 080ae90.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.BoundaryEdges

namespace Submission.Obl.Piccirillo__collarTriangulatedRegion

open Set Metric Geometry LeanEval.KnotTheory

/-- Enumerate a simple cycle when a finite nonempty graph has two distinct
neighbors at every vertex. The last edge returns to the first vertex. -/
private theorem simple_cycle {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V)
    (h : ∀ v, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) :
    ∃ (n : ℕ) (hn : 3 ≤ n) (u : Fin n → V), Function.Injective u ∧
      ∀ i, G.Adj (u i) (u ⟨(i.val+1)%n, Nat.mod_lt _ (by omega)⟩) := by
  classical
  let := Fintype.ofFinite V
  have hd (v : V) : 2 ≤ G.degree v := by
    obtain ⟨a,b,hab,ha,hb⟩ := h v
    exact Finset.one_lt_card.mpr ⟨a,(G.mem_neighborFinset v a).mpr ha,b,(G.mem_neighborFinset v b).mpr hb,hab⟩
  have hsum : ∑ _ : V, (2 : ℕ) ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ => hd v
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  change Fintype.card V * 2 ≤ 2 * G.edgeFinset.card at hsum
  have he : Nat.card V ≤ G.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, ← G.coe_edgeFinset, ncard_coe_finset]
    omega
  obtain ⟨v,p,hp⟩ := SimpleGraph.exists_isCycle_of_card_le he
  refine ⟨p.length,hp.three_le_length,fun i => p.getVert i.val,?_,?_⟩
  · intro i j hij
    exact Fin.ext (hp.getVert_injOn' (show i.val ≤ p.length-1 by omega)
      (show j.val ≤ p.length-1 by omega) hij)
  · intro i
    have hi := p.adj_getVert_succ i.isLt
    by_cases h : i.val+1 < p.length
    · simpa only [Nat.mod_eq_of_lt h] using hi
    · have heq : i.val+1 = p.length := by omega
      simpa only [heq,Nat.mod_self,p.getVert_zero,p.getVert_length] using hi

/-- At each vertex of the finite frontier mesh of a regular closed region,
there is a simple cyclic fan of actual triangular faces with that apex. -/
theorem boundary_vertex_cycle {E : Set R3} (hr : closure (interior E) = E)
    (B : SimplicialComplex ℝ R3) (hB : B.faces.Finite) (hS : B.space = frontier E)
    (p : R3) (hp : p ∈ B.vertices) :
    ∃ (n : ℕ) (hn : 3 ≤ n) (u : Fin n → R3), Function.Injective u ∧
      (∀ i, u i ≠ p) ∧ ∀ i, {p,u i,u ⟨(i.val+1)%n, Nat.mod_lt _ (by omega)⟩} ∈ B.faces := by
  classical
  let V : Set R3 := {q | q ≠ p ∧ ∃ r, r ≠ p ∧ r ≠ q ∧ {p,q,r} ∈ B.faces}
  have hfV : V.Finite := by
    have hv : B.vertices.Finite := B.vertices_eq ▸ hB.biUnion fun s _ => s.finite_toSet
    apply hv.subset
    rintro q ⟨_,r,_,_,hface⟩
    exact B.down_closed hface (by simp) (by simp)
  let := hfV.to_subtype
  have hne : V.Nonempty := by
    obtain ⟨t,ht,hcard,hpt⟩ := Submission.Lib.PolyhedralBoundaryTriangles.frontier_covered_by_triangles
      hr B hB hS p (hS ▸ B.vertices_subset_space hp)
    have hpt' := (B.vertex_mem_convexHull_iff hp ht).mp hpt
    obtain ⟨q,hq,hne⟩ := Finset.exists_mem_notMem_of_card_lt_card (show ({p} : Finset R3).card < t.card by simp [hcard])
    have hqp : q ≠ p := by simpa using hne
    obtain ⟨r,hrp,hrq,rfl⟩ := triangle_third_vertex hcard hqp.symm hpt' hq
    exact ⟨q,hqp,r,hrp,hrq,ht⟩
  let := hne.to_subtype
  have hswap (q r : R3) : ({p,q,r} : Finset R3) = {p,r,q} := congrArg (insert p) (Finset.pair_comm q r)
  let G : SimpleGraph V := {
    Adj := fun u v => u.val ≠ v.val ∧ {p,u.val,v.val} ∈ B.faces
    symm := ⟨by
      intro u v h
      exact ⟨h.1.symm,hswap u.val v.val ▸ h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  obtain ⟨n,hn,u,hu,hv⟩ := simple_cycle G (by
    intro q
    obtain ⟨hqp,r,hrp,hrq,ht⟩ := q.2
    obtain ⟨s,hsp,hsq,hsr,ht'⟩ := second_boundary_triangle hr B hB hS hqp.symm hrp.symm hrq.symm ht
    let a : V := ⟨r,hrp,q.val,hqp,hrq.symm,hswap q.val r ▸ ht⟩
    let b : V := ⟨s,hsp,q.val,hqp,hsq.symm,hswap q.val s ▸ ht'⟩
    exact ⟨a,b,fun e => hsr (congrArg Subtype.val e).symm,⟨hrq.symm,ht⟩,⟨hsq.symm,ht'⟩⟩)
  exact ⟨n,hn,fun i => (u i).val,Subtype.val_injective.comp hu,fun i => (u i).2.1,fun i => (hv i).2⟩

end Submission.Obl.Piccirillo__collarTriangulatedRegion
