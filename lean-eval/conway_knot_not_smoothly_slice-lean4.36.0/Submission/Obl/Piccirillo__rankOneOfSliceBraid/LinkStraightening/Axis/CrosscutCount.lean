-- Adapted from this LOT tree, o154/x0452 at 64779ca, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/CrosscutCount.lean.
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

open Set Finset SimpleGraph

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

/-- There are at least V-E components that are trees, even if other components
of the dual graph contain arbitrarily many cycles. -/
theorem card_le_edges_add_tree_components {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nat.card V ≤ G.edgeSet.ncard + Nat.card {c : G.ConnectedComponent // c.toSimpleGraph.IsTree} := by
  classical
  let := Fintype.ofFinite G.ConnectedComponent
  have per (c : G.ConnectedComponent) : c.supp.ncard ≤ c.toSimpleGraph.edgeSet.ncard +
      if c.toSimpleGraph.IsTree then 1 else 0 := by
    have h := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    change c.supp.ncard ≤ c.toSimpleGraph.edgeSet.ncard + 1 at h
    split_ifs with tree
    · exact h
    · have ne : c.toSimpleGraph.edgeSet.ncard + 1 ≠ c.supp.ncard :=
        fun eq => tree <| SimpleGraph.isTree_iff_connected_and_card.mpr ⟨c.connected_toSimpleGraph,eq⟩
      omega
  rw [← G.sum_connectedComponent_ncard_supp, ← G.sum_connectedComponent_ncard_edgeSet]
  have total := sum_le_sum (s := (univ : Finset G.ConnectedComponent)) (fun c _ => per c)
  simpa [sum_add_distrib,Nat.card_eq_fintype_card,Fintype.card_subtype] using total

/-- Insert a vertex in each glued seam. Distinct seams may join the same two
pieces. They still contribute distinct edges to the resulting simple graph. -/
def seamIncidenceGraph {P E : Type*} (side : E → Bool → P) : SimpleGraph (P ⊕ E) :=
  SimpleGraph.fromEdgeSet (range fun ij : E × Bool =>
    s(Sum.inl (side ij.1 ij.2), Sum.inr ij.1))

theorem seamIncidenceGraph_edges {P E : Type*} [Finite E] (side : E → Bool → P)
    (distinct : ∀ e, side e false ≠ side e true) :
    (seamIncidenceGraph side).edgeSet.ncard = 2 * Nat.card E := by
  classical
  let edge (ij : E × Bool) : Sym2 (P ⊕ E) := s(Sum.inl (side ij.1 ij.2),Sum.inr ij.1)
  have inj : Function.Injective edge := by
    rintro ⟨i,b⟩ ⟨j,c⟩ eq
    rcases Sym2.eq_iff.mp eq with alright | impossible
    · obtain rfl := Sum.inr.inj alright.2
      have same := Sum.inl.inj alright.1
      cases b <;> cases c <;> first | rfl | exact ((distinct i) same).elim | exact ((distinct i) same.symm).elim
    · exact (Sum.inl_ne_inr impossible.1).elim
  have dis : Disjoint (range edge) Sym2.diagSet := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨e,b⟩,rfl⟩ hd
    exact Sum.inl_ne_inr ((Sym2.mk_isDiag_iff).mp hd)
  change (SimpleGraph.fromEdgeSet (range edge)).edgeSet.ncard = _
  rw [SimpleGraph.edgeSet_fromEdgeSet,sdiff_eq_left.mpr dis,Set.ncard_range_of_injective inj,
    Nat.card_prod,Nat.card_eq_fintype_card (α := Bool)]
  simp [Nat.mul_comm]

/-- When each polygon disk is cut along proper arcs, an additional crossing of
an old seam creates one extra disk and one extra seam. Thus the lower bound
on components glued along a tree is independent of the number of crossings. -/
theorem count_tree_regions {P E : Type*} [Finite P] [Finite E] (side : E → Bool → P)
    (distinct : ∀ e, side e false ≠ side e true) {pieces seams cuts crosses : ℕ}
    (hp : Nat.card P = pieces + cuts + crosses) (he : Nat.card E = seams + crosses) :
    pieces + cuts ≤ seams + Nat.card {c : (seamIncidenceGraph side).ConnectedComponent //
      c.toSimpleGraph.IsTree} := by
  have h := card_le_edges_add_tree_components (seamIncidenceGraph side)
  rw [Nat.card_sum,seamIncidenceGraph_edges side distinct,hp,he] at h
  omega

/-- A sufficient number of cuts forces a tree region with at most two cut
sides and disjoint from the original unmarked boundary. Each cut contributes
only two sides across the entire surface. -/
theorem exists_small_tree_region {R : Type*} [Fintype R] (rim : Set R) (sides : R → ℕ)
    {pieces seams cuts outside : ℕ} (trees : pieces + cuts ≤ seams + Nat.card R)
    (boundary : rim.ncard ≤ outside) (cost : ∑ r : R, sides r ≤ 2*cuts)
    (many : 3*(seams+outside) < 3*pieces+cuts) :
    ∃ r : R, r ∉ rim ∧ sides r ≤ 2 := by
  classical
  by_contra! no
  have lower : 3 * ((univ : Finset R).filter (· ∉ rim)).card ≤ ∑ r : R, sides r := by
    calc
      _ = ∑ r ∈ (univ : Finset R).filter (· ∉ rim), 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ r ∈ (univ : Finset R).filter (· ∉ rim), sides r :=
        sum_le_sum (fun r hr => no r (mem_filter.mp hr).2)
      _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)
  have all := Finset.card_filter_add_card_filter_not (s := (univ : Finset R)) (p := (· ∈ rim))
  have rimCount : ((univ : Finset R).filter (· ∈ rim)).card = rim.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext
    simp
  rw [rimCount, card_univ, ← Nat.card_eq_fintype_card] at all
  omega

/-- Label the intervals between consecutive crossings on each marked boundary
edge by the region on its inward side. The same unordered pair of regions
continues along each crosscut to its other endpoint. If enough ordinary tree
regions occur, one of them occupies precisely one interval on both marks,
with the same two adjacent crossings. -/
theorem two_polar_intervals {R : Type*} (left right : ℕ → R) (good : Finset R) (n : ℕ)
    (seen : ∀ r ∈ good, ∃ k ≤ n, left k = r)
    (ends : left 0 ∉ good ∧ left n ∉ good ∧ right 0 ∉ good ∧ right n ∉ good)
    (pairing : ∀ i < n, ∀ r, (left i = r ∨ left (i+1) = r) ↔
      (right i = r ∨ right (i+1) = r))
    (many : n + 1 < 2 * good.card) :
    ∃ r ∈ good, ∃ j, 0 < j ∧ j < n ∧
      (∀ k ≤ n, left k = r ↔ k = j) ∧ (∀ k ≤ n, right k = r ↔ k = j) := by
  classical
  let I := Finset.range (n+1)
  let own (r : R) := I.filter (fun k => left k = r)
  have total : ∑ r ∈ good, (own r).card ≤ n+1 := by
    rw [show (∑ r ∈ good, (own r).card) = (I.filter (fun k => left k ∈ good)).card
      from sum_card_fiberwise_eq_card_filter I good left]
    exact (Finset.card_filter_le ..).trans (Finset.card_range _).le
  obtain ⟨r,gr,one⟩ : ∃ r ∈ good, (own r).card = 1 := by
    by_contra! no
    have two (r) (hr : r ∈ good) : 2 ≤ (own r).card := by
      obtain ⟨k,hk,e⟩ := seen r hr
      have mem : k ∈ own r := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),e⟩
      have pos := Finset.card_pos.mpr ⟨k,mem⟩
      have := no r hr
      omega
    have lower := Finset.sum_le_sum two
    simp only [Finset.sum_const,smul_eq_mul] at lower
    omega
  obtain ⟨j,sole⟩ := Finset.card_eq_one.mp one
  have ownj : j ∈ own r := sole.symm ▸ Finset.mem_singleton_self j
  obtain ⟨ji,lj⟩ := Finset.mem_filter.mp ownj
  have jle : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ji)
  have uniq (k) (hk : k ≤ n) : left k = r ↔ k = j := by
    refine ⟨fun lk => ?_,fun eq => eq ▸ lj⟩
    have member : k ∈ own r := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),lk⟩
    exact Finset.mem_singleton.mp (sole ▸ member)
  have jl : j ≠ 0 := fun ez => ends.1 (ez ▸ lj.symm ▸ gr)
  have jn : j ≠ n := fun ez => ends.2.1 (ez ▸ lj.symm ▸ gr)
  have rt (k) (hk : k ≤ n) (rk : right k = r) : k = j := by
    have nz : k ≠ 0 := fun e => ends.2.2.1 (e ▸ rk.symm ▸ gr)
    have nn : k ≠ n := fun e => ends.2.2.2 (e ▸ rk.symm ▸ gr)
    have suc : k-1+1 = k := by omega
    have before := (pairing (k-1) (by omega) r).mpr (Or.inr (suc.symm ▸ rk))
    have after := (pairing k (by omega) r).mpr (Or.inl rk)
    rw [suc,uniq (k-1) (by omega),uniq k hk] at before
    rw [uniq k hk,uniq (k+1) (by omega)] at after
    omega
  have rj : right j = r := by
    rcases (pairing j (by omega) r).mp (Or.inl lj) with ok | wrong
    · exact ok
    · have := rt (j+1) (by omega) wrong
      omega
  exact ⟨r,gr,j,by omega,by omega,uniq,fun k hk => ⟨rt k hk,fun eq => eq ▸ rj⟩⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
