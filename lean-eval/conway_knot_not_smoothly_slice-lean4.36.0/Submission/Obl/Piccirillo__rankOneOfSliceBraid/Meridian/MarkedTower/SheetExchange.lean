-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/SheetExchange.lean.
-- Adapted from o150/x0392 at 715ed45, SheetExchange.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePolygons

open Set Function Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram

variable {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y} (M : CrossingDiagram K f)

/-- Interchanging the source parameters takes the endpoints of each actual crossing
segment to the endpoints of the crossing with the opposite face order. -/
theorem swap_endpoint {e : CrossingPair K f} {z : R3 × R3} (h : z = M.a e ∨ z = M.b e) :
    z.swap = M.a e.swap ∨ z.swap = M.b e.swap := by
  have hz : z ∈ orderedFacePoints f e.s e.t := M.points e ▸
    h.elim (fun eq => eq ▸ left_mem_segment ..) (fun eq => eq ▸ right_mem_segment ..)
  have mem : z.swap ∈ segment ℝ (M.a e.swap) (M.b e.swap) := M.points e.swap ▸ swap_mem_face_points.mpr hz
  obtain ⟨i,hi,_⟩ := h.elim (fun eq => eq ▸ M.first e) (fun eq => eq ▸ M.last e)
  by_contra! ne
  exact M.inner e.swap z.swap (mem_openSegment_of_ne_left_right ne.1.symm ne.2.symm mem) i hi.symm

def exchange (v : M.nodes) : M.nodes :=
  ⟨v.val.swap,by
    obtain ⟨e,h⟩ : ∃ e : CrossingPair K f, v.val = M.a e ∨ v.val = M.b e := by
      rcases v.2 with ⟨e,h⟩ | ⟨e,h⟩
      · exact ⟨e,Or.inl h.symm⟩
      · exact ⟨e,Or.inr h.symm⟩
    exact (M.swap_endpoint h).elim (fun eq => Or.inl ⟨e.swap,eq.symm⟩) (fun eq => Or.inr ⟨e.swap,eq.symm⟩)⟩

def exchangePerm : Equiv.Perm M.nodes := Involutive.toPerm M.exchange (fun _ => rfl)

theorem exchange_val (v : M.nodes) : (M.exchange v).val = v.val.swap := rfl

theorem valid_node (v : M.nodes) : v.val.1 ∈ K.space ∧ v.val.2 ∈ K.space ∧ v.val.1 ≠ v.val.2 ∧ f v.val.1 = f v.val.2 := by
  have valid (e : CrossingPair K f) {z : R3 × R3} (h : z ∈ segment ℝ (M.a e) (M.b e)) :
      z.1 ∈ K.space ∧ z.2 ∈ K.space ∧ z.1 ≠ z.2 ∧ f z.1 = f z.2 := by
    have hz := (M.points e).symm ▸ h
    exact ⟨K.convexHull_subset_space e.hs hz.1,K.convexHull_subset_space e.ht hz.2.1,hz.2.2⟩
  rcases v.2 with ⟨e,h⟩ | ⟨e,h⟩
  · exact h ▸ valid e (left_mem_segment ..)
  · exact h ▸ valid e (right_mem_segment ..)

theorem exchange_ne (v : M.nodes) : M.exchange v ≠ v := fun eq =>
  (M.valid_node v).2.2.1 (congrArg (fun w : M.nodes => w.val.2) eq)

theorem unique_edge_labels : Injective (fun e : CrossingPair K f => ({M.firstNode e,M.lastNode e} : Set M.nodes)) := by
  intro e k eq
  apply M.injective_ends
  rcases Set.pair_eq_pair_iff.mp eq with h | h
  · exact Set.pair_eq_pair_iff.mpr (Or.inl ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩)
  · exact Set.pair_eq_pair_iff.mpr (Or.inr ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩)

theorem swapped_label {v w : M.nodes} {e : CrossingPair K f}
    (h : ({v,w} : Set M.nodes) = {M.firstNode e,M.lastNode e}) :
    ({M.exchange v,M.exchange w} : Set M.nodes) = {M.firstNode e.swap,M.lastNode e.swap} := by
  have ne : v ≠ w := fun eq => (Set.pair_eq_pair_iff.mp h).elim
    (fun p => M.distinct_nodes e (p.1.symm.trans (eq.trans p.2)))
    (fun p => M.distinct_nodes e (p.2.symm.trans (eq.symm.trans p.1)))
  have atEnd (x : M.nodes) (hx : x ∈ ({v,w} : Set M.nodes)) :
      M.exchange x = M.firstNode e.swap ∨ M.exchange x = M.lastNode e.swap := by
    rw [h] at hx
    have ends : x = M.firstNode e ∨ x = M.lastNode e := hx
    exact (M.swap_endpoint (ends.imp (congrArg Subtype.val) (congrArg Subtype.val))).imp Subtype.ext Subtype.ext
  obtain hv|hv := atEnd v (mem_insert ..) <;> obtain hw|hw := atEnd w (mem_insert_of_mem _ (mem_singleton _))
  · exact (ne (M.exchangePerm.injective (hv.trans hw.symm))).elim
  · exact Set.pair_eq_pair_iff.mpr (Or.inl ⟨hv,hw⟩)
  · exact Set.pair_eq_pair_iff.mpr (Or.inr ⟨hv,hw⟩)
  · exact (ne (M.exchangePerm.injective (hv.trans hw.symm))).elim

theorem exchange_adj {v w : M.nodes} (h : M.graph.Adj v w) : M.graph.Adj (M.exchange v) (M.exchange w) := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.swap,M.swapped_label he⟩

noncomputable def label {v w : M.nodes} (h : M.graph.Adj v w) : CrossingPair K f := Exists.choose h

theorem label_spec {v w : M.nodes} (h : M.graph.Adj v w) :
    ({v,w} : Set M.nodes) = {M.firstNode (M.label h),M.lastNode (M.label h)} := Exists.choose_spec h

theorem label_symm {v w : M.nodes} (h : M.graph.Adj v w) : M.label h.symm = M.label h :=
  M.unique_edge_labels ((M.label_spec h.symm).symm.trans ((Set.pair_comm w v).trans (M.label_spec h)))

theorem label_exchange {v w : M.nodes} (h : M.graph.Adj v w) : M.label (M.exchange_adj h) = (M.label h).swap :=
  M.unique_edge_labels ((M.label_spec (M.exchange_adj h)).symm.trans (M.swapped_label (M.label_spec h)))

/-- Reversing an edge by exchanging sheets would put its midpoint on the diagonal. -/
theorem midpoint_ne {v w : M.nodes} (h : M.graph.Adj v w) :
    midpoint ℝ v.val.1 w.val.1 ≠ midpoint ℝ v.val.2 w.val.2 := by
  obtain ⟨e,he⟩ := h
  have mem (u v : R3 × R3) : midpoint ℝ u v ∈ segment ℝ u v :=
    openSegment_subset_segment ℝ _ _ (midpoint_mem_openSegment ..)
  have mid : midpoint ℝ v.val w.val ∈ segment ℝ (M.a e) (M.b e) := by
    rcases Set.pair_eq_pair_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact mem _ _
    · rw [midpoint_comm]
      exact mem _ _
  exact (show midpoint ℝ v.val w.val ∈ orderedFacePoints f e.s e.t from M.points e ▸ mid).2.2.1

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram
