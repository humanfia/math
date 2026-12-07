-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/CoreArcs.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/CoreArcs.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/CoreArcs.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.SourceFootprint

/-! The ordered source arcs project to a simple polygon in the intermediate
cover, even when different points have the same physical projection. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram

open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function Geometry LeanEval.KnotTheory
open SimpleGraph.ConnectedComponent (connectedComponentMk_eq_of_adj)
open PlanarCoordinates

noncomputable section
variable {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y}
variable {M : CrossingDiagram K f}

/-- Fibers of the disk in one double covering step have at most two points. -/
def AtMostTwo (K : SimplicialComplex ℝ R3) (f : R3 → Y) : Prop :=
  ∀ x ∈ K.space, ∀ y ∈ K.space, ∀ z ∈ K.space, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z

theorem Traverses.node_pair {e : CrossingPair K f} {v w : M.nodes} (h : M.Traverses e v.val w.val) :
    ({v,w} : Set M.nodes) = {M.firstNode e,M.lastNode e} := Set.pair_eq_pair_iff.mpr
  (h.elim (fun a => Or.inl ⟨Subtype.ext a.1,Subtype.ext a.2⟩) (fun a => Or.inr ⟨Subtype.ext a.1,Subtype.ext a.2⟩))

theorem Traverses.meeting {e k : CrossingPair K f} {v w p r : M.nodes}
    (h : M.Traverses e v.val w.val) (g : M.Traverses k p.val r.val) {z : R3 × R3}
    (he : z ∈ orderedFacePoints f e.s e.t) (hk : z ∈ orderedFacePoints f k.s k.t) :
    ∃ n : M.nodes, (n = v ∨ n = w) ∧ (n = p ∨ n = r) := by
  change (({v,w} : Set M.nodes) ∩ {p,r}).Nonempty
  rw [h.node_pair,g.node_pair]
  by_cases eq : e = k
  · subst k
    exact ⟨M.firstNode e,mem_insert ..,mem_insert ..⟩
  obtain ⟨a,b⟩ := M.meets_at_ends eq (M.points _ ▸ he) (M.points _ ▸ hk)
  let n : M.nodes := ⟨z,a.elim (fun eq => Or.inl ⟨e,eq.symm⟩) (fun eq => Or.inr ⟨e,eq.symm⟩)⟩
  exact ⟨n,a.imp Subtype.ext Subtype.ext,b.imp Subtype.ext Subtype.ext⟩

theorem pair_or_swap (two : AtMostTwo K f) {e k : CrossingPair K f} {z w : R3 × R3}
    (hz : z ∈ orderedFacePoints f e.s e.t) (hw : w ∈ orderedFacePoints f k.s k.t)
    (eq : f z.1 = f w.1) : z = w ∨ z = w.swap := by
  have a := K.convexHull_subset_space e.hs hz.1
  have b := K.convexHull_subset_space e.ht hz.2.1
  have d := K.convexHull_subset_space k.hs hw.1
  have g := K.convexHull_subset_space k.ht hw.2.1
  have first := (two _ a _ b _ d hz.2.2.2 eq).resolve_left hz.2.2.1
  have other := (two _ a _ b _ g hz.2.2.2 (eq.trans hw.2.2.2)).resolve_left hz.2.2.1
  rcases first with id|id
  · exact Or.inl (Prod.ext id (other.resolve_left (fun h => hw.2.2.1 (id.symm.trans h))))
  · exact Or.inr (Prod.ext (other.resolve_right (fun h => hw.2.2.1 (id.symm.trans h))) id)

namespace SignedTraversal
variable {c : PlanarCoordinates K} [Fintype K.vertices] {q : Y → R3}
variable (S : M.SignedTraversal c q)

/-- The original two source coordinates of the marked chord. -/
def arcPoint (v : M.nodes) (t : unitInterval) : R3 × R3 := AffineMap.lineMap v.val (S.next v).val t.val

theorem arcPoint_mem (v : M.nodes) (t : unitInterval) :
    S.arcPoint v t ∈ orderedFacePoints f (S.edgeAt v).s (S.edgeAt v).t := by
  have mem := lineMap_mem_segment ℝ v.val (S.next v).val t.property
  change S.arcPoint v t ∈ segment ℝ v.val (S.next v).val at mem
  rw [M.points]
  rcases S.edge_traverses v with ⟨a,b⟩|⟨a,b⟩
  · rwa [a,b] at mem
  · rwa [a,b,segment_symm] at mem

theorem physical_arc (H : ImmersedFaces K (q ∘ f)) (v : M.nodes) (t : unitInterval) :
    physicalCoordinates (q (f (S.arcPoint v t).1)) = AffineMap.lineMap
      (physicalCoordinates (q (f v.val.1))) (physicalCoordinates (q (f (S.next v).val.1))) t.val := by
  let e := S.edgeAt v
  obtain ⟨A,hA⟩ := H.affine e.s e.hs
  have tr := S.edge_traverses v
  let B := physicalCoordinates.toAffineEquiv.toAffineMap.comp A
  have Bx {x : R3} (hx : x ∈ sourceHull e.s) : physicalCoordinates (q (f x)) = B x := congrArg physicalCoordinates (hA hx)
  rw [Bx (S.arcPoint_mem v t).1,Bx (tr.start M).1,Bx ((tr.back M).start M).1]
  exact (congrArg B ((AffineMap.fst : R3 × R3 →ᵃ[ℝ] R3).apply_lineMap v.val (S.next v).val t.val)).trans (B.apply_lineMap ..)

theorem continuous_arc [TopologicalSpace Y] (cf : ContinuousOn f K.space) (v : M.nodes) :
    Continuous (fun t : unitInterval => f (S.arcPoint v t).1) := by
  have mem (t : unitInterval) := K.convexHull_subset_space (S.edgeAt v).hs (S.arcPoint_mem v t).1
  apply cf.comp_continuous _ mem
  change Continuous (fun t : unitInterval => ((AffineMap.lineMap (k := ℝ) v.val (S.next v).val) t.val).1)
  fun_prop

theorem same_component (v : M.nodes) :
    M.graph.connectedComponentMk v = M.graph.connectedComponentMk (S.next v) :=
  connectedComponentMk_eq_of_adj ((S.adjacent v _).mpr (Or.inl rfl))

/-- On a single actual ordered component, two parametrized projected arcs can
meet only if their marked endpoints coincide. -/
theorem core_simple (two : AtMostTwo K f) {v w : M.nodes}
    (component : M.graph.connectedComponentMk v = M.graph.connectedComponentMk w)
    {s t : unitInterval} (eq : f (S.arcPoint v s).1 = f (S.arcPoint w t).1) :
    v = w ∨ S.next v = w ∨ S.next w = v := by
  have a := S.arcPoint_mem v s
  have b := S.arcPoint_mem w t
  rcases pair_or_swap two a b eq with same|swapped
  · obtain ⟨n,hn,kn⟩ := (S.edge_traverses v).meeting (S.edge_traverses w) a (same ▸ b)
    rcases hn with rfl|rfl <;> rcases kn with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (S.next.injective h)
  · have bw : (S.arcPoint v s) ∈ orderedFacePoints f (S.edgeAt w).swap.s (S.edgeAt w).swap.t :=
      swapped ▸ swap_mem_face_points.mpr b
    have reversed : M.Traverses (S.edgeAt w).swap (M.exchange w).val (M.exchange (S.next w)).val := (S.edge_traverses w).swap M
    obtain ⟨n,hn,kn⟩ := (S.edge_traverses v).meeting reversed a bw
    have path := S.same_component v
    have other := connectedComponentMk_eq_of_adj (M.exchange_adj ((S.adjacent w _).mpr (Or.inl rfl)))
    have here : M.graph.connectedComponentMk n = M.graph.connectedComponentMk v :=
      hn.elim (fun h => congrArg _ h) (fun h => h ▸ path.symm)
    have there : M.graph.connectedComponentMk n = M.graph.connectedComponentMk (M.exchange w) :=
      kn.elim (fun h => congrArg _ h) (fun h => h ▸ other.symm)
    exact (S.distinct w (component.symm.trans (here.symm.trans there))).elim

end SignedTraversal
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram
