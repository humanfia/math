-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/ComponentOrbits.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/ComponentOrbits.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/ComponentOrbits.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.LiftedSupport
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PartnerMarkings

/-! The signed successor traverses exactly the parametrized source arcs of
each actual marked polygon, on both sides of the double cover. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram.SignedTraversal

open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function Geometry LeanEval.KnotTheory
open PlanarCoordinates

noncomputable section
variable {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y}
    {M : CrossingDiagram K f} {c : PlanarCoordinates K} [Fintype K.vertices] {q : Y → R3}

variable (S : M.SignedTraversal c q)

include S in
theorem component_distinct (i : M.graph.ConnectedComponent) : i ≠ M.componentExchange i :=
  i.ind (fun v => S.distinct v)

def componentNext (i : M.graph.ConnectedComponent) : Equiv.Perm i :=
  S.next.subtypePerm (p := fun v => v ∈ i.supp)
    (fun v => (i.mem_supp_congr_adj ((S.adjacent v _).mpr (Or.inl rfl))).symm)

theorem ordered_points (i : M.graph.ConnectedComponent) (z : R3 × R3) :
    z ∈ M.orderedCurve i ↔ ∃ v : i, ∃ t : unitInterval, S.arcPoint v.val t = z := by
  constructor
  · rintro ⟨e,mem,hz⟩
    have adj : M.graph.Adj (M.firstNode e) (M.lastNode e) := ⟨e,rfl⟩
    rcases (S.adjacent _ _).mp adj with along|back
    · rw [segment_eq_image_lineMap] at hz
      obtain ⟨t,ht,rfl⟩ := hz
      refine ⟨⟨_,mem⟩,⟨t,ht⟩,?_⟩
      change (AffineMap.lineMap (M.firstNode e).val (S.next (M.firstNode e)).val) t = _
      rw [along]
      rfl
    · rw [segment_symm,segment_eq_image_lineMap] at hz
      obtain ⟨t,ht,rfl⟩ := hz
      refine ⟨⟨M.lastNode e,i.mem_supp_of_adj_mem_supp mem adj⟩,⟨t,ht⟩,?_⟩
      change (AffineMap.lineMap (M.lastNode e).val (S.next (M.lastNode e)).val) t = _
      rw [back]
      rfl
  · rintro ⟨v,t,rfl⟩
    let e := S.edgeAt v.val
    have edge : M.graph.Adj (M.firstNode e) (M.lastNode e) := ⟨e,rfl⟩
    refine ⟨e,?_,M.points e ▸ S.arcPoint_mem v.val t⟩
    have start : v.val = M.firstNode e ∨ v.val = M.lastNode e :=
      (S.edge_traverses v.val).elim (fun h => Or.inl (Subtype.ext h.1)) (fun h => Or.inr (Subtype.ext h.1))
    exact start.elim (fun h => h ▸ v.property) (fun h => i.mem_supp_of_adj_mem_supp (h ▸ v.property) edge.symm)

def sideComponent (M : CrossingDiagram K f) (side : Bool) (i : M.graph.ConnectedComponent) :=
  if side then i else M.componentExchange i

variable {S}

omit [Fintype K.vertices] in
theorem carrier_image (R : M.CurveRealization c) (side : Bool) (i : M.graph.ConnectedComponent) :
    (R.circle (sideComponent M side i)).carrier = (fun z => c.project (sourceSide side z)) '' M.orderedCurve i := by
  have fst (j : M.graph.ConnectedComponent) : (R.circle j).carrier = (fun z : R3 × R3 => c.project z.1) '' M.orderedCurve j := by
    ext w
    rw [R.carrier]
    constructor
    · rintro ⟨e,mem,z,hz,rfl⟩
      exact ⟨z,⟨e,mem,hz⟩,rfl⟩
    · rintro ⟨z,⟨e,mem,hz⟩,rfl⟩
      exact ⟨e,mem,z,hz,rfl⟩
  cases side
  · change (R.circle (M.componentExchange i)).carrier = _
    rw [fst]
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.swap,(congrArg (fun j => z.swap ∈ M.orderedCurve j) (M.exchange_involutive i)).mp (M.swap_ordered hz),rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.swap,M.swap_ordered hz,rfl⟩
  · exact fst i

omit [Fintype K.vertices] in
theorem source_valid (i : M.graph.ConnectedComponent) {z : R3 × R3} (hz : z ∈ M.orderedCurve i) (side : Bool) :
    sourceSide side z ∈ K.space := by cases side <;> first | exact (M.valid_ordered hz).1 | exact (M.valid_ordered hz).2.1

theorem ordered_injective (S : M.SignedTraversal c q) (R : M.CurveRealization c) (two : AtMostTwo K f)
    (i : M.graph.ConnectedComponent) : InjOn (fun z : R3 × R3 => f z.1) (M.orderedCurve i) := by
  rintro z hz w hw eq
  obtain ⟨e,se,he⟩ := hz
  obtain ⟨k,sk,hk⟩ := hw
  rcases pair_or_swap two (M.points e ▸ he) (M.points k ▸ hk) eq with same|swapped
  · exact same
  · have there : c.project z.1 ∈ (R.circle (M.componentExchange i)).carrier := by
      apply (Set.ext_iff.mp (carrier_image R false i) _).mpr
      exact ⟨w,⟨k,sk,hk⟩,by rw [swapped]; rfl⟩
    have here : c.project z.1 ∈ (R.circle i).carrier := (Set.ext_iff.mp (carrier_image R true i) _).mpr ⟨z,⟨e,se,he⟩,rfl⟩
    exact (Set.disjoint_left.mp (R.disjoint (S.component_distinct i)) here there).elim

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram.SignedTraversal
