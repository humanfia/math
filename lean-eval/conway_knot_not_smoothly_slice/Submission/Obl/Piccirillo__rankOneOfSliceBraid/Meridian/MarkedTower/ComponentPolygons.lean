-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/ComponentPolygons.lean.
-- Adapted from o150/x0392 at 715ed45, ComponentPolygons.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CyclePolygons

open Set Function
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- Applying the polygon realization to one induced component retains its vertex and
edge labels. This lets operations on the graph act on the actual closed curves. -/
theorem polygon_for_component {V : Type*} [Finite V] {G : SimpleGraph V}
    (degree : ∀ v, ∃ a b, a ≠ b ∧ G.neighborSet v = {a,b})
    {p : V → SlicePlane} (pi : Injective p) (meet : MeetsAtEndpoints G p) (i : G.ConnectedComponent) :
    ∃ C : PolygonalCircle, ∀ x, x ∈ C.carrier ↔
      ∃ a ∈ i.supp, ∃ b, G.Adj a b ∧ x ∈ segment ℝ (p a) (p b) := by
  classical
  let q (v : i) := p v.val
  have degree' (v : i) : ∃ a b : i, a ≠ b ∧ i.toSimpleGraph.neighborSet v = {a,b} := by
    obtain ⟨a,b,ne,eq⟩ := degree v.val
    have lift (u : V) (hu : u ∈ ({a,b} : Set V)) : u ∈ i.supp := i.mem_supp_of_adj_mem_supp v.2 (show u ∈ G.neighborSet v.val from eq.symm ▸ hu)
    let A : i := ⟨a,lift a (mem_insert ..)⟩
    let B : i := ⟨b,lift b (mem_insert_of_mem _ (mem_singleton _))⟩
    refine ⟨A,B,fun eq => ne (congrArg Subtype.val eq),?_⟩
    ext w
    change w.val ∈ G.neighborSet v.val ↔ w = A ∨ w = B
    rw [eq]
    change w.val = A.val ∨ w.val = B.val ↔ _
    exact (Subtype.ext_iff (a1 := w) (a2 := A)).symm.or (Subtype.ext_iff (a1 := w) (a2 := B)).symm
  have meet' : MeetsAtEndpoints i.toSimpleGraph q := by
    rintro a b u v hab huv diff x hx hy
    have different : ({a.val,b.val} : Set V) ≠ {u.val,v.val} := by
      intro eq
      apply diff
      rcases Set.pair_eq_pair_iff.mp eq with h | h
      · exact Set.pair_eq_pair_iff.mpr (Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
      · exact Set.pair_eq_pair_iff.mpr (Or.inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
    obtain ⟨k,ab,uv,out⟩ := meet (show G.Adj a.val b.val from hab) huv different hx hy
    have ki : k ∈ i.supp := ab.elim (fun eq => eq ▸ a.2) (fun eq => eq ▸ b.2)
    exact ⟨⟨k,ki⟩,ab.imp Subtype.ext Subtype.ext,uv.imp Subtype.ext Subtype.ext,out⟩
  obtain ⟨C,_,cover⟩ := cycle_polygons degree' (pi.comp Subtype.val_injective) meet'
  obtain ⟨u,hu⟩ := i.nonempty_supp
  let j := i.toSimpleGraph.connectedComponentMk ⟨u,hu⟩
  have : Subsingleton i.toSimpleGraph.ConnectedComponent := i.connected_toSimpleGraph.preconnected.subsingleton_connectedComponent
  refine ⟨C j,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨a,b,hab,hx⟩ := (cover x).mpr (mem_iUnion.mpr ⟨j,hx⟩)
    exact ⟨a.val,a.2,b.val,hab,hx⟩
  · rintro ⟨a,ha,b,hab,hx⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp ((cover x).mp
      ⟨⟨a,ha⟩,⟨b,i.mem_supp_of_adj_mem_supp ha hab⟩,hab,hx⟩)
    exact Subsingleton.elim k j ▸ hk

/-- Two geometrically intersecting drawn edges belong to the same graph component. -/
theorem same_component_of_meet {V : Type*} {G : SimpleGraph V} {p : V → SlicePlane}
    (meet : MeetsAtEndpoints G p) {a b u v : V} (ab : G.Adj a b) (uv : G.Adj u v)
    {x : SlicePlane} (hx : x ∈ segment ℝ (p a) (p b)) (hy : x ∈ segment ℝ (p u) (p v)) :
    G.connectedComponentMk a = G.connectedComponentMk u := by
  have which {a b : V} (h : G.Adj a b) {k : V} (hk : k = a ∨ k = b) :
      G.connectedComponentMk k = G.connectedComponentMk a := by
    rcases hk with rfl | rfl
    · rfl
    · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h.symm
  by_cases eq : ({a,b} : Set V) = {u,v}
  · exact which uv (show a ∈ ({u,v} : Set V) from eq ▸ (mem_insert a {b}))
  · obtain ⟨w,hw,hw',_⟩ := meet ab uv eq hx hy
    exact (which ab hw).symm.trans (which uv hw')

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
