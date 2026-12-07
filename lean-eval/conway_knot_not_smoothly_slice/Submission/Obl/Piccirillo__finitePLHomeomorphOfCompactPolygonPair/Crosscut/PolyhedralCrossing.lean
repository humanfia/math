-- Adapted from this LOT tree, root (x0440), 5ccee48a, Submission/Obl/Root/PolyhedralCrossing.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.RectangleContinuation
import Mathlib.Analysis.Convex.Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.PolyhedralCrossing

open Set Metric Topology Relation
open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.RectangleContinuation

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]

/-- A sufficiently small portion of a finite union of closed convex cells is
star-shaped around the specified point, including on singular edges. -/
theorem local_segments (cell : ι → Set E) (closed : ∀ i, IsClosed (cell i))
    (convex : ∀ i, Convex ℝ (cell i)) {W : Set E} (op : IsOpen W) {z : E} (hz : z ∈ W) :
    ∃ δ > 0, ∀ y ∈ ⋃ i, cell i, dist y z < δ → segment ℝ z y ⊆ W ∩ ⋃ i, cell i := by
  classical
  let V := W ∩ ⋂ i : {i // z ∉ cell i}, (cell i.val)ᶜ
  have hV : IsOpen V := op.inter (isOpen_iInter_of_finite fun i => (closed i.val).isOpen_compl)
  have zv : z ∈ V := ⟨hz,mem_iInter.mpr fun i => i.property⟩
  obtain ⟨δ,positive,small⟩ := Metric.isOpen_iff.mp hV z zv
  refine ⟨δ,positive,?_⟩
  intro y has near
  obtain ⟨i,hi⟩ := mem_iUnion.mp has
  have zi : z ∈ cell i := by
    by_contra h
    exact (mem_iInter.mp (small near).2 ⟨i,h⟩) hi
  exact subset_inter
    (((convex_ball z δ).segment_subset (mem_ball_self positive) near).trans (small.trans inter_subset_left))
    (((convex i).segment_subset zi hi).trans (subset_iUnion cell i))

/-- Every two points of a connected set in an open band on a finite
polyhedron can be joined by finitely many straight segments in that band. -/
theorem finite_segments (cell : ι → Set E) (closed : ∀ i, IsClosed (cell i))
    (convex : ∀ i, Convex ℝ (cell i)) {W D : Set E} (op : IsOpen W) (conn : IsPreconnected D)
    (inside : D ⊆ W ∩ ⋃ i, cell i) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ReflTransGen (fun a b => segment ℝ a b ⊆ W ∩ ⋃ i, cell i) x y := by
  let R := fun a b => segment ℝ a b ⊆ W ∩ ⋃ i, cell i
  let G : Set D := {p | ReflTransGen R x p.val}
  have loc (p : D) : ∀ᶠ q in nhds p, (q ∈ G ↔ p ∈ G) := by
    obtain ⟨δ,pos,stars⟩ := local_segments cell closed convex op (inside p.property).1
    filter_upwards [Metric.ball_mem_nhds p pos] with q near
    have edge : R p.val q.val := stars q.val (inside q.property).2 near
    have back : R q.val p.val := by simpa only [R,segment_symm ℝ q.val p.val] using edge
    exact ⟨fun e => e.tail back,fun e => e.tail edge⟩
  have go : IsOpen G := isOpen_iff_mem_nhds.mpr fun p hp => (loc p).mono fun _ e => e.mpr hp
  have stop : IsOpen Gᶜ := isOpen_iff_mem_nhds.mpr fun p hp => (loc p).mono fun _ e hm => hp (e.mp hm)
  have cl : IsClopen G := ⟨isOpen_compl_iff.mp stop,go⟩
  let : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp conn
  have start : (⟨x,hx⟩ : D) ∈ G := ReflTransGen.refl
  have every := isPreconnected_univ.subset_isClopen cl ⟨⟨x,hx⟩,mem_univ _,start⟩
  exact every (mem_univ (⟨y,hy⟩ : D))

/-- Cross an open band on one fixed physical polyhedron, using a continuous
parameter rectangle whose separating zero set maps into the band. -/
theorem crossing (cell : ι → Set E) (closed : ∀ i, IsClosed (cell i)) (convex : ∀ i, Convex ℝ (cell i))
    (f : C(Square,ℝ)) (chart : C(Square,E)) {W : Set E} (op : IsOpen W)
    (bottom : ∀ t, 0 ≤ f (t,0)) (top : ∀ t, f (t,1) ≤ 0)
    (hits : ∀ p, f p = 0 → chart p ∈ W ∩ ⋃ i, cell i) :
    ∃ s t : unitInterval, f (0,s) = 0 ∧ f (1,t) = 0 ∧
      ReflTransGen (fun a b => segment ℝ a b ⊆ W ∩ ⋃ i, cell i) (chart (0,s)) (chart (1,t)) := by
  obtain ⟨C,_,joined,zero,⟨s,hs⟩,t,ht⟩ := crossing_zero_set f bottom top
  refine ⟨s,t,zero _ hs,zero _ ht,?_⟩
  exact finite_segments cell closed convex op (joined.isPreconnected.image chart chart.continuous.continuousOn)
    (image_subset_iff.mpr fun p hp => hits p (zero p hp)) (mem_image_of_mem chart hs) (mem_image_of_mem chart ht)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.PolyhedralCrossing
