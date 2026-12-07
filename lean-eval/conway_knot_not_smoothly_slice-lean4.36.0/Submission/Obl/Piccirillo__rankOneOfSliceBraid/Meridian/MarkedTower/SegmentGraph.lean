-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/SegmentGraph.lean.
-- Adapted from o150/x0392 at 715ed45, SegmentGraph.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.ComponentPolygons

open Set Function
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- The graph on endpoint labels of a family of nondegenerate segments. -/
def endpointGraph {I V : Type*} (l r : I → V) (ne : ∀ i, l i ≠ r i) : SimpleGraph V where
  Adj v w := ∃ i, ({v,w} : Set V) = {l i,r i}
  symm := ⟨fun v w ⟨i,h⟩ => ⟨i,(Set.pair_comm w v).trans h⟩⟩
  loopless := ⟨fun _ ⟨i,h⟩ => (Set.pair_eq_pair_iff.mp h).elim
    (fun h => ne i (h.1.symm.trans h.2)) (fun h => ne i (h.2.symm.trans h.1))⟩

private theorem segment_of_pair {I V : Type*} (p : V → SlicePlane) {l r : I → V} {v w : V} {i : I}
    (h : ({v,w} : Set V) = {l i,r i}) :
    segment ℝ (p v) (p w) = segment ℝ (p (l i)) (p (r i)) := by
  rcases Set.pair_eq_pair_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact segment_symm ..

/-- At a node lying on exactly two distinctly labelled segments there are exactly two
different neighboring nodes. -/
theorem two_segment_neighbors {I V : Type*} (l r : I → V) (ne : ∀ i, l i ≠ r i)
    (separate : Injective (fun i => ({l i,r i} : Set V)))
    (around : ∀ v, ∃ i j, i ≠ j ∧ ∀ k, (v = l k ∨ v = r k) ↔ k = i ∨ k = j) :
    ∀ v, ∃ a b, a ≠ b ∧ (endpointGraph l r ne).neighborSet v = {a,b} := by
  classical
  intro v
  let next (i : I) := if v = l i then r i else l i
  have ends (i : I) (w : V) : ({v,w} : Set V) = {l i,r i} ↔ (v = l i ∨ v = r i) ∧ w = next i := by
    rw [Set.pair_eq_pair_iff]
    by_cases h : v = l i
    · simp [next,h,ne i]
    · simp [next,h]
  obtain ⟨i,j,ij,which⟩ := around v
  have hi := (which i).mpr (Or.inl rfl)
  have hj := (which j).mpr (Or.inr rfl)
  have ei := (ends i (next i)).mpr ⟨hi,rfl⟩
  have ej := (ends j (next j)).mpr ⟨hj,rfl⟩
  refine ⟨next i,next j,fun h => ij (separate (ei.symm.trans ((congrArg (fun w => ({v,w} : Set V)) h).trans ej))),?_⟩
  ext w
  change (∃ k, ({v,w} : Set V) = {l k,r k}) ↔ w = next i ∨ w = next j
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨atV,toW⟩ := (ends k w).mp hk
    rcases (which k).mp atV with rfl | rfl
    · exact Or.inl toW
    · exact Or.inr toW
  · rintro (rfl | rfl)
    · exact ⟨i,ei⟩
    · exact ⟨j,ej⟩

/-- A marked family of segments with disjoint interiors and two incident labels per
vertex gives the actual polygonal circles of the planar realization. -/
theorem marked_polygons_of_segments {I V : Type*} [Finite V] (l r : I → V) (ne : ∀ i, l i ≠ r i)
    (p : V → SlicePlane) (pi : Injective p) (separate : Injective (fun i => ({l i,r i} : Set V)))
    (around : ∀ v, ∃ i j, i ≠ j ∧ ∀ k, (v = l k ∨ v = r k) ↔ k = i ∨ k = j)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (p (l i)) (p (r i)), x ∈ segment ℝ (p (l j)) (p (r j)) →
      ∃ v, (v = l i ∨ v = r i) ∧ (v = l j ∨ v = r j) ∧ x = p v) :
    ∃ C : (endpointGraph l r ne).ConnectedComponent → PolygonalCircle,
      Pairwise (fun i j => Disjoint (C i).carrier (C j).carrier) ∧
      ∀ i x, x ∈ (C i).carrier ↔ ∃ k, l k ∈ i.supp ∧ x ∈ segment ℝ (p (l k)) (p (r k)) := by
  let G := endpointGraph l r ne
  have crosses : MeetsAtEndpoints G p := by
    rintro a b v w ⟨i,hi⟩ ⟨j,hj⟩ diff x hx hy
    have ij : i ≠ j := fun eq => diff (hi.trans ((congrArg (fun k => ({l k,r k} : Set V)) eq).trans hj.symm))
    obtain ⟨k,h₁,h₂,rfl⟩ := meet i j ij x ((segment_of_pair p hi) ▸ hx) ((segment_of_pair p hj) ▸ hy)
    exact ⟨k,(show k ∈ ({a,b} : Set V) from hi ▸ h₁),(show k ∈ ({v,w} : Set V) from hj ▸ h₂),rfl⟩
  choose C hC using polygon_for_component (two_segment_neighbors l r ne separate around) pi crosses
  have marked (i : G.ConnectedComponent) (x : SlicePlane) : x ∈ (C i).carrier ↔
      ∃ k, l k ∈ i.supp ∧ x ∈ segment ℝ (p (l k)) (p (r k)) := by
    rw [hC]
    constructor
    · rintro ⟨a,ha,b,ab,hx⟩
      obtain ⟨k,hk⟩ := ab
      have first : l k = a ∨ l k = b := by
        rcases Set.pair_eq_pair_iff.mp hk with h | h
        · exact Or.inl h.1.symm
        · exact Or.inr h.2.symm
      exact ⟨k,first.elim (fun eq => eq ▸ ha) (fun eq => eq ▸ i.mem_supp_of_adj_mem_supp ha (G := G) ⟨k,hk⟩),
        (segment_of_pair p hk) ▸ hx⟩
    · rintro ⟨k,hk,hx⟩
      exact ⟨l k,hk,r k,⟨k,rfl⟩,hx⟩
  refine ⟨C,?_,marked⟩
  intro i j neij
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨k,hk,hs⟩ := (marked i x).mp hx
  obtain ⟨u,hu,ht⟩ := (marked j x).mp hy
  exact neij (((i.mem_supp_iff _).mp hk).symm.trans
    ((same_component_of_meet crosses (show G.Adj (l k) (r k) from ⟨k,rfl⟩)
      (show G.Adj (l u) (r u) from ⟨u,rfl⟩) hs ht).trans ((j.mem_supp_iff _).mp hu)))

theorem polygons_of_segments {I V : Type*} [Finite V] (l r : I → V) (ne : ∀ i, l i ≠ r i)
    (p : V → SlicePlane) (pi : Injective p) (separate : Injective (fun i => ({l i,r i} : Set V)))
    (around : ∀ v, ∃ i j, i ≠ j ∧ ∀ k, (v = l k ∨ v = r k) ↔ k = i ∨ k = j)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (p (l i)) (p (r i)), x ∈ segment ℝ (p (l j)) (p (r j)) →
      ∃ v, (v = l i ∨ v = r i) ∧ (v = l j ∨ v = r j) ∧ x = p v) :
    ∃ C : (endpointGraph l r ne).ConnectedComponent → PolygonalCircle,
      Pairwise (fun i j => Disjoint (C i).carrier (C j).carrier) ∧
      ∀ x, (∃ i, x ∈ segment ℝ (p (l i)) (p (r i))) ↔ x ∈ ⋃ i, (C i).carrier := by
  obtain ⟨C,hd,marked⟩ := marked_polygons_of_segments l r ne p pi separate around meet
  refine ⟨C,hd,fun x => ?_⟩
  constructor
  · rintro ⟨k,hk⟩
    let i := (endpointGraph l r ne).connectedComponentMk (l k)
    exact mem_iUnion.mpr ⟨i,(marked i x).mpr ⟨k,rfl,hk⟩⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨k,_,hk⟩ := (marked i x).mp hi
    exact ⟨k,hk⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
