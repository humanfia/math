-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/MappedGraph.lean.
-- Adapted from o004/x0003 7c25b66, Submission/Obl/Piccirillo__rankOneOfSliceBraid/MappedGraph.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.ArcSubdivisions
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleProjectivity

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function AffineMap LeanEval.KnotTheory
open Lib.RelativeGraphBraiding GraphPerturbation
open Piccirillo__readOpenedGridByVertexMotions (Partition)

noncomputable section
universe u

def StraightImage (h : R3 → R3) (x y : R3) := h '' segment ℝ x y = segment ℝ (h x) (h y)

/-- A directed embedded graph after a spatial map which takes each edge
to finitely many straight pieces. Each resulting edge keeps its original
label, and every original edge with straight image is left unsubdivided. -/
structure MappedGraph {ι : Type u} (a b : ι → R3) (h : R3 → R3) where
  edge : Type u
  finite : Finite edge
  first : edge → R3
  last : edge → R3
  parent : edge → ι
  embedded : EmbeddedEdges first last
  paths : ∀ i, DirectedPath (GraphEdge first last) (h (a i)) (h (b i)) (h '' segment ℝ (a i) (b i))
  subedge : ∀ e, segment ℝ (first e) (last e) ⊆ h '' segment ℝ (a (parent e)) (b (parent e))
  kept : ∀ e, StraightImage h (a (parent e)) (b (parent e)) →
    first e = h (a (parent e)) ∧ last e = h (b (parent e))
  exists_kept : ∀ i, StraightImage h (a i) (b i) → ∃ e, parent e = i

theorem mapped_graph {ι : Type u} [Finite ι] {a b : ι → R3} (E : EmbeddedEdges a b)
    (h : R3 → R3) (injective : Injective h)
    (parts : ∀ i, Partition (SegmentOn (h ∘ lineMap (a i) (b i))) 0 1) :
    Nonempty (MappedGraph a b h) := by
  classical
  let f (i : ι) : ℝ → R3 := h ∘ lineMap (a i) (b i)
  have start (i : ι) : f i 0 = h (a i) := by simp [f]
  have stop (i : ι) : f i 1 = h (b i) := by simp [f]
  have range (i : ι) : f i '' Icc 0 1 = h '' segment ℝ (a i) (b i) := by
    rw [segment_eq_image_lineMap,image_image]
    rfl
  have whole (i : ι) (hi : StraightImage h (a i) (b i)) : SegmentOn (f i) 0 1 :=
    (range i).trans (hi.trans (by rw [start,stop]))
  let C (i : ι) : SegmentSubdivision (f i) 0 1 :=
    if hi : StraightImage h (a i) (b i) then SegmentSubdivision.single zero_lt_one (whole i hi)
    else (SegmentSubdivision.of_partition (parts i)).some
  have cells (i : ι) (hi : StraightImage h (a i) (b i)) : (C i).cells = {(0,1)} := by simp [C,hi,SegmentSubdivision.single]
  have simple (i : ι) : Injective (f i) :=
    injective.comp (lineMap_injective (k := ℝ) (E.nondegenerate i))
  have meets (i j : ι) (ne : i ≠ j) (s : ℝ) (hs : s ∈ Icc 0 1) (t : ℝ) (ht : t ∈ Icc 0 1)
      (eq : f i s = f j t) : (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
    have orig : lineMap (a i) (b i) s = lineMap (a j) (b j) t := injective eq
    obtain ⟨le,re⟩ := E.endpoints i j ne _ ⟨lineMap_mem_segment ℝ _ _ hs,orig ▸ lineMap_mem_segment ℝ _ _ ht⟩
    have endpoint (i : ι) (s : ℝ) (e : lineMap (a i) (b i) s = a i ∨ lineMap (a i) (b i) s = b i) :
        s = 0 ∨ s = 1 := e.imp
      (fun h => lineMap_injective (k := ℝ) (E.nondegenerate i) (h.trans (lineMap_apply_zero ..).symm))
      (fun h => lineMap_injective (k := ℝ) (E.nondegenerate i) (h.trans (lineMap_apply_one ..).symm))
    exact ⟨endpoint i s le,endpoint j t (orig ▸ re)⟩
  refine ⟨⟨SegmentSubdivision.Cell C,SegmentSubdivision.finite_cells C,
    SegmentSubdivision.first C,SegmentSubdivision.last C,Sigma.fst,
    SegmentSubdivision.embedded C (fun i => (simple i).injOn) meets,?_,?_,?_,?_⟩⟩
  · intro i
    simpa only [start,stop,range] using SegmentSubdivision.following C i
  · rintro ⟨i,e,he⟩
    have incl : Icc e.1 e.2 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ((C i).bounds e he).1 ((C i).bounds e he).2.2
    exact ((C i).straight _ he) ▸ (range i ▸ image_mono (f := f i) incl)
  · rintro ⟨i,e,he⟩ hi
    have eq : e ∈ ({(0,1)} : Set (ℝ × ℝ)) := (cells i hi) ▸ he
    obtain rfl : e = (0,1) := eq
    exact ⟨start i,stop i⟩
  · intro i hi
    exact ⟨⟨i,(0,1),cells i hi ▸ rfl⟩,rfl⟩

/-- Transport a whole arbitrary embedded spatial graph through the saddle
chart, retaining its actual oriented carriers and unsplit straight spokes. -/
theorem saddle_position_graph {ι : Type u} [Finite ι] {a b : ι → R3} (E : EmbeddedEdges a b) :
    Nonempty (MappedGraph a b (saddlePosition.H 1)) :=
  mapped_graph E _ (LeftInverse.injective (saddlePosition.inv_left 1))
    (fun i => transformed_segment (a i) (b i) 0 1 zero_lt_one)

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
