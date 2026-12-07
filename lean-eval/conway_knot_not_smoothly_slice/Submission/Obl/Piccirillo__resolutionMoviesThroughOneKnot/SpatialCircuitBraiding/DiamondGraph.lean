-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/DiamondGraph.lean.
-- Adapted from o004/x0003 7c25b66, Submission/Obl/Piccirillo__rankOneOfSliceBraid/DiamondGraph.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.FlatSpokes

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function AffineMap LeanEval.KnotTheory
open Lib.RelativeGraphBraiding GraphPerturbation Lib.BandedUnlink
open SaddleReading.SaddleGerm

noncomputable section

variable {ι : Type*} (a b : ι → R3)

/-- The exterior edges and four directed center-to-corner arms of a single
flat band. The entering arms run from their corner to the center. -/
def diamondArc : ι ⊕ Spoke → ℝ → R3 := Sum.elim (fun i => lineMap (a i) (b i)) flatSpoke
def placedArc (i : ι ⊕ Spoke) := saddlePosition.H 1 ∘ diamondArc a b i

structure DiamondExterior (rev : Bool) : Prop where
  embedded : EmbeddedEdges a b
  clear : carrier a b ∩ flatStrip rev '' strip ⊆ corners
  cornerEnds : ∀ i x, x ∈ segment ℝ (a i) (b i) → x ∈ corners → x = a i ∨ x = b i

/-- Any vertex touched by an edge of an embedded graph is one of its ends. -/
theorem graph_vertex_ends (E : EmbeddedEdges a b) {i : ι} {x : R3}
    (mem : x ∈ segment ℝ (a i) (b i)) (vertex : x ∈ vertices a b) : x = a i ∨ x = b i := by
  rcases vertex with ⟨j,rfl⟩|⟨j,rfl⟩
  · rcases eq_or_ne i j with rfl|ne
    · exact Or.inl rfl
    · exact (E.endpoints i j ne _ ⟨mem,left_mem_segment ..⟩).1
  · rcases eq_or_ne i j with rfl|ne
    · exact Or.inr rfl
    · exact (E.endpoints i j ne _ ⟨mem,right_mem_segment ..⟩).1

private theorem edge_time {x y : R3} (ne : x ≠ y) (t : ℝ)
    (h : lineMap x y t = x ∨ lineMap x y t = y) : t=0 ∨ t=1 :=
  h.imp (fun e => lineMap_injective (k := ℝ) ne (e.trans (lineMap_apply_zero ..).symm))
    (fun e => lineMap_injective (k := ℝ) ne (e.trans (lineMap_apply_one ..).symm))

theorem DiamondExterior.simple {rev : Bool} (E : DiamondExterior a b rev) (i : ι ⊕ Spoke) :
    Injective (placedArc a b i) := by
  apply (LeftInverse.injective (saddlePosition.inv_left 1)).comp
  cases i with
  | inl e => exact lineMap_injective (k := ℝ) (E.embedded.nondegenerate e)
  | inr k => exact flatSpoke_injective k

theorem DiamondExterior.meets {rev : Bool} (E : DiamondExterior a b rev) :
    ∀ i j, i ≠ j → ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, placedArc a b i s = placedArc a b j t →
      (s=0 ∨ s=1) ∧ (t=0 ∨ t=1) := by
  have cross (i : ι) (k : Spoke) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
      (eq : lineMap (a i) (b i) s = flatSpoke k t) : (s=0 ∨ s=1) ∧ (t=0 ∨ t=1) := by
    have onEdge := lineMap_mem_segment ℝ (a i) (b i) hs
    have corner := E.clear ⟨mem_iUnion_of_mem i onEdge,eq ▸ flatSpoke_in_strip rev k ht⟩
    exact ⟨edge_time (E.embedded.nondegenerate i) s (E.cornerEnds i _ onEdge corner),
      radius_endpoint (Or.inr (corner_radius (radius_mem_interval k ht).1 (eq ▸ corner)))⟩
  intro i j ne s hs t ht equal
  have eq : diamondArc a b i s = diamondArc a b j t := LeftInverse.injective (saddlePosition.inv_left 1) equal
  rcases i with i|k <;> rcases j with j|l
  · have e : lineMap (a i) (b i) s = lineMap (a j) (b j) t := eq
    have hit := E.embedded.endpoints i j (fun h => ne (congrArg Sum.inl h)) _
      ⟨lineMap_mem_segment ℝ _ _ hs,e ▸ lineMap_mem_segment ℝ _ _ ht⟩
    exact ⟨edge_time (E.embedded.nondegenerate i) s hit.1,
      edge_time (E.embedded.nondegenerate j) t (e ▸ hit.2)⟩
  · exact cross i l hs ht eq
  · exact (cross j k ht hs eq.symm).symm
  · have both := distinct_rays (fun h => ne (congrArg Sum.inr h))
      (radius_mem_interval k hs).1 (radius_mem_interval l ht).1 eq
    exact ⟨radius_endpoint (Or.inl both.1),radius_endpoint (Or.inl both.2)⟩

def diamondSubdivision : (i : ι ⊕ Spoke) → SegmentSubdivision (placedArc a b i) 0 1
  | .inl i => (SegmentSubdivision.of_partition (transformed_segment (a i) (b i) 0 1 zero_lt_one)).some
  | .inr k => spokeSubdivision k

abbrev DiamondCell := SegmentSubdivision.Cell (diamondSubdivision a b)
def diamondFirst := SegmentSubdivision.first (diamondSubdivision a b)
def diamondLast := SegmentSubdivision.last (diamondSubdivision a b)

theorem finite_diamond [Finite ι] : Finite (DiamondCell a b) :=
  SegmentSubdivision.finite_cells (diamondSubdivision a b)

theorem diamond_embedded {rev : Bool} (E : DiamondExterior a b rev) :
    EmbeddedEdges (diamondFirst a b) (diamondLast a b) :=
  SegmentSubdivision.embedded (diamondSubdivision a b) (fun i => (E.simple a b i).injOn) (E.meets a b)

/-- The original exterior is traversed in the same direction by the graph
after the local tilt and page projectivity. -/
theorem diamond_exterior_path (i : ι) : DirectedPath (GraphEdge (diamondFirst a b) (diamondLast a b))
    (saddlePosition.H 1 (a i)) (saddlePosition.H 1 (b i))
    (saddlePosition.H 1 '' segment ℝ (a i) (b i)) := by
  have h := SegmentSubdivision.following (diamondSubdivision a b) (.inl i)
  change DirectedPath _ (saddlePosition.H 1 (lineMap _ _ (0:ℝ))) (saddlePosition.H 1 (lineMap _ _ (1:ℝ)))
    ((saddlePosition.H 1 ∘ lineMap (a i) (b i)) '' Icc 0 1) at h
  simpa only [diamondFirst,diamondLast,lineMap_apply_zero,lineMap_apply_one,image_comp,←segment_eq_image_lineMap] using h

theorem spoke_cells (k : Spoke) : (diamondSubdivision a b (.inr k)).cells =
    {(0,spokeCut k),(spokeCut k,1)} := by
  change ({(0,spokeCut k)} : Set (ℝ × ℝ)) ∪ {(spokeCut k,1)} = _
  ext e; rfl

def spokeFirstCell (k : Spoke) : DiamondCell a b :=
  ⟨.inr k,(0,spokeCut k),by rw [spoke_cells]; exact Or.inl rfl⟩

def spokeLastCell (k : Spoke) : DiamondCell a b :=
  ⟨.inr k,(spokeCut k,1),by rw [spoke_cells]; exact Or.inr rfl⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
