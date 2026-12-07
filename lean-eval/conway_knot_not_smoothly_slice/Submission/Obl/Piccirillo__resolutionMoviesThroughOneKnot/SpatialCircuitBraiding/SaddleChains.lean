-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleChains.lean.
-- Adapted from o004/x0003 7c25b66, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleChains.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.MarkedDiamond

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function AffineMap LeanEval.KnotTheory
open Lib.RelativeGraphBraiding GraphPerturbation
open SaddleReading.SaddleGerm
open scoped unitInterval

noncomputable section

variable {κ : Type*} (a b : κ → R3)

theorem saddle_whole (q : ℝ) (i : κ) : ArcChain (SaddlePiece a b q) (a i) (b i) (segment ℝ (a i) (b i)) := by
  apply DirectedPath.step
  exact ⟨by simpa using SaddlePiece.graph (a := a) (b := b) (q := q) i 0 1 zero_lt_one,rfl⟩

theorem saddle_prefix (q : ℝ) (i : κ) {z : R3} (hz : z ∈ segment ℝ (a i) (b i)) :
    ArcChain (SaddlePiece a b q) (a i) z (segment ℝ (a i) z) := by
  obtain ⟨t,ht,rfl⟩ := segment_eq_image_lineMap ℝ (a i) (b i) ▸ hz
  rcases eq_or_lt_of_le ht.1 with he|lt
  · rw [←he,lineMap_apply_zero,segment_same]; exact .point _
  · refine .step ⟨?_,rfl⟩
    simpa using SaddlePiece.graph (a := a) (b := b) (q := q) i 0 (⟨t,ht⟩ : I) lt

theorem saddle_suffix (q : ℝ) (i : κ) {z : R3} (hz : z ∈ segment ℝ (a i) (b i)) :
    ArcChain (SaddlePiece a b q) z (b i) (segment ℝ z (b i)) := by
  obtain ⟨t,ht,rfl⟩ := segment_eq_image_lineMap ℝ (a i) (b i) ▸ hz
  rcases eq_or_lt_of_le ht.2 with rfl|lt
  · rw [lineMap_apply_one,segment_same]; exact .point _
  · refine .step ⟨?_,rfl⟩
    simpa using SaddlePiece.graph (a := a) (b := b) (q := q) i (⟨t,ht⟩ : I) 1 lt

theorem graph_saddle_chain {x y : R3} {S : Set R3} (p : DirectedPath (GraphEdge a b) x y S) (q : ℝ) :
    ArcChain (SaddlePiece a b q) x y S := by
  induction p with
  | point x => exact .point x
  | step e => obtain ⟨i,rfl,rfl,rfl⟩ := e; exact saddle_whole a b q i
  | join _ _ left right => exact left.join right

theorem chord_chain (q : ℝ) (i j : Bool) :
    ArcChain (SaddlePiece a b q) (innerInput q i) (innerOutput q j) (segment ℝ (innerInput q i) (innerOutput q j)) := by
  refine .step ⟨?_,rfl⟩
  simpa using SaddlePiece.chord (a := a) (b := b) (q := q) i j 0 1 zero_lt_one

private theorem placed_split (inc i : Bool) {u v w : ℝ} (hu : u ∈ Icc 0 1) (hw : w ∈ Icc 0 1)
    (uv : u ≤ v) (vw : v ≤ w) :
    segment ℝ (placedSpoke inc i u) (placedSpoke inc i v) ∪ segment ℝ (placedSpoke inc i v) (placedSpoke inc i w) =
    segment ℝ (placedSpoke inc i u) (placedSpoke inc i w) := by
  have hv : v ∈ Icc 0 1 := ⟨hu.1.trans uv,vw.trans hw.2⟩
  rw [←placed_interval _ _ hu hv uv,←placed_interval _ _ hv hw vw,←image_union,
    Icc_union_Icc_eq_Icc uv vw,placed_interval _ _ hu hw (uv.trans vw)]

theorem incoming_piece (q : ℝ) (i : Bool) {r : ℝ} (hr : r ∈ Icc 0 (tipLength true i)) :
    ArcChain (SaddlePiece (diamondFirst a b) (diamondLast a b) q)
      (placedSpoke true i 1) (placedSpoke true i r)
      (segment ℝ (placedSpoke true i 1) (placedSpoke true i r)) := by
  let k : Spoke := (true,i)
  let m := tipLength true i
  have hm : m ∈ Icc 0 1 := ⟨(tipLength_mem true i).1.le,(tipLength_mem true i).2.le⟩
  have ends : transformedSpoke k (spokeCut k) = placedSpoke true i m :=
    congrArg (placedSpoke true i) (spoke_at_cut k)
  have outer := saddle_whole (diamondFirst a b) (diamondLast a b) q (spokeFirstCell a b k)
  change ArcChain _ (placedSpoke true i (1-0)) (transformedSpoke k (spokeCut k))
    (segment ℝ (placedSpoke true i (1-0)) (transformedSpoke k (spokeCut k))) at outer
  rw [sub_zero,ends] at outer
  have contained : placedSpoke true i r ∈ segment ℝ (placedSpoke true i m) (placedSpoke true i 0) := by
    rw [segment_symm,←placed_interval _ _ (by simp) hm hm.1]
    exact mem_image_of_mem _ hr
  have core : placedSpoke true i r ∈ segment ℝ (diamondFirst a b (spokeLastCell a b k))
      (diamondLast a b (spokeLastCell a b k)) := by
    change _ ∈ segment ℝ (transformedSpoke k (spokeCut k)) (placedSpoke true i (1-1))
    rwa [ends,sub_self]
  have leftPath := saddle_prefix _ _ q (spokeLastCell a b k) core
  change ArcChain _ (transformedSpoke k (spokeCut k)) _ (segment ℝ (transformedSpoke k (spokeCut k)) _) at leftPath
  rw [ends] at leftPath
  have split := placed_split true i (show r ∈ Icc 0 1 from ⟨hr.1,hr.2.trans hm.2⟩) (show (1:ℝ) ∈ Icc 0 1 by simp) hr.2 hm.2
  rw [segment_symm ℝ (placedSpoke true i r) (placedSpoke true i m),segment_symm ℝ (placedSpoke true i m) (placedSpoke true i 1),
    union_comm,segment_symm ℝ (placedSpoke true i r) (placedSpoke true i 1)] at split
  exact split ▸ outer.join leftPath

theorem outgoing_piece (q : ℝ) (i : Bool) {r : ℝ} (hr : r ∈ Icc 0 (tipLength false i)) :
    ArcChain (SaddlePiece (diamondFirst a b) (diamondLast a b) q)
      (placedSpoke false i r) (placedSpoke false i 1)
      (segment ℝ (placedSpoke false i r) (placedSpoke false i 1)) := by
  let k : Spoke := (false,i)
  let m := tipLength false i
  have hm : m ∈ Icc 0 1 := ⟨(tipLength_mem false i).1.le,(tipLength_mem false i).2.le⟩
  have ends : transformedSpoke k (spokeCut k) = placedSpoke false i m :=
    congrArg (placedSpoke false i) (spoke_at_cut k)
  have outer := saddle_whole (diamondFirst a b) (diamondLast a b) q (spokeLastCell a b k)
  change ArcChain _ (transformedSpoke k (spokeCut k)) (placedSpoke false i 1)
    (segment ℝ (transformedSpoke k (spokeCut k)) (placedSpoke false i 1)) at outer
  rw [ends] at outer
  have core : placedSpoke false i r ∈ segment ℝ (diamondFirst a b (spokeFirstCell a b k))
      (diamondLast a b (spokeFirstCell a b k)) := by
    change _ ∈ segment ℝ (placedSpoke false i 0) (transformedSpoke k (spokeCut k))
    rw [ends,←placed_interval _ _ (by simp) hm hm.1]
    exact mem_image_of_mem _ hr
  have rightPath := saddle_suffix _ _ q (spokeFirstCell a b k) core
  change ArcChain _ _ (transformedSpoke k (spokeCut k)) (segment ℝ _ (transformedSpoke k (spokeCut k))) at rightPath
  rw [ends] at rightPath
  exact placed_split false i ⟨hr.1,hr.2.trans hm.2⟩ (show (1:ℝ) ∈ Icc 0 1 by simp) hr.2 hm.2 ▸ rightPath.join outer

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
