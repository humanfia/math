import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RelativeSampling

open Set Function LeanEval.KnotTheory
open Submission.Lib.KnotMotion Submission.Lib.PolygonMotion Submission.Lib.PolygonProductTube
open Submission.Obl.Piccirillo__inscribedPolygonRoundings

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- Every integer edge occurs in the finite cyclic list, including at a
negative index and at either side of the chosen initial point. -/
theorem image_eq_integer_edges (P : PLKnot) :
    P.image = ⋃ k : ℤ, segment ℝ (vertex P k) (vertex P (k+1)) := by
  let e (k : ℤ) := segment ℝ (vertex P k) (vertex P (k+1))
  have per : Periodic e (P.vertices.length:ℤ) := by
    intro k
    simp [e,vertex,add_right_comm k (P.vertices.length:ℤ) 1]
  rw [image_eq_union_segments]
  change (⋃ i : Fin P.vertices.length, e i.val) = ⋃ k : ℤ, e k
  apply Subset.antisymm
  · exact iUnion_subset (fun i => subset_iUnion e i.val)
  · apply iUnion_subset
    intro k
    exact (periodic_index per k) ▸ subset_iUnion (fun i : Fin P.vertices.length => e i.val) (index P k)

/-- On an equally spaced cyclic grid reversal changes only the order of
the edges, including for a continuous clock with no affine intervals. -/
theorem image_sampled_reverse {f : ℝ → R3} (per : Periodic f period) {n : ℕ} (hn : 3 ≤ n) :
    (sampledPolygon n hn (fun s => f (-s))).image = (sampledPolygon n hn f).image := by
  have reversePer : Periodic (fun s => f (-s)) period :=
    fun s => by simpa only [neg_add,←sub_eq_add_neg] using per.sub_eq (-s)
  let e (k : ℤ) := segment ℝ (f (meshPoint (meshStep n) k)) (f (meshPoint (meshStep n) (k+1)))
  have rev (k : ℤ) : segment ℝ (f (-meshPoint (meshStep n) k)) (f (-meshPoint (meshStep n) (k+1))) =
      e (-k-1) := by
    rw [segment_symm]
    simp only [e,meshPoint,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_one]
    congr 2 <;> ring
  simp only [image_eq_integer_edges,sampled_vertex hn reversePer,sampled_vertex hn per,rev]
  change (⋃ k : ℤ, e (-k-1)) = ⋃ k : ℤ, e k
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨k,h⟩; exact ⟨_,h⟩
  · rintro ⟨k,h⟩; exact ⟨-k-1,by simpa only [neg_sub,neg_neg,sub_neg_eq_add,add_sub_cancel_left] using h⟩

/-- A projected motion can match an independent final clock without any
orientation condition on the source samples. -/
theorem ProjectedFamily.match_samples_in_open {F : unitInterval → ℝ → R3} (hf : ProjectedFamily F)
    {W : Set R3} (ow : IsOpen W) (inside : ∀ t s, F t s ∈ W) {g : ℝ → R3}
    (cg : Continuous g) (pg : Periodic g period) (ig : InjOn g (Ico 0 period))
    (same : range g = range (F 1)) : SampleEquivalenceIn W (F 0) g := by
  obtain good | ⟨r,hr,rev⟩ := hf.match_end_in_open ow inside cg pg ig same
  · exact good
  · refine ⟨r,hr,fun n hn h => ?_⟩
    simpa only [image_sampled_reverse (hf.periodic 0) hn] using rev n hn h

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
