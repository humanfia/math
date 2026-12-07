import Submission.Lib.KirbyMeridians.Meridian

namespace Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.MarkedHandles
open Submission.Lib.KirbyIsotopy Submission.Lib.KirbyMeridians

theorem triangle_rim_hull (a b c : R3) :
    convexHull ℝ (segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a) =
      convexHull ℝ ({a,b,c} : Set R3) := by
  let D := convexHull ℝ ({a,b,c} : Set R3)
  have ha : a ∈ D := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ D := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ D := subset_convexHull ℝ _ (by simp)
  have cv : Convex ℝ D := convex_convexHull .. 
  refine Subset.antisymm (convexHull_min ?_ cv) (convexHull_mono ?_)
  · exact union_subset (union_subset (cv.segment_subset ha hb) (cv.segment_subset hb hc)) (cv.segment_subset hc ha)
  · rintro x (rfl | rfl | rfl)
    · exact Or.inl (Or.inl (left_mem_segment ..))
    · exact Or.inl (Or.inr (left_mem_segment ..))
    · exact Or.inr (left_mem_segment ..)

end Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle
