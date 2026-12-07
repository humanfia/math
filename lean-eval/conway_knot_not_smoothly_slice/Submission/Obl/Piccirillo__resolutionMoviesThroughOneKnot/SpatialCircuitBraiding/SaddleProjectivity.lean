-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleProjectivity.lean.
-- Adapted from o004/x0003 7c25b66, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleProjectivity.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.ProjectiveChains

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function AffineMap LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Piccirillo__readOpenedGridByVertexMotions (Partition LinearOn PL Splittable)
open SaddleReading.SaddleGerm

noncomputable section

/-- The common change of coordinates on the spatial exterior of a flat saddle. -/
def saddlePosition := Lib.PolygonRounding.composeIsotopies tilt projectiveTurn

private theorem pl_abs {f : ℝ → ℝ} (h : PL f) : PL (fun t => |f t|) := by
  simpa only [neg_one_mul,abs_eq_max_neg] using h.max (h.scale (-1))

private theorem tilt_coord_pl (f : ℝ → R3) (h : ∀ i, PL (fun t => f t i)) (i : Fin 3) :
    PL (fun t => tilt.H 1 (f t) i) := by
  fin_cases i
  · change PL (fun t => f t 0 + 2*1)
    exact (h 0).add (Piccirillo__readOpenedGridByVertexMotions.PL.const _)
  · change PL (fun t => f t 1 + 1*(|f t 2| - |f t 0|))
    simpa only [one_mul] using (h 1).add ((pl_abs (h 2)).sub (pl_abs (h 0)))
  · exact h 2

/-- Exterior polygonal curves stay polygonal even where the rays cross
a crease of the tilt or a clipping plane of the projective homeomorphism. -/
theorem saddle_position_partition (f : ℝ → R3) (h : ∀ i, PL (fun t => f t i)) :
    Splittable (SegmentOn (saddlePosition.H 1 ∘ f)) := by
  let N (t : ℝ) := tilt.H 1 (f t)
  let D (t : ℝ) := 1 - (1/4:ℝ) * max (-1) (min 1 (N t 2))
  have den : PL D := (Piccirillo__readOpenedGridByVertexMotions.PL.const 1).sub
    (((Piccirillo__readOpenedGridByVertexMotions.PL.const (-1)).max
      ((Piccirillo__readOpenedGridByVertexMotions.PL.const 1).min (tilt_coord_pl f h 2))).scale (1/4))
  have pos (t : ℝ) : 0 < D t := by
    have le : max (-1:ℝ) (min 1 (N t 2)) ≤ 1 := max_le (by norm_num) (min_le_left ..)
    dsimp only [D]; linarith
  have form : saddlePosition.H 1 ∘ f = fun t => (D t)⁻¹ • N t := by
    funext t
    change (1 - (max 0 (min 1 (1:ℝ))/4)*max (-1) (min 1 (N t 2)))⁻¹ • N t = _
    norm_num [D]
  rw [form]
  exact projective_partition N D (tilt_coord_pl f h) den pos

/-- A finite subdivision of a single arbitrary directed exterior segment
in its original affine clock, through the whole change of coordinates. -/
theorem transformed_segment (x y : R3) :
    Splittable (SegmentOn (saddlePosition.H 1 ∘ lineMap x y)) := by
  apply saddle_position_partition
  intro i
  convert Piccirillo__readOpenedGridByVertexMotions.PL.affine (y i-x i) (x i) using 1
  funext t
  rw [lineMap_apply_module]
  change (1-t)*x i+t*y i = _
  ring

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
