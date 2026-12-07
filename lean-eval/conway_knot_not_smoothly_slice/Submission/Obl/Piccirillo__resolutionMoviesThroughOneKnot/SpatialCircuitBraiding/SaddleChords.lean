-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleChords.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleChords.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleSections

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function AffineMap LeanEval.KnotTheory
open Lib.RelativeGraphBraiding
open SaddleReading.SaddleGerm
open scoped unitInterval

noncomputable section

def innerInput (q : ℝ) (i : Bool) := projectiveTurn.H 1 (tilt.H 1 (inRadius q i • input i))
def innerOutput (q : ℝ) (j : Bool) := projectiveTurn.H 1 (tilt.H 1 (outRadius q • output j))

theorem projective_forward {x y : R3} (h : ForwardEdge x y) :
    ForwardEdge (projectiveTurn.H 1 x) (projectiveTurn.H 1 y) := by
  obtain ⟨r,hr,er⟩ := projective_dilation 1 x
  obtain ⟨s,hs,es⟩ := projective_dilation 1 y
  change 0 < turn (horizontal _) (horizontal _)
  rw [er,es,map_smul,map_smul]
  have eq : turn (r • horizontal x) (s • horizontal y) = r*s*turn (horizontal x) (horizontal y) := by
    simp [turn_apply,smul_eq_mul]; ring
  rw [eq]
  exact mul_pos (mul_pos hr hs) h

theorem chord_forward {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (i j : Bool) : ForwardEdge (innerInput q i) (innerOutput q j) := by
  apply projective_forward
  obtain ⟨ha,hb⟩ := radius_mem hq i
  rw [tilt_input i ha.1.le,tilt_output j hb.1.le]
  change 0 < (2+sign i*inRadius q i)*outRadius q - (-inRadius q i)*2
  have pos : 0 < 2+sign i*inRadius q i := by cases i <;> simp [sign] <;> linarith [ha.1,ha.2]
  nlinarith only [mul_pos pos hb.1,ha.1]

private theorem projective_segment {x y : R3} (hx : x 2 ∈ Icc (-1) 1) (hy : y 2 ∈ Icc (-1) 1) :
    projectiveTurn.H 1 '' segment ℝ x y = segment ℝ (projectiveTurn.H 1 x) (projectiveTurn.H 1 y) := by
  obtain ⟨k,_,range,point⟩ := projected_chord x y hx hy
  rw [segment_eq_image_lineMap,segment_eq_image_lineMap,image_image]
  conv_rhs => rw [← range,image_image]
  apply image_congr
  intro t ht
  exact point t ht

/-- Every resolving spatial chord is a single forward affine segment in
the coordinates of the protected graph. -/
theorem chord_segment {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (i j : Bool) :
    projectiveTurn.H 1 '' (point q i j '' Icc 0 1) = segment ℝ (innerInput q i) (innerOutput q j) := by
  let a := inRadius q i
  let b := outRadius q
  obtain ⟨ha,hb⟩ := radius_mem hq i
  have ta : tilt.H 1 '' segment ℝ (a • input i) (b • output j) =
      segment ℝ (tilt.H 1 (a • input i)) (tilt.H 1 (b • output j)) := by
    rw [segment_eq_image_lineMap,segment_eq_image_lineMap,image_image]
    exact image_congr (fun t ht => tilt_chord i j ha.1.le hb.1.le ht)
  rw [point_image hq i j,ta]
  apply projective_segment
  · rw [tilt_input i ha.1.le]; change (0:ℝ) ∈ Icc (-1) 1; norm_num
  · rw [tilt_output j hb.1.le]
    change sign j * b ∈ Icc (-1) 1
    cases j <;> simp [sign,b] <;> constructor <;> linarith [hb.1,hb.2]

/-- The circuit may traverse a subdivided exterior edge or any directed
subsegment of a single chord in the two local resolutions. -/
inductive SaddlePiece {κ : Type*} (a b : κ → R3) (q : ℝ) : R3 → R3 → Prop
  | graph (i : κ) (s t : I) (inc : s < t) :
      SaddlePiece a b q (lineMap (a i) (b i) (s:ℝ)) (lineMap (a i) (b i) (t:ℝ))
  | chord (i j : Bool) (s t : I) (inc : s < t) :
      SaddlePiece a b q (lineMap (innerInput q i) (innerOutput q j) (s:ℝ))
        (lineMap (innerInput q i) (innerOutput q j) (t:ℝ))

theorem SaddlePiece.in_window {κ : Type*} {a b : κ → R3} {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) {U : Set R3}
    (window : ∀ i j, projectiveTurn.H 1 '' (point q i j '' Icc 0 1) ⊆ U) {x y : R3}
    (piece : SaddlePiece a b q x y) : ResolutionPiece a b U x y := by
  cases piece with
  | graph i s t inc => exact .graph i s t inc
  | chord i j s t inc =>
    have f := chord_forward hq i j
    apply ResolutionPiece.localEdge
    · change 0 < turn (projection (lineMap _ _ (s:ℝ))) (projection (lineMap _ _ (t:ℝ)))
      rw [projection.apply_lineMap,projection.apply_lineMap,turn_lineMap]
      exact mul_pos (sub_pos.mpr (show (s:ℝ) < t from inc)) f
    · have sub := window i j
      rw [chord_segment hq] at sub
      exact ((convex_segment (innerInput q i) (innerOutput q j)).segment_subset
        (lineMap_mem_segment ℝ _ _ s.property) (lineMap_mem_segment ℝ _ _ t.property)).trans sub

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
