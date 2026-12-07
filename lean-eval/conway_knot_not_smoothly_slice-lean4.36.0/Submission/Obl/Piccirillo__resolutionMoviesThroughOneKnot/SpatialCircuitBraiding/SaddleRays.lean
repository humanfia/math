-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleRays.lean.
-- Adapted from o004/x0003 7c25b66, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleRays.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.MappedGraph
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.PermutationSaddle
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.StarTips

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function AffineMap LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Lib.RelativeGraphBraiding
open SaddleReading.SaddleGerm
open Lib.BraidSaddleMoves.SaddleBox (mk_ext)
open scoped unitInterval

noncomputable section

/-- A spoke entering the saddle uses decreasing radius, a spoke leaving it
uses increasing radius. The four marked tips are those of the regular star. -/
def ray (incoming side : Bool) := if incoming then input side else output side
def tipLength (incoming side : Bool) : ℝ :=
  if incoming then if side then 1/3 else 1/5 else if side then 1/7 else 1/11

theorem tipLength_mem (incoming side : Bool) : tipLength incoming side ∈ Ioo (0:ℝ) 1 := by
  cases incoming <;> cases side <;> norm_num [tipLength]

def spokePoint (incoming side : Bool) (r : ℝ) := r • ray incoming side
def placedSpoke (incoming side : Bool) (r : ℝ) := saddlePosition.H 1 (spokePoint incoming side r)

theorem spokePoint_injective (inc i : Bool) : Injective (spokePoint inc i) := by
  intro s t eq
  rcases inc with _|_ <;> cases i
  all_goals first
    | simpa [spokePoint,ray,input,output,sign,mkR3] using congrArg (fun p : R3 => p 0) eq
    | simpa [spokePoint,ray,input,output,sign,mkR3] using congrArg (fun p : R3 => p 2) eq

theorem positioned_zero : saddlePosition.H 1 0 = SaddleReading.SaddleGerm.center := by
  change projectiveTurn.H 1 (tilt.H 1 0) = _
  have e := tilt_input true (a := 0) le_rfl
  have h0 : tilt.H 1 0 = SaddleReading.SaddleGerm.center := by simpa [SaddleReading.SaddleGerm.center] using e
  rw [h0,projective_center]

theorem placedSpoke_injective (inc i : Bool) : Injective (placedSpoke inc i) :=
  (LeftInverse.injective (saddlePosition.inv_left 1)).comp (spokePoint_injective inc i)

private theorem tilt_spoke_height (inc i : Bool) {r : ℝ} (hr : r ∈ Icc 0 1) :
    (tilt.H 1 (spokePoint inc i r)) 2 ∈ Icc (-1:ℝ) 1 := by
  cases inc
  · change (tilt.H 1 (r • output i)) 2 ∈ _
    rw [tilt_output i hr.1]
    cases i <;> simp [sign,mkR3] <;> constructor <;> linarith [hr.1,hr.2]
  · change (tilt.H 1 (r • input i)) 2 ∈ _
    rw [tilt_input i hr.1]; norm_num [mkR3]

private theorem spoke_line (inc i : Bool) (r s t : ℝ) :
    lineMap (spokePoint inc i r) (spokePoint inc i s) t = spokePoint inc i (lineMap r s t) := by
  rw [lineMap_apply_module,lineMap_apply_module]
  simp only [spokePoint,smul_smul,smul_eq_mul,add_smul]

private theorem tilt_spoke_line (inc i : Bool) {r s t : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : t ∈ Icc 0 1) :
    tilt.H 1 (lineMap (spokePoint inc i r) (spokePoint inc i s) t) =
      lineMap (tilt.H 1 (spokePoint inc i r)) (tilt.H 1 (spokePoint inc i s)) t := by
  have ge : 0 ≤ lineMap r s t := (convex_Ici (0:ℝ)).segment_subset hr hs (lineMap_mem_segment ℝ r s ht)
  rw [spoke_line]
  cases inc
  · change tilt.H 1 (_ • output i) = lineMap (tilt.H 1 (r • output i)) (tilt.H 1 (s • output i)) t
    rw [tilt_output i ge,tilt_output i hr,tilt_output i hs,lineMap_apply_module,lineMap_apply_module]
    apply mk_ext <;> simp [mkR3] <;> ring
  · change tilt.H 1 (_ • input i) = lineMap (tilt.H 1 (r • input i)) (tilt.H 1 (s • input i)) t
    rw [tilt_input i ge,tilt_input i hr,tilt_input i hs,lineMap_apply_module,lineMap_apply_module]
    apply mk_ext <;> simp [mkR3] <;> ring

theorem straight_spoke (inc i : Bool) {r s : ℝ} (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    StraightImage (saddlePosition.H 1) (spokePoint inc i r) (spokePoint inc i s) := by
  have tilts : StraightImage (tilt.H 1) (spokePoint inc i r) (spokePoint inc i s) := by
    rw [StraightImage,segment_eq_image_lineMap,segment_eq_image_lineMap,image_image]
    exact image_congr (fun t ht => tilt_spoke_line inc i hr.1 hs.1 ht)
  obtain ⟨k,_,rk,ek⟩ := projected_chord _ _ (tilt_spoke_height inc i hr) (tilt_spoke_height inc i hs)
  change (projectiveTurn.H 1 ∘ tilt.H 1) '' _ = _
  rw [image_comp,tilts,segment_eq_image_lineMap,segment_eq_image_lineMap,image_image]
  conv_rhs => rw [←rk,image_image]
  exact image_congr (fun t ht => ek t ht)

theorem spoke_interval (inc i : Bool) {r s : ℝ} (le : r ≤ s) :
    spokePoint inc i '' Icc r s = segment ℝ (spokePoint inc i r) (spokePoint inc i s) := by
  rw [←segment_eq_Icc le,segment_eq_image_lineMap,segment_eq_image_lineMap,image_image]
  exact image_congr (fun t _ => (spoke_line inc i r s t).symm)

theorem placed_interval (inc i : Bool) {r s : ℝ} (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (le : r ≤ s) :
    placedSpoke inc i '' Icc r s = segment ℝ (placedSpoke inc i r) (placedSpoke inc i s) := by
  change (saddlePosition.H 1 ∘ spokePoint inc i) '' _ = _
  rw [image_comp,spoke_interval inc i le]
  exact straight_spoke inc i hr hs

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
