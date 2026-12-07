-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/ProtectedSpokes.lean.
-- Adapted from this LOT tree, o011/x0019 at f299c70, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/ProtectedSpokes.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.TiltedResolution
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.StarTips

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm

open Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading

open Function Set Filter Topology LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.BraidSaddleMoves.SaddleBox (mk_ext)
noncomputable section

def inLimit (i : Bool) : ℝ := if i then 1/3 else 1/5
def outLimit (i : Bool) : ℝ := if i then 1/7 else 1/11

theorem limit_range (i : Bool) : inLimit i ∈ Ioo 0 1 ∧ outLimit i ∈ Ioo 0 1 := by
  cases i <;> norm_num [inLimit,outLimit]

theorem small_cuts : ∀ᶠ q in 𝓝[>] (0:ℝ), (∀ i, inLimit i ∈ Icc (inRadius q i) 1) ∧
    ∀ i, outLimit i ∈ Icc (outRadius q) 1 := by
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/100 by norm_num)] with q hq
  constructor
  · intro i
    refine ⟨?_,(limit_range i).1.2.le⟩
    have den : 0 < 1-q*sign i := by cases i <;> simp [sign] <;> linarith [hq.1,hq.2]
    apply (div_le_iff₀ den).mpr
    cases i <;> norm_num [sign,inLimit] <;> linarith [hq.1,hq.2]
  · intro i
    refine ⟨?_,(limit_range i).2.2.le⟩
    cases i <;> norm_num [outRadius,outLimit] <;> linarith [hq.2]

theorem projective_segment (a b : R3) (ha : a 2 ∈ Icc (-1) 1) (hb : b 2 ∈ Icc (-1) 1) :
    projectiveTurn.H 1 '' segment ℝ a b = segment ℝ (projectiveTurn.H 1 a) (projectiveTurn.H 1 b) := by
  obtain ⟨k,_,cover,along⟩ := projected_chord a b ha hb
  simp only [segment_eq_image_lineMap]
  conv_rhs => rw [← cover]
  simp only [← image_comp]
  exact EqOn.image_eq (fun t ht => along t ht)

private theorem tilted_spoke (inc i : Bool) {a r : ℝ} (ha : 0 < a) (hr : r ∈ Icc 0 a) :
    let v := if inc then input i else output i
    tilt.H 1 (r • v) ∈ segment ℝ center (tilt.H 1 (a • v)) := by
  dsimp only
  let v := if inc then input i else output i
  have e : AffineMap.lineMap center (tilt.H 1 (a • v)) (r/a) = tilt.H 1 (r • v) := by
    cases inc
    · change AffineMap.lineMap center (tilt.H 1 (a • output i)) (r/a) = tilt.H 1 (r • output i)
      rw [tilt_output i ha.le,tilt_output i hr.1,AffineMap.lineMap_apply_module]
      apply mk_ext <;> simp [center,mkR3] <;> field_simp [ha.ne']; ring
    · change AffineMap.lineMap center (tilt.H 1 (a • input i)) (r/a) = tilt.H 1 (r • input i)
      rw [tilt_input i ha.le,tilt_input i hr.1,AffineMap.lineMap_apply_module]
      apply mk_ext <;> simp [center,mkR3] <;> field_simp [ha.ne']; ring
  exact e ▸ lineMap_mem_segment ℝ _ _ (show r/a ∈ Icc 0 1 from
    ⟨div_nonneg hr.1 ha.le,(div_le_one ha).mpr hr.2⟩)

/-- The entire pair of shoulders on each side of the local window lies
on the four oriented straight edges protected by the relative graph move. -/
theorem protected_shoulders {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) :
    projectiveTurn.H 1 '' shoulders q inLimit outLimit ⊆ ⋃ k : Fin 4, segment ℝ (first k) (last k) := by
  have hc : center 2 ∈ Icc (-1) 1 := by norm_num [center,mkR3]
  rintro _ ⟨p,sp,rfl⟩
  rcases sp with h|h
  · obtain ⟨i,r,hr,rfl⟩ := mem_iUnion.mp h
    have hraw := tilted_spoke true i (limit_range i).1.1 ⟨(radius_mem hq i).1.1.le.trans hr.1,hr.2⟩
    have z : (tilt.H 1 (inLimit i • input i)) 2 ∈ Icc (-1) 1 := by
      rw [tilt_input i (limit_range i).1.1.le]; norm_num [mkR3]
    have mem := mem_image_of_mem (projectiveTurn.H 1) hraw
    simp only [ite_true] at mem
    rw [projective_segment _ _ hc z,projective_center,segment_symm] at mem
    cases i
    · exact mem_iUnion_of_mem (1 : Fin 4) mem
    · exact mem_iUnion_of_mem (0 : Fin 4) mem
  · obtain ⟨i,r,hr,rfl⟩ := mem_iUnion.mp h
    have hraw := tilted_spoke false i (limit_range i).2.1 ⟨(radius_mem hq i).2.1.le.trans hr.1,hr.2⟩
    have z : (tilt.H 1 (outLimit i • output i)) 2 ∈ Icc (-1) 1 := by
      rw [tilt_output i (limit_range i).2.1.le]; cases i <;> norm_num [mkR3,sign,outLimit]
    have mem := mem_image_of_mem (projectiveTurn.H 1) hraw
    simp only [Bool.false_eq_true,ite_false] at mem
    rw [projective_segment _ _ hc z,projective_center] at mem
    cases i
    · exact mem_iUnion_of_mem (3 : Fin 4) mem
    · exact mem_iUnion_of_mem (2 : Fin 4) mem

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
