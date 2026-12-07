-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/OutsideGeometry.lean.
-- Adapted from this LOT tree, o011/x0019 at f299c70, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/OutsideGeometry.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.ProtectedSpokes

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm

open Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading

open Set Function LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.BandedUnlink
noncomputable section

/-- The spatial exterior passed to relative graph braiding includes the
parts of the four rays beyond their fixed tips. It does not depend on the cut width. -/
def graphExterior (C : Set R3) := tilt.H 1 '' C ∪ outerSpokes inLimit outLimit

theorem graphExterior_compact {C : Set R3} (hc : IsCompact C) : IsCompact (graphExterior C) := by
  have tc := tilt.continuous.uncurry_left 1
  have spokes (a : Bool → R3) (r : Bool → ℝ) :
      IsCompact (⋃ i, (fun u : ℝ => tilt.H 1 (u • a i)) '' Icc (r i) 1) :=
    isCompact_iUnion (fun i => isCompact_Icc.image (tc.comp (continuous_id.smul continuous_const)))
  exact (hc.image tc).union ((spokes input inLimit).union (spokes output outLimit))

private theorem origin_in_flat (rev : Bool) : (0:R3) ∈ flatStrip rev '' strip := by
  refine ⟨(1/2,1/2),by norm_num [strip],?_⟩
  cases rev <;> apply Submission.Lib.BraidSaddleMoves.SaddleBox.mk_ext <;> norm_num [flatStrip,mkR3]

theorem graphExterior_away {C : Set R3} {rev : Bool} (clear : C ∩ flatStrip rev '' strip ⊆ corners) :
    center ∉ graphExterior C := by
  have nonzero : (0:R3) ∉ corners := by
    rintro (⟨i,e⟩|⟨j,e⟩)
    · have h := congrArg (fun x : R3 => x 0) e
      cases i <;> norm_num [input,sign,mkR3] at h
    · have h := congrArg (fun x : R3 => x 2) e
      cases j <;> norm_num [output,sign,mkR3] at h
  have t0 : tilt.H 1 0 = center := by simpa [center,mkR3] using (tilt_input true (le_refl (0:ℝ)))
  rintro (⟨p,hp,eq⟩|hi|ho)
  · have ep : p = 0 := LeftInverse.injective (tilt.inv_left 1) (eq.trans t0.symm)
    exact nonzero (clear ⟨ep ▸ hp,origin_in_flat rev⟩)
  · obtain ⟨i,r,hr,eq⟩ := mem_iUnion.mp hi
    have pos : 0 < r := (limit_range i).1.1.trans_le hr.1
    change tilt.H 1 (r • input i) = center at eq
    rw [tilt_input i pos.le] at eq
    have h := congrArg (fun x : R3 => x 1) eq
    change -r = 0 at h
    linarith only [pos,h]
  · obtain ⟨i,r,hr,eq⟩ := mem_iUnion.mp ho
    have pos : 0 < r := (limit_range i).2.1.trans_le hr.1
    change tilt.H 1 (r • output i) = center at eq
    rw [tilt_output i pos.le] at eq
    exact pos.ne' (congrArg (fun x : R3 => x 1) eq)

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
