/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/CoordinateGauges.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.CoarsePlaneAssignments

namespace Submission.Lib.K4PotentialStripAtlas.CoordinateGauges
open Submission.Lib.K4PotentialPlaneMenus

open Set
open Submission.Lib.K4ChartLifting Submission.Lib.K4VelocityStrips
open scoped BigOperators RealInnerProductSpace

noncomputable section

def swapMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

def swapPlane (v : Plane) : Plane := WithLp.toLp 2 ![v 1, v 0]

theorem swapMatrix_det : swapMatrix.det = -1 := by norm_num [swapMatrix, Matrix.det_fin_two]

theorem swapMatrix_inv : swapMatrix⁻¹ = swapMatrix := by
  rw [Matrix.inv_def, swapMatrix_det, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [swapMatrix, Matrix.smul_apply, Ring.inverse_eq_inv]

theorem norm_swapPlane (v : Plane) : ‖swapPlane v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [swapPlane, Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  ring

theorem inner_swapPlane (v w : Plane) : inner ℝ (swapPlane v) (swapPlane w) = inner ℝ v w := by
  simp only [swapPlane, PiLp.inner_apply, Fin.sum_univ_two]
  simp
  ring

theorem swapPlane_involutive (v : Plane) : swapPlane (swapPlane v) = v := by
  ext i
  fin_cases i <;> simp [swapPlane]

def swapFrame (F : Frame) : Frame := {F with D := F.D * swapMatrix}

theorem swapFrame_q (F : Frame) : (swapFrame F).q = F.q := rfl

theorem swapFrame_det (F : Frame) : (swapFrame F).D.det = -F.D.det := by
  rw [swapFrame, Matrix.det_mul, swapMatrix_det]
  ring

theorem swapFrame_inverse (F : Frame) : (swapFrame F).D⁻¹ = swapMatrix * F.D⁻¹ := by
  rw [swapFrame, Matrix.mul_inv_rev, swapMatrix_inv]

theorem swapFrame_nativeVelocity (F : Frame) (l : Line) :
    CoarsePlaneAssignments.nativeVelocity (swapFrame F) l =
      swapPlane (CoarsePlaneAssignments.nativeVelocity F l) := by
  ext i
  fin_cases i <;>
    simp only [CoarsePlaneAssignments.nativeVelocity, Frame.normTraj, Frame.normCoeff,
      swapFrame] <;>
    rw [Matrix.mul_inv_rev, swapMatrix_inv] <;>
    simp [swapPlane, swapMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem swapFrame_nativeBase (F : Frame) (l : Line) (τ : ℝ) :
    TrajectoryPlaneTemplates.nativeBase (swapFrame F) l τ =
      ![TrajectoryPlaneTemplates.nativeBase F l τ 0,
        TrajectoryPlaneTemplates.nativeBase F l τ 2,
        TrajectoryPlaneTemplates.nativeBase F l τ 1] := by
  funext i
  fin_cases i <;>
    simp only [TrajectoryPlaneTemplates.nativeBase, point, Frame.normTraj, Frame.normCoeff,
      swapFrame] <;>
    try rw [Matrix.mul_inv_rev, swapMatrix_inv]
  all_goals simp [swapMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private theorem inner_coordinates (v n : Plane) : inner ℝ v n = v 0 * n 0 + v 1 * n 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- In the coordinate gauge whose vertical normal is largest, an actual
unit-normal strip is a graph strip with bounded slope and twice the width. -/
theorem graph_strip_of_larger_second_normal (n : Plane) (hn : ‖n‖ = 1)
    (hlarge : |n 0| ≤ |n 1|) (c δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ a b : ℝ, |a| ≤ 1 ∧ ∀ v ∈ affineStrip n c δ, |v 1 - a * v 0 - b| ≤ 2 * δ := by
  have hsq : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have hh := EuclideanSpace.real_norm_sq_eq n
    simpa only [hn, one_pow, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hh.symm
  have hn1 : (1 / 2 : ℝ) ≤ |n 1| := by
    nlinarith [sq_abs (n 0), sq_abs (n 1), abs_nonneg (n 0), abs_nonneg (n 1)]
  have hn1pos : 0 < |n 1| := by linarith
  have hn1ne : n 1 ≠ 0 := abs_pos.mp hn1pos
  refine ⟨-n 0 / n 1, c / n 1, ?_, ?_⟩
  · rw [abs_div, abs_neg]
    exact (div_le_one hn1pos).mpr hlarge
  · intro v hv
    have he : v 1 - (-n 0 / n 1) * v 0 - c / n 1 = (inner ℝ v n - c) / n 1 := by
      rw [inner_coordinates]
      field_simp
      ring
    rw [he, abs_div]
    apply (div_le_iff₀ hn1pos).mpr
    exact (hv : |inner ℝ v n - c| ≤ δ).trans (by nlinarith)

/-- Two fixed coordinate gauges handle EVERY original velocity strip.
The gauge choice has only two values and costs no polynomial degree. -/
theorem exists_graph_strip_gauge (n : Plane) (hn : ‖n‖ = 1) (c δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ (flip : Bool) (a b : ℝ), |a| ≤ 1 ∧
      ∀ v ∈ affineStrip n c δ,
        |(if flip then swapPlane v else v) 1 -
          a * (if flip then swapPlane v else v) 0 - b| ≤ 2 * δ := by
  by_cases hlarge : |n 0| ≤ |n 1|
  · obtain ⟨a, b, ha, hv⟩ := graph_strip_of_larger_second_normal n hn hlarge c δ hδ
    exact ⟨false, a, b, ha, by simpa using hv⟩
  · have hlarge' : |swapPlane n 0| ≤ |swapPlane n 1| := by
      change |n 1| ≤ |n 0|
      exact (not_le.mp hlarge).le
    obtain ⟨a, b, ha, hv⟩ := graph_strip_of_larger_second_normal (swapPlane n)
      (by rw [norm_swapPlane, hn]) hlarge' c δ hδ
    refine ⟨true, a, b, ha, ?_⟩
    intro v hv0
    apply hv (swapPlane v)
    change |inner ℝ (swapPlane v) (swapPlane n) - c| ≤ δ
    rw [inner_swapPlane]
    exact hv0

end

end Submission.Lib.K4PotentialStripAtlas.CoordinateGauges
