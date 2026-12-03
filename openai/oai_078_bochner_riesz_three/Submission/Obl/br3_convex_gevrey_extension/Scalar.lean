import Mathlib
import Submission.Obl.br3_unit_shell_of_oscillatory.PhaseExtension
noncomputable section
namespace Submission.Obl.br3_convex_gevrey_extension
open Set Filter
open scoped Topology ContDiff
open Submission.Obl.br3_unit_shell_of_oscillatory

lemma inverseRoot_deriv {u : ℝ} (hu : -1 < u) :
    deriv inverseRoot u = - inverseRoot u / (2 * (1 + u)) := by
  have hpos : 0 < 1 + u := by linarith
  have hd : HasDerivAt inverseRoot
      ((-(1 / 2 : ℝ)) * (1 + u) ^ (-(1 / 2 : ℝ) - 1)) u := by
    change HasDerivAt (fun t : ℝ => (1 + t) ^ (-(1/2 : ℝ))) _ u
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).comp u
        ((hasDerivAt_id u).const_add 1)
  rw [hd.deriv, Real.rpow_sub hpos, Real.rpow_one]
  unfold inverseRoot
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma slope_deriv_formula (R : ℝ) {u : ℝ} (hu : -1 < u) :
    deriv (radialSlope R) u =
      ((1 - radialTransition R u) * (- inverseRoot u / (2 * (1 + u))) +
        deriv (radialTransition R) u * (1 - inverseRoot u)) / 2 := by
  have ht := ((radialTransition_contDiff R).differentiable (by simp) u).hasDerivAt
  have hi : HasDerivAt inverseRoot (- inverseRoot u / (2 * (1 + u))) u := by
    rw [← inverseRoot_deriv hu]
    exact ((inverseRoot_contDiffOn u hu).contDiffAt (Ioi_mem_nhds hu)).differentiableAt (by simp) |>.hasDerivAt
  have hd := ((((hasDerivAt_const u 1).sub ht).mul hi).add ht).div_const 2
  convert! hd.deriv using 1
  dsimp [radialSlope] at *
  ring

lemma radial_eigenvalue_formula (R : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    2 * radialSlope R u + 4 * u * deriv (radialSlope R) u =
      (1 - radialTransition R u) * inverseRoot u / (1 + u) + radialTransition R u +
        2 * u * deriv (radialTransition R) u * (1 - inverseRoot u) := by
  rw [slope_deriv_formula R (by linarith)]
  unfold radialSlope
  field_simp
  ring

lemma radial_eigenvalue_pos (R : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 < 2 * radialSlope R u + 4 * u * deriv (radialSlope R) u := by
  rw [radial_eigenvalue_formula R hu]
  have ht := radialTransition_mem_Icc R u
  have hi := inverseRoot_pos (show -1 < u by linarith)
  have hnonneg : 0 ≤ 2 * u * deriv (radialTransition R) u * (1 - inverseRoot u) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu)
      (radialTransition_deriv_nonneg R u)) (sub_nonneg.mpr (inverseRoot_le_one hu))
  have hbase : 0 < (1 - radialTransition R u) * inverseRoot u / (1 + u) +
      radialTransition R u := by
    by_cases ht1 : radialTransition R u = 1
    · simp [ht1]
    · exact add_pos_of_pos_of_nonneg
        (div_pos (mul_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)) hi) (by linarith)) ht.1
  linarith

end Submission.Obl.br3_convex_gevrey_extension
