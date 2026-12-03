import Submission.Obl.br3_convex_gevrey_extension.Geometry
import Submission.Obl.br3_convex_gevrey_extension.Scalar

noncomputable section

namespace Submission.Obl.br3_convex_gevrey_extension

open Set Filter
open scoped Topology ContDiff
open Submission.Obl.br3_unit_shell_of_oscillatory

lemma slope_deriv_zero (R : ℝ) {u : ℝ} (hu : R ^ 2 + 2 < u) :
    deriv (radialSlope R) u = 0 := by
  have he : radialSlope R =ᶠ[𝓝 u] (fun _ => (1 / 2 : ℝ)) := by
    filter_upwards [lt_mem_nhds hu] with v hv
    exact radialSlope_eq_half hv.le
  rw [he.deriv_eq, deriv_const]

lemma uniform_eigenvalue_lower_bound (R : ℝ) : ∃ c : ℝ, 0 < c ∧
    ∀ u : ℝ, 0 ≤ u → c ≤ 2 * radialSlope R u ∧
      c ≤ 2 * radialSlope R u + 4 * u * deriv (radialSlope R) u := by
  have hs : Icc (0 : ℝ) (R ^ 2 + 3) ⊆ Ioi (-1 : ℝ) := by
    intro u hu
    change -1 < u
    linarith [hu.1]
  have hP := (radialSlope_continuousOn R).mono hs
  have hD := ((radialSlope_contDiffOn R).continuousOn_deriv_of_isOpen isOpen_Ioi
    (by simp)).mono hs
  have hc : ContinuousOn (fun u : ℝ => min (2 * radialSlope R u)
      (2 * radialSlope R u + 4 * u * deriv (radialSlope R) u)) (Icc 0 (R ^ 2 + 3)) :=
    (continuousOn_const.mul hP).inf
      ((continuousOn_const.mul hP).add
        ((continuousOn_const.mul continuousOn_id).mul hD))
  obtain ⟨c, hc0, hc⟩ := isCompact_Icc.exists_forall_le' hc (a := 0) (by
    intro u hu
    exact lt_min (by linarith [radialSlope_pos R hu.1]) (radial_eigenvalue_pos R hu.1))
  refine ⟨min c 1, lt_min hc0 zero_lt_one, fun u hu => ?_⟩
  by_cases hb : u ≤ R ^ 2 + 3
  · exact ⟨(min_le_left c 1).trans ((hc u ⟨hu, hb⟩).trans (min_le_left _ _)),
      (min_le_left c 1).trans ((hc u ⟨hu, hb⟩).trans (min_le_right _ _))⟩
  · have huT : R ^ 2 + 2 < u := by linarith
    simp only [radialSlope_eq_half huT.le, slope_deriv_zero R huT, mul_zero,
      add_zero]
    norm_num

lemma quadratic_lower_bound {a b c : ℝ} (q u : Plane)
    (ha : c ≤ a) (hb : c ≤ a + b * ‖q‖ ^ 2) :
    c * ‖u‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * (inner ℝ q u) ^ 2 := by
  by_cases hb0 : 0 ≤ b
  · have h₁ := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖u‖)
    have h₂ := mul_nonneg hb0 (sq_nonneg (inner ℝ q u))
    linarith
  · have hCS : (inner ℝ q u) ^ 2 ≤ ‖q‖ ^ 2 * ‖u‖ ^ 2 := by
      have hi := abs_real_inner_le_norm q u
      have hn : 0 ≤ ‖q‖ * ‖u‖ := mul_nonneg (norm_nonneg q) (norm_nonneg u)
      calc
        (inner ℝ q u) ^ 2 = |inner ℝ q u| ^ 2 := (sq_abs _).symm
        _ ≤ (‖q‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
        _ = _ := mul_pow _ _ _
    have h₁ := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖u‖)
    have h₂ := mul_le_mul_of_nonpos_left hCS (le_of_not_ge hb0)
    nlinarith

lemma field_coercive (R : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ q u : Plane,
    c * ‖u‖ ^ 2 ≤ inner ℝ (fderiv ℝ (field R) q u) u := by
  obtain ⟨c, hc, h⟩ := uniform_eigenvalue_lower_bound R
  refine ⟨c, hc, fun q u => ?_⟩
  rw [hessian_quadratic]
  obtain ⟨ht, hr⟩ := h (‖q‖ ^ 2) (sq_nonneg _)
  apply quadratic_lower_bound q u ht
  nlinarith only [hr]

end Submission.Obl.br3_convex_gevrey_extension
