/-
Adapted from: here:o107
Written in this tree by x0353, commits b38e8db through 29b5a36.
-/
import Mathlib

/-! A first-order Taylor bound on an open convex domain, without a bound on the affine part. -/

namespace Submission.Lib.K4HorizontalCoercivity

open Set

theorem affine_remainder_le_of_hessian_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (hU : IsOpen U) (hc : Convex ℝ U) (f : E → ℝ)
    (hf : ContDiffOn ℝ 2 f U) (H : ℝ) (hH : 0 ≤ H)
    (hbound : ∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ H)
    (x y : E) (hx : x ∈ U) (hy : y ∈ U) :
    |f y - f x - fderiv ℝ f x (y - x)| ≤ H * ‖y - x‖ ^ 2 := by
  have hd : ∀ z ∈ U, DifferentiableAt ℝ f z := by
    intro z hz
    exact (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
  have hdd : ∀ z ∈ U, DifferentiableAt ℝ (fderiv ℝ f) z := by
    intro z hz
    exact ((hf.fderiv_of_isOpen hU (m := 1) (by norm_num)).contDiffAt
      (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hgradient (z : E) (hz : z ∈ U) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ H * ‖z - x‖ :=
    hc.norm_image_sub_le_of_norm_fderiv_le hdd hbound hx hz
  have hsU : segment ℝ x y ⊆ U := hc.segment_subset hx hy
  have hsbound : ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ H * ‖y - x‖ := by
    intro z hz
    exact (hgradient z (hsU hz)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hH)
  have hrem := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => hd z (hsU hz)) hsbound (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa only [Real.norm_eq_abs, pow_two, mul_assoc] using hrem

end Submission.Lib.K4HorizontalCoercivity
