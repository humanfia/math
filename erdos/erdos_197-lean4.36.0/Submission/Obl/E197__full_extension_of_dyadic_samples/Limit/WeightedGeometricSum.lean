module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/WeightedGeometricSum.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open Finset
open scoped BigOperators

private theorem one_sub_mul_sum_range_mul_pow (weight : ℕ → ℂ) (ratio : ℂ) (count : ℕ) :
    (1 - ratio) * (∑ index ∈ range count, weight index * ratio ^ index) =
      weight 0 - weight count * ratio ^ count +
        ∑ index ∈ range count, (weight (index + 1) - weight index) * ratio ^ (index + 1) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem norm_one_sub_mul_norm_sum_range_mul_pow_le (weight : ℕ → ℂ)
    {ratio : ℂ} (hratio : ‖ratio‖ = 1) (count : ℕ) :
    ‖1 - ratio‖ * ‖∑ index ∈ range count, weight index * ratio ^ index‖ ≤
      ‖weight 0‖ + ‖weight count‖ + ∑ index ∈ range count, ‖weight (index + 1) - weight index‖ := by
  rw [← norm_mul, one_sub_mul_sum_range_mul_pow]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [norm_mul, norm_pow, hratio, one_pow, mul_one] using
      (norm_sub_le (weight 0) (weight count * ratio ^ count))
  · simpa only [norm_mul, norm_pow, hratio, one_pow, mul_one] using
      (norm_sum_le (range count) (fun index ↦ (weight (index + 1) - weight index) *
        ratio ^ (index + 1)))

namespace AddCircle

open _root_.AddCircle

theorem exists_coe_eq_and_abs_eq_norm (phase : AddCircle (1 : ℝ)) :
    ∃ representative : ℝ, (representative : AddCircle (1 : ℝ)) = phase ∧
      |representative| = ‖phase‖ := by
  induction phase using QuotientAddGroup.induction_on with
  | _ value =>
    refine ⟨value - round value, ?_, ?_⟩
    · rw [AddCircle.coe_sub, ← mul_one ((round value : ℤ) : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul, coe_period,
        zsmul_zero, sub_zero]
    · simp only [norm_eq, inv_one, one_mul, mul_one]

theorem four_mul_norm_le_norm_one_sub_toCircle (phase : AddCircle (1 : ℝ)) :
    4 * ‖phase‖ ≤ ‖1 - (phase.toCircle : ℂ)‖ := by
  obtain ⟨representative, hrep, habs⟩ := exists_coe_eq_and_abs_eq_norm phase
  have hangle : |Real.pi * representative| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, habs]
    have hhalf : ‖phase‖ ≤ 1 / 2 := by
      simpa only [abs_one] using norm_le_half_period 1 (x := phase) one_ne_zero
    nlinarith [mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le]
  have hsin := Real.mul_abs_le_abs_sin hangle
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero, habs] at hsin
  rw [← habs, ← hrep, toCircle_apply_mk, Circle.coe_exp, norm_sub_rev, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num :
      (0 : ℝ) < 2), habs]
  have harg : 2 * Real.pi / 1 * representative / 2 = Real.pi * representative := by ring
  rw [harg]
  linarith

end AddCircle

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
