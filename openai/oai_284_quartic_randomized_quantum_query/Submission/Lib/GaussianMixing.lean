/-
Adapted from: here:o001
Original workspace proofs by session x0084 (previously x0018).
-/

import Submission.Lib.ForrelationSupport.GaussianProduct

namespace Submission.Lib.GaussianMixing

open MeasureTheory ProbabilityTheory
open Submission.Lib.ForrelationSupport

/-- Boundedness supplies integrability of every pair of centered CDF coordinates. -/
theorem integrable_gaussianCDF_pair {I : Type*} [Fintype I] (i j : I) :
    Integrable (fun x : I → ℝ => gaussianCDF (x i) * gaussianCDF (x j))
      (Measure.pi (fun _ : I => gaussianReal 0 1)) := by
  apply Integrable.of_bound
    (((measurable_gaussianCDF.comp (measurable_pi_apply i)).mul
      (measurable_gaussianCDF.comp (measurable_pi_apply j))).aestronglyMeasurable)
    (1 / 4)
  apply Filter.Eventually.of_forall
  intro x
  change ‖gaussianCDF (x i) * gaussianCDF (x j)‖ ≤ (1 / 4 : ℝ)
  rw [Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) :=
      mul_le_mul (abs_gaussianCDF_le_half _) (abs_gaussianCDF_le_half _)
        (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num

/-- Independence and centering kill every off-diagonal second moment. -/
theorem integral_gaussianCDF_pair {I : Type*} [Fintype I] [DecidableEq I] (i j : I) :
    (∫ x : I → ℝ, gaussianCDF (x i) * gaussianCDF (x j)
      ∂Measure.pi (fun _ : I => gaussianReal 0 1)) =
    if i = j then (∫ z, gaussianCDF z ^ 2 ∂gaussianReal 0 1) else 0 := by
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    simpa only [pow_two] using integral_comp_eval
      (μ := fun _ : I => gaussianReal 0 1) (i := i)
      (f := fun z : ℝ => gaussianCDF z * gaussianCDF z)
      (measurable_gaussianCDF.mul measurable_gaussianCDF).aestronglyMeasurable
  · simpa [hij, Finset.prod_insert, Finset.prod_singleton] using
      integral_prod_gaussianCDF ({i, j} : Finset I)

/-- The second moment of a weighted centered Gaussian-CDF sum is diagonal. -/
theorem integral_sq_sum_gaussianCDF {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℝ) :
    (∫ x : I → ℝ, (∑ i, a i * gaussianCDF (x i)) ^ 2
      ∂Measure.pi (fun _ : I => gaussianReal 0 1)) =
    (∫ z, gaussianCDF z ^ 2 ∂gaussianReal 0 1) * ∑ i, a i ^ 2 := by
  have hexp (x : I → ℝ) : (∑ i, a i * gaussianCDF (x i)) ^ 2 =
      ∑ i, ∑ j, (a i * a j) * (gaussianCDF (x i) * gaussianCDF (x j)) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (integrable_gaussianCDF_pair i j).const_mul (a i * a j)))]
  simp_rw [integral_finsetSum _
    (fun j _ => (integrable_gaussianCDF_pair _ j).const_mul (_ * a j)),
    integral_const_mul, integral_gaussianCDF_pair]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The bounded centered CDF has second moment at most one quarter. -/
theorem integral_sq_gaussianCDF_le :
    (∫ z, gaussianCDF z ^ 2 ∂gaussianReal 0 1) ≤ (1 / 4 : ℝ) := by
  have hi : Integrable (fun z => gaussianCDF z ^ 2) (gaussianReal 0 1) := by
    apply Integrable.of_bound (measurable_gaussianCDF.pow_const 2).aestronglyMeasurable (1 / 4)
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := mul_self_le_mul_self (abs_nonneg _) (abs_gaussianCDF_le_half z)
    nlinarith [sq_abs (gaussianCDF z)]
  calc
    _ ≤ ∫ _ : ℝ, (1 / 4 : ℝ) ∂gaussianReal 0 1 := by
      apply integral_mono hi (integrable_const _)
      intro z
      have h := mul_self_le_mul_self (abs_nonneg _) (abs_gaussianCDF_le_half z)
      nlinarith [sq_abs (gaussianCDF z)]
    _ = _ := by simp

/-- A weighted sum of independent centered CDF coordinates has dimension-free variance. -/
theorem integral_sq_sum_gaussianCDF_le {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℝ) :
    (∫ x : I → ℝ, (∑ i, a i * gaussianCDF (x i)) ^ 2
      ∂Measure.pi (fun _ : I => gaussianReal 0 1)) ≤ (∑ i, a i ^ 2) / 4 := by
  rw [integral_sq_sum_gaussianCDF]
  calc
    _ ≤ (1 / 4 : ℝ) * ∑ i, a i ^ 2 :=
      mul_le_mul_of_nonneg_right integral_sq_gaussianCDF_le
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    _ = _ := by ring

/-- A flat Walsh row spreads this second moment evenly over all output coordinates. -/
theorem integral_sq_walsh_sum_gaussianCDF_le (t : ℕ) (i : Fin (4 ^ t))
    (a : Fin (4 ^ t) → ℝ) :
    (∫ x : Fin (4 ^ t) → ℝ, (∑ j, walsh t i j * a j * gaussianCDF (x j)) ^ 2
      ∂Measure.pi (fun _ : Fin (4 ^ t) => gaussianReal 0 1)) ≤
    (∑ j, a j ^ 2) / (4 * (4 : ℝ) ^ t) := by
  calc
    _ ≤ (∑ j, (walsh t i j * a j) ^ 2) / 4 :=
      integral_sq_sum_gaussianCDF_le _
    _ = _ := by
      simp_rw [mul_pow, walsh_eq_kernel_div, div_pow, walshKernel_sq, square_two_pow,
        one_div_mul_eq_div]
      rw [← Finset.sum_div]
      ring

end Submission.Lib.GaussianMixing
