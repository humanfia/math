import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.cauchy_psd`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.cauchy_psd`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/cauchy_psd/`
belong to this obligation.
-/

namespace Submission.Obl.cauchy_psd

open MeasureTheory

/-- The Gaussian-integral representation of `1 / √r` for `r > 0`. -/
lemma one_div_sqrt_eq (r : ℝ) (hr : 0 < r) :
    1 / Real.sqrt r = (2 / Real.sqrt Real.pi) *
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x ^ 2)) := by
  have hg : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x ^ 2)) =
      Real.sqrt (Real.pi / r) / 2 := by
    simpa only [neg_mul] using integral_gaussian_Ioi r
  rw [hg, Real.sqrt_div Real.pi_pos.le r]
  have hsq : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hsqπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-- The quadratic form of the Cauchy kernel written as an integral of a square. -/
lemma key_identity (n : ℕ) (s : Finset (Fin n)) (u c : Fin n → ℝ)
    (hu : ∀ i ∈ s, 0 < u i) :
    ∫ x in Set.Ioi (0 : ℝ), (∑ i ∈ s, c i * Real.exp (-(u i * x ^ 2))) ^ 2
      = (∑ i ∈ s, ∑ j ∈ s, c i * c j / Real.sqrt (u i + u j)) *
        (Real.sqrt Real.pi / 2) := by
  have hterm (i j : Fin n) (hi : i ∈ s) (hj : j ∈ s) :
      ∫ x in Set.Ioi (0 : ℝ),
          (c i * Real.exp (-(u i * x ^ 2))) * (c j * Real.exp (-(u j * x ^ 2)))
        = (c i * c j / Real.sqrt (u i + u j)) * (Real.sqrt Real.pi / 2) := by
    have hr : 0 < u i + u j := add_pos (hu i hi) (hu j hj)
    have hg : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-((u i + u j) * x ^ 2)) =
        Real.sqrt (Real.pi / (u i + u j)) / 2 := by
      simpa only [neg_mul] using integral_gaussian_Ioi (u i + u j)
    calc ∫ x in Set.Ioi (0 : ℝ),
            (c i * Real.exp (-(u i * x ^ 2))) * (c j * Real.exp (-(u j * x ^ 2)))
        = ∫ x in Set.Ioi (0 : ℝ),
            c i * c j * Real.exp (-((u i + u j) * x ^ 2)) := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
          have h : -(u i * x ^ 2) + -(u j * x ^ 2) = -((u i + u j) * x ^ 2) := by ring
          rw [← h, Real.exp_add]
          ring
      _ = c i * c j *
            ∫ x in Set.Ioi (0 : ℝ), Real.exp (-((u i + u j) * x ^ 2)) := by
          rw [integral_const_mul]
      _ = c i * c j * (Real.sqrt (Real.pi / (u i + u j)) / 2) := by rw [hg]
      _ = (c i * c j / Real.sqrt (u i + u j)) * (Real.sqrt Real.pi / 2) := by
          rw [Real.sqrt_div Real.pi_pos.le (u i + u j)]
          have hsq : Real.sqrt (u i + u j) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
          have hsqπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          field_simp
  have hint (i j : Fin n) (hi : i ∈ s) (hj : j ∈ s) :
      IntegrableOn
        (fun x : ℝ => (c i * Real.exp (-(u i * x ^ 2))) * (c j * Real.exp (-(u j * x ^ 2))))
        (Set.Ioi 0) := by
    have hr : 0 < u i + u j := add_pos (hu i hi) (hu j hj)
    have hbase : IntegrableOn (fun x : ℝ => Real.exp (-((u i + u j) * x ^ 2)))
        (Set.Ioi 0) := by
      simpa only [neg_mul] using (integrable_exp_neg_mul_sq hr).integrableOn
    have hmul : IntegrableOn
        (fun x : ℝ => c i * c j * Real.exp (-((u i + u j) * x ^ 2))) (Set.Ioi 0) :=
      hbase.const_mul (c i * c j)
    refine hmul.congr ?_
    filter_upwards with x
    have h : -(u i * x ^ 2) + -(u j * x ^ 2) = -((u i + u j) * x ^ 2) := by ring
    rw [← h, Real.exp_add]
    ring
  calc ∫ x in Set.Ioi (0 : ℝ), (∑ i ∈ s, c i * Real.exp (-(u i * x ^ 2))) ^ 2
      = ∫ x in Set.Ioi (0 : ℝ), ∑ i ∈ s, ∑ j ∈ s,
          (c i * Real.exp (-(u i * x ^ 2))) * (c j * Real.exp (-(u j * x ^ 2))) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
        rw [sq, Finset.sum_mul_sum]
    _ = ∑ i ∈ s, ∫ x in Set.Ioi (0 : ℝ), ∑ j ∈ s,
          (c i * Real.exp (-(u i * x ^ 2))) * (c j * Real.exp (-(u j * x ^ 2))) := by
        rw [integral_finsetSum]
        intro i hi
        exact integrable_finsetSum s (fun j hj => hint i j hi hj)
    _ = ∑ i ∈ s, ∑ j ∈ s, ∫ x in Set.Ioi (0 : ℝ),
          (c i * Real.exp (-(u i * x ^ 2))) * (c j * Real.exp (-(u j * x ^ 2))) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [integral_finsetSum]
        intro j hj
        exact hint i j hi hj
    _ = ∑ i ∈ s, ∑ j ∈ s,
          (c i * c j / Real.sqrt (u i + u j)) * (Real.sqrt Real.pi / 2) := by
        refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
        exact hterm i j hi hj
    _ = (∑ i ∈ s, ∑ j ∈ s, c i * c j / Real.sqrt (u i + u j)) *
          (Real.sqrt Real.pi / 2) := by
        simp_rw [Finset.sum_mul]

end Submission.Obl.cauchy_psd

open MeasureTheory

theorem Submission.cauchy_psd : ∀ (n : ℕ) (s : Finset (Fin n)) (u c : Fin n → ℝ), (∀ i ∈ s, 0 < u i) → 0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j / Real.sqrt (u i + u j) := by
  intro n s u c hu
  have hI : 0 ≤ ∫ x in Set.Ioi (0 : ℝ),
      (∑ i ∈ s, c i * Real.exp (-(u i * x ^ 2))) ^ 2 := by
    refine setIntegral_nonneg measurableSet_Ioi (fun x _ => ?_)
    exact sq_nonneg _
  rw [Submission.Obl.cauchy_psd.key_identity n s u c hu] at hI
  have hc : 0 < Real.sqrt Real.pi / 2 := by positivity
  exact nonneg_of_mul_nonneg_left hI hc
