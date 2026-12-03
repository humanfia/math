import Mathlib

-- Adapted from the same LOT tree: obligation o185 (`br3_regular_small_sum_tree_inverse`),
-- session x0675, branch x0675, commit 6dbba09, file `Submission/Obl/br3_regular_small_sum_tree_inverse/ProductMoments.lean`
-- (that session's own original code). Only the namespace and imports were renamed.

namespace Submission.Obl.br3_regular_iterated_sumset_saturation

open Finset

/-- The product of finite probability rows is a probability. -/
theorem product_probability_mass {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    (p : I → Ω → ℝ) (hp : ∀ i, ∑ a, p i a = 1) :
    ∑ w : I → Ω, ∏ i, p i (w i) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp only [hp, prod_const_one]

/-- Expectation of a sum of coordinates under a finite product probability. -/
theorem product_probability_mean {Ω : Type*} [Fintype Ω] (t : ℕ)
    (p x : Fin t → Ω → ℝ) (hp : ∀ i, ∑ a, p i a = 1) :
    (∑ w : Fin t → Ω, (∏ i, p i (w i)) * ∑ i, x i (w i)) =
      ∑ i, ∑ a, p i a * x i a := by
  classical
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Ω)).sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    have hmass := product_probability_mass (fun i : Fin t => p i.succ) (fun i => hp i.succ)
    have hmean := ih (fun i => p i.succ) (fun i => x i.succ) (fun i => hp i.succ)
    calc
      _ = ∑ a, (p 0 a * x 0 a * (∑ w : Fin t → Ω, ∏ i, p i.succ (w i)) +
          p 0 a * (∑ w : Fin t → Ω, (∏ i, p i.succ (w i)) * ∑ i, x i.succ (w i))) := by
        apply sum_congr rfl
        intro a _
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro w _
        ring
      _ = _ := by
        rw [hmass, hmean]
        simp only [mul_one, sum_add_distrib, ← sum_mul, hp 0, one_mul]

/-- Variances add for centered coordinates under a finite product probability. -/
theorem product_probability_centered_second {Ω : Type*} [Fintype Ω] (t : ℕ)
    (p x : Fin t → Ω → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (hx : ∀ i, ∑ a, p i a * x i a = 0) :
    (∑ w : Fin t → Ω, (∏ i, p i (w i)) * (∑ i, x i (w i)) ^ 2) =
      ∑ i, ∑ a, p i a * (x i a) ^ 2 := by
  classical
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Ω)).sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    have hmass := product_probability_mass (fun i : Fin t => p i.succ) (fun i => hp i.succ)
    have hmean : (∑ w : Fin t → Ω, (∏ i, p i.succ (w i)) * ∑ i, x i.succ (w i)) = 0 := by
      rw [product_probability_mean _ _ _ (fun i => hp i.succ)]
      simp only [hx, sum_const_zero]
    have hsecond := ih (fun i => p i.succ) (fun i => x i.succ)
      (fun i => hp i.succ) (fun i => hx i.succ)
    calc
      _ = ∑ a, (p 0 a * (x 0 a) ^ 2 * (∑ w : Fin t → Ω, ∏ i, p i.succ (w i)) +
          (2 * (p 0 a * x 0 a)) *
            (∑ w : Fin t → Ω, (∏ i, p i.succ (w i)) * ∑ i, x i.succ (w i)) +
          p 0 a * (∑ w : Fin t → Ω, (∏ i, p i.succ (w i)) * (∑ i, x i.succ (w i)) ^ 2)) := by
        apply sum_congr rfl
        intro a _
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro w _
        ring
      _ = _ := by
        rw [hmass, hmean, hsecond]
        simp only [mul_one, mul_zero, add_zero, sum_add_distrib, ← sum_mul, hp 0, one_mul]

/-- The ordinary variance of a sum is the sum of the coordinate variances. -/
theorem product_probability_variance {Ω : Type*} [Fintype Ω] (t : ℕ)
    (p x : Fin t → Ω → ℝ) (hp : ∀ i, ∑ a, p i a = 1) :
    (∑ w : Fin t → Ω, (∏ i, p i (w i)) *
      ((∑ i, x i (w i)) - ∑ v : Fin t → Ω, (∏ i, p i (v i)) * ∑ i, x i (v i)) ^ 2) =
      ∑ i, ∑ a, p i a * (x i a - ∑ b, p i b * x i b) ^ 2 := by
  have hzero (i : Fin t) : ∑ a, p i a * (x i a - ∑ b, p i b * x i b) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp, one_mul, sub_self]
  have h := product_probability_centered_second t p
    (fun i a => x i a - ∑ b, p i b * x i b) hp hzero
  rw [product_probability_mean t p x hp]
  simpa only [sum_sub_distrib] using h

end Submission.Obl.br3_regular_iterated_sumset_saturation
