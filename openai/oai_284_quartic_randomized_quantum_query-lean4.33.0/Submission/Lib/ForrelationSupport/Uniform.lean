/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Submission.Lib.ForrelationSupport.Definitions
import Submission.Lib.ForrelationSupport.Forrelation

namespace Submission.Lib.ForrelationSupport

theorem phi_eq_forrelation (k t : ℕ) (a : Input k t) :
    phi k t a = forrelation k t a := rfl

theorem promise_eq_forrelationPromise (k t : ℕ) (a : Input k t) :
    promise k t a = forrelationPromise k t a := rfl

theorem uniform_weight_nonneg (n : ℕ) (a : Fin n → Bool) : 0 ≤ uniform n a := by
  exact le_of_lt (div_pos (by norm_num) (pow_pos (by norm_num) _))

theorem uniform_expectation_eq_cubeMean (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    (∑ a, uniform n a * f a) = cubeMean f := by
  calc
    (∑ a, uniform n a * f a) = ∑ a, f a / (2 : ℝ) ^ n := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [uniform, div_mul_eq_mul_div, one_mul]
    _ = (∑ a, f a) / (2 : ℝ) ^ n := (Finset.sum_div _ _ _).symm
    _ = cubeMean f := by simp only [cubeMean, Fintype.card_fin]

theorem uniform_weight_sum (n : ℕ) : (∑ a, uniform n a) = 1 := by
  have h := uniform_expectation_eq_cubeMean n (fun _ => (1 : ℝ))
  simpa only [mul_one, cubeMean_const] using h

/-- The uniform law in the shared definitions has zero-promise mass tending to one. -/
theorem eventually_uniform_false (k : ℕ) :
    ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t →
      (99 : ℝ) / 100 ≤
        ∑ a : Input k t, if promise k t a = some false then
          uniform ((k + 2) * (4 ^ t)) a else 0 := by
  classical
  obtain ⟨t0, ht0⟩ := eventually_uniform_forrelation_false k
  refine ⟨t0, fun t ht => ?_⟩
  calc
    (99 : ℝ) / 100 ≤
        cubeMean (fun a => if forrelationPromise k t a = some false then (1 : ℝ) else 0) :=
      ht0 t ht
    _ = ∑ a : Input k t, if promise k t a = some false then
        uniform ((k + 2) * (4 ^ t)) a else 0 := by
      rw [← uniform_expectation_eq_cubeMean]
      simp only [promise_eq_forrelationPromise, mul_ite, mul_one, mul_zero]
      rfl

end Submission.Lib.ForrelationSupport
