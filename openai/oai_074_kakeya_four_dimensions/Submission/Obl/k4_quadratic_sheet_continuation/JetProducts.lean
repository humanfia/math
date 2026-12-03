import Mathlib

namespace Submission.Obl.k4_quadratic_sheet_continuation

/-- A uniform jet bound for a product, using the binomial Leibniz formula. -/
theorem norm_iteratedDeriv_mul_le {f g : ℂ → ℂ} {x : ℂ} {n : ℕ}
    (hf : ContDiffAt ℂ n f x) (hg : ContDiffAt ℂ n g x)
    {V W : ℝ} (hV : 0 ≤ V) (_hW : 0 ≤ W)
    (hfj : ∀ j ≤ n, ‖iteratedDeriv j f x‖ ≤ V)
    (hgj : ∀ j ≤ n, ‖iteratedDeriv j g x‖ ≤ W) :
    ‖iteratedDeriv n (f * g) x‖ ≤ (2 : ℝ) ^ n * V * W := by
  rw [iteratedDeriv_mul hf hg]
  calc
    ‖∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * iteratedDeriv j f x * iteratedDeriv (n - j) g x‖ ≤
      ∑ j ∈ Finset.range (n + 1),
        ‖(n.choose j : ℂ) * iteratedDeriv j f x * iteratedDeriv (n - j) g x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (V * W) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hfj j (by have := Finset.mem_range.mp hj; omega))
          (hgj (n - j) (Nat.sub_le n j)) (norm_nonneg _) hV)
        (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ n * V * W := by
      rw [← Finset.sum_mul]
      have hsum : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)) = 2 ^ n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [hsum]
      ring

end Submission.Obl.k4_quadratic_sheet_continuation
