import ChallengeDeps
import Submission.Helpers

open Real

namespace Submission

theorem putnam_2025_b6 :
    IsGreatest
      {r : ℝ | ∃ g : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < g n) ∧
        ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ)}
      ((1 / 4) : ℝ ) := by
  constructor
  · -- `1/4` is attained, by `g n = n ^ 2`
    refine ⟨fun n => n ^ 2, ?_, ?_⟩
    · intro n hn
      positivity
    · intro n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      show (((n ^ 2 : ℕ) ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤
        (((n + 1) ^ 2 : ℕ) : ℝ) - ((n ^ 2 : ℕ) : ℝ)
      have h2 : (((n ^ 2 : ℕ) ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) := by
        have h1 : (((n ^ 2 : ℕ) ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 4 := by
          push_cast
          ring
        rw [h1, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (le_of_lt hn0),
          show (((4 : ℕ) : ℝ) * (1 / 4)) = 1 by norm_num, Real.rpow_one]
      have h3 : (((n + 1) ^ 2 : ℕ) : ℝ) - ((n ^ 2 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by
        push_cast
        ring
      rw [h2, h3]
      linarith
  · -- no `r > 1/4` is attained
    intro r hr
    by_contra hc
    push_neg at hc
    obtain ⟨g, hpos, hineq⟩ := hr
    exact Submission.Helpers.upper_bound r hc g hpos hineq

end Submission
