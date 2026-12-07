import ChallengeDeps
import Submission.Helpers
import Submission.Obl.infinite_support
import Submission.Obl.odd_prime_support_finite
import Submission.Obl.two_power_bound
import Submission.Obl.lower_bound

open Int

namespace Submission

theorem imo2025_p3 :
  IsLeast {c: ℝ | is_valid_c c} answer := by
  constructor
  · intro f hf n
    by_cases hbdd : ∃ B : ℕ, ∀ p : ℕ, p.Prime → (∃ a : ℕ+, p ∣ (f a : ℕ)) → p ≤ B
    · exact two_power_bound f hf
        (fun p hp hp2 hpa => odd_prime_support_finite f hf hbdd p hp hp2 hpa) n
    · have hinf : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ a : ℕ+, p ∣ (f a : ℕ) := by
        intro B
        by_contra h
        apply hbdd
        refine ⟨B, ?_⟩
        intro p hp hpa
        by_contra hBp
        exact h ⟨p, by omega, hp, hpa⟩
      have hfn : f n = n := infinite_support f hf hinf n
      rw [hfn]
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
      linarith
  · intro c hc
    obtain ⟨f, hf, n, hn⟩ := lower_bound
    have hle := hc f hf n
    rw [hn] at hle
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
    exact le_of_mul_le_mul_right hle hnpos

end Submission
