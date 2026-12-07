import ChallengeDeps
import Submission

open Finset

theorem putnam_2025_b3 :
    ((True) : Prop ) ↔
    ∀ S : Set ℕ,
      S.Nonempty →
      (∀ n ∈ S, 0 < n) →
      (∀ n ∈ S, ∀ d : ℕ, 0 < d → d ∣ (2025 ^ n - 15 ^ n) → d ∈ S) →
      S = {n : ℕ | 0 < n} := by
  exact Submission.putnam_2025_b3
