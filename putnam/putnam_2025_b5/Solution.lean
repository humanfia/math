import ChallengeDeps
import Submission

open Finset BigOperators

theorem putnam_2025_b5
    (p : ℕ)
    (hp_prime : p.Prime)
    (hp_gt : 3 < p) :
    (p : ℚ) / 4 - 1 < descentCount p := by
  exact Submission.putnam_2025_b5 p hp_prime hp_gt
