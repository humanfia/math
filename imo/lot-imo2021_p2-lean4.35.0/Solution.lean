import ChallengeDeps
import Submission

open Imo2021P2

theorem imo2021_p2 (n : ℕ) (x : Fin n → ℝ) :
    ∑ i, ∑ j, √|x i - x j| ≤ ∑ i, ∑ j, √|x i + x j| := by
  exact Submission.imo2021_p2 n x
