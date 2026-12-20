import ChallengeDeps
import Submission

open Real

theorem putnam_2025_a2 (a b : ℝ) :
  ((a, b) = ((1 / π, 4 / π ^ 2) : ℝ × ℝ )) ↔
  (IsGreatest {a' : ℝ | ∀ x ∈ Set.Icc 0 π, a' * x * (π - x) ≤ sin x} a ∧
   IsLeast {b' : ℝ | ∀ x ∈ Set.Icc 0 π, sin x ≤ b' * x * (π - x)} b) := by
  exact Submission.putnam_2025_a2 a b
