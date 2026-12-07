import ChallengeDeps
import Submission

open Imo2024P3
open scoped Finset

theorem imo2024_p3 {a : ℕ → ℕ} {N : ℕ} (h : Condition a N) :
    EventuallyPeriodic (fun i ↦ a (2 * i)) ∨ EventuallyPeriodic (fun i ↦ a (2 * i + 1)) := by
  exact Submission.imo2024_p3 h
