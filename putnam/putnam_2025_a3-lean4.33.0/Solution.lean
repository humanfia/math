import ChallengeDeps
import Submission

open Finset Function

theorem putnam_2025_a3 (n : ℕ) (hn : 1 ≤ n) :
    ((fun _ => False) : ℕ → Prop ) n ↔ AliceHasWinningStrategy n := by
  exact Submission.putnam_2025_a3 n hn
