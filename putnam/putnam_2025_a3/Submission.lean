import ChallengeDeps
import Submission.Helpers

open Finset Function

namespace Submission

theorem putnam_2025_a3 (n : ℕ) (hn : 1 ≤ n) :
    ((fun _ => False) : ℕ → Prop ) n ↔ AliceHasWinningStrategy n := by
  constructor
  · intro h
    exact (h : False).elim
  · intro h
    exact absurd h (Submission.Helpers.alice_loses n)

end Submission
