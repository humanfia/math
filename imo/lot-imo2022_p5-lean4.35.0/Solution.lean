import ChallengeDeps
import Submission

open Imo2022P5

theorem imo2022_p5 (a b p : ℕ) (ha : 0 < a) (hb : 0 < b) (hp : p.Prime) :
    ⟨a,b,p⟩ ∈ solution_set ↔ a^p = Nat.factorial b + p := by
  exact Submission.imo2022_p5 a b p ha hb hp
