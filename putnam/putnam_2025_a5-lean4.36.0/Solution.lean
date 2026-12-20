import ChallengeDeps
import Submission

open Finset

theorem putnam_2025_a5
    (n : ℕ)
    (hn : 1 ≤ n)
    (s : Fin n → ℤˣ) :
    (∀ t : Fin n → ℤˣ, f n t ≤ f n s) ↔ s ∈ ((fun n => {s | (∀ i : Fin n, s i = (-1) ^ (i.val + 1)) ∨ (∀ i : Fin n, s i = (-1) ^ i.val)}) : (n : ℕ) → Set (Fin n → ℤˣ) ) n := by
  exact Submission.putnam_2025_a5 n hn s
