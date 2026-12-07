/-
IMO 2026 Problem 6. Definitions from AxiomMath/IMO2026 `IMO2026/Q6/problem.lean` at c5a6a089 (MIT), unchanged, in a namespace; the statements are in `Challenge.lean`.
-/
import Mathlib


namespace IMO2026P6

/-- The predicate stating that `a : ℕ → ℕ` (0-indexed) is a sequence satisfying Definition 1:
each term exceeds `1`, and each subsequent term is the smallest integer strictly larger than the
previous one that shares a common factor with every earlier term. -/
def IsValidSeq (a : ℕ → ℕ) : Prop :=
  (∀ n, 1 < a n) ∧
  (∀ n, a n < a (n + 1) ∧
        (∀ i ≤ n, 1 < Nat.gcd (a (n + 1)) (a i)) ∧
        (∀ b, a n < b → b < a (n + 1) → ∃ i ≤ n, Nat.gcd b (a i) = 1))

end IMO2026P6
