import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_newman_small_prime_orbits.HigherDimension
import Submission.Obl.hs304_newman_small_prime_orbits.OneDimension
set_option linter.unusedVariables false

/-!
# `Submission.hs304_newman_small_prime_orbits`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_newman_small_prime_orbits`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_newman_small_prime_orbits/`
belong to this obligation.
-/

theorem Submission.hs304_newman_small_prime_orbits : ∀ (n : ℕ), 1 ≤ n → ∃ ε : ℝ, 0 < ε ∧ ∀ (A : Set (EuclideanSpace ℝ (Fin n))), IsOpen A → Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ A → ∀ (g : ↥A ≃ₜ ↥A) (q : ℕ), Nat.Prime q → Nat.iterate (g : ↥A → ↥A) q = id → (∀ (x : ↥A), (x : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → ∀ i : ℕ, dist ((Nat.iterate (g : ↥A → ↥A) i x : ↥A) : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) < ε) → ∃ U : Set ↥A, IsOpen U ∧ Set.Nonempty U ∧ ∀ x ∈ U, g x = x := by
  intro n hn
  by_cases h : n = 1
  · subst n
    exact Submission.Obl.hs304_newman_small_prime_orbits.small_prime_orbits_one
  · exact Submission.Obl.hs304_newman_small_prime_orbits.small_prime_orbits_ge_two n (by omega)
