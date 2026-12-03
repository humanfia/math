import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_newman_cyclic_rigidity.Rigidity
import Submission.Obl.hs304_newman_cyclic_rigidity.DimensionOne
set_option linter.unusedVariables false

/-!
# `Submission.hs304_newman_cyclic_rigidity`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_newman_cyclic_rigidity`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_newman_cyclic_rigidity/`
belong to this obligation.
-/

theorem Submission.hs304_newman_cyclic_rigidity : ∀ (n : ℕ), 1 ≤ n → ∀ (A : Set (EuclideanSpace ℝ (Fin n))), IsOpen A → ∀ (g : ↥A ≃ₜ ↥A) (q : ℕ), q.Prime → (g : ↥A → ↥A)^[q] = id → ∀ (f : ↥A → EuclideanSpace ℝ (Fin n)), Continuous f → (∀ x, f (g x) = f x) → ∀ (W : Set ↥A), IsOpen W → IsConnected W → IsCompact (closure W) → g '' W = W → ∀ (D : Set (EuclideanSpace ℝ (Fin n))), IsConnected D → Disjoint D (f '' frontier W) → ∀ (z : ↥A), z ∈ W → f z ∈ D → (∀ x ∈ W, f x = f z → x = z) → (∃ U : Set ↥A, IsOpen U ∧ z ∈ U ∧ U ⊆ W ∧ ∀ x ∈ U, f x = (x : EuclideanSpace ℝ (Fin n))) → ∀ y ∈ D, ∃ x ∈ W, g x = x ∧ f x = y := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => exact Submission.Obl.hs304_newman_cyclic_rigidity.cyclic_rigidity_one
    | succ k => exact Submission.Obl.hs304_newman_cyclic_rigidity.cyclic_rigidity k
