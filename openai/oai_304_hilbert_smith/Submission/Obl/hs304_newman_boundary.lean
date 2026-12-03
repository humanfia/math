import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_newman_boundary.Boundary

theorem Submission.hs304_newman_boundary : ∀ (n : ℕ), 1 ≤ n → ∀ (V : Set (EuclideanSpace ℝ (Fin n))), IsOpen V → IsConnected V → ∀ (h : ↥V ≃ₜ ↥V) (q : ℕ), 0 < q → (h : ↥V → ↥V)^[q] = id → (∃ U : Set ↥V, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, h x = x) → (∃ x : ↥V, h x ≠ x) → ∃ (A : Set (EuclideanSpace ℝ (Fin n))) (g : ↥A ≃ₜ ↥A) (f : ↥A → EuclideanSpace ℝ (Fin n)) (W : Set ↥A) (D : Set (EuclideanSpace ℝ (Fin n))) (z : ↥A) (y : EuclideanSpace ℝ (Fin n)), IsOpen A ∧ (g : ↥A → ↥A)^[q] = id ∧ Continuous f ∧ (∀ x, f (g x) = f x) ∧ IsOpen W ∧ IsConnected W ∧ IsCompact (closure W) ∧ g '' W = W ∧ IsConnected D ∧ Disjoint D (f '' frontier W) ∧ z ∈ W ∧ f z ∈ D ∧ (∀ x ∈ W, f x = f z → x = z) ∧ (∃ U : Set ↥A, IsOpen U ∧ z ∈ U ∧ U ⊆ W ∧ ∀ x ∈ U, f x = (x : EuclideanSpace ℝ (Fin n))) ∧ y ∈ D ∧ ¬ ∃ x ∈ W, g x = x ∧ f x = y := by
  intro n hn V hVo hVc h q hq hperiod hpatch hmoved
  exact Submission.Obl.hs304_newman_boundary.Boundary.boundary_setup
    V hVo hVc h q hq hperiod hpatch hmoved
