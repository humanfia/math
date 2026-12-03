import Mathlib
import ChallengeDeps
import Submission.Obl.br3_scalar_cap_partition.Positive
set_option linter.unusedVariables false

/-!
# `Submission.br3_scalar_cap_partition`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_scalar_cap_partition`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_scalar_cap_partition/`
belong to this obligation.
-/

theorem Submission.br3_scalar_cap_partition : ∀ δ W : ℝ, 0 < δ → 0 ≤ W → ∀ N : ℕ, 0 < N → ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 → ∀ n : ℕ, ∀ (μ : Fin n → ℝ) (h : ℝ) (R : Finset (Fin n) → ℝ → Prop), (∀ i, 0 ≤ μ i) → (∑ i, μ i) = 1 → (∀ S v, R S v → 0 ≤ v ∧ v ≤ W) → (∀ S T v, T ⊆ S → R S v → R T v) → (∃ a : Fin N → Finset (Fin n), (∀ j, R (a j) 0) ∧ ∀ i, ∃ j, i ∈ a j) → (∀ k : ℕ, ∀ (r : Fin n → Fin k → ℝ) (v : Fin k → ℝ), (∀ i j, 0 ≤ r i j) → (∀ i, ∑ j, r i j = μ i) → (∀ j, R (Finset.univ.filter (fun i => 0 < r i j)) (v j)) → (∑ i, ∑ j, r i j * (v j - Real.log (r i j / (μ i * ∑ a, r a j)) / Real.log (1 / e))) ≤ h) → ∃ k : ℕ, ∃ (d : Fin n → Fin k) (π H : Fin k → ℝ), (∀ l, 0 < π l) ∧ (∑ l, π l) = 1 ∧ (∀ l, π l = ∑ i, if d i = l then μ i else 0) ∧ (∀ l S v, R S v → (∑ i ∈ S, (if d i = l then μ i else 0) / π l) ≤ e ^ (v - H l)) ∧ (∑ l, π l * H l) ≤ h + δ := by
  exact Submission.Obl.br3_scalar_cap_partition.exists_positive_regular_partition
