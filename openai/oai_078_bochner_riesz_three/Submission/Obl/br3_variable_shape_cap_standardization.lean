import Mathlib
import ChallengeDeps
import Submission.Obl.br3_variable_shape_cap_standardization.VariableShape

/-!
# `Submission.br3_variable_shape_cap_standardization`

The fixed-shape cap-transport estimate implies the estimate with arbitrary column
shapes. The proof is `variableShape_of_fixedShape` in `VariableShape.lean`: bin the
column shapes, split the table along the bin tag, and apply the fixed-shape estimate
to each component.
-/

theorem Submission.br3_variable_shape_cap_standardization : (∀ γ κ K τ D : ℝ, 0 < γ → γ < 1 → 0 < κ → 0 < τ → τ ≤ K → 1 ≤ D → ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 → ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ b a : ℝ, 0 ≤ b → b ≤ a → a + t ≤ L → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ D ∧ ‖A₀ i‖ ≤ D) → (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ e ^ b ∧ |((V i - z j) * r j).im| ≤ e ^ a ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ e ^ (b + t) ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ e ^ (a + t)) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ L → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ e ^ B ∧ |((V i - Z) * R).im| ≤ e ^ A ∧ |((A₀ i - W) * R).re| ≤ e ^ B ∧ |((A₀ i - W) * R).im| ≤ e ^ A), μ i ≤ e ^ ((1 + γ) * B + (1 - γ) * A - h)) → ((1 + γ) * b + (1 - γ) * a) - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / e) ≤ h + γ * t + κ) → (∀ γ κ K τ D : ℝ, 0 < γ → γ < 1 → 0 < κ → 0 < τ → τ ≤ K → 1 ≤ D → ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 → ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (b a c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ D ∧ ‖A₀ i‖ ≤ D) → (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧ c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ e ^ b j ∧ |((V i - z j) * r j).im| ≤ e ^ a j ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ e ^ (b j + t) ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ e ^ (a j + t)) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ L → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ e ^ B ∧ |((V i - Z) * R).im| ≤ e ^ A ∧ |((A₀ i - W) * R).re| ≤ e ^ B ∧ |((A₀ i - W) * R).im| ≤ e ^ A), μ i ≤ e ^ ((1 + γ) * B + (1 - γ) * A - h)) → (∑ j, ν j * ((1 + γ) * b j + (1 - γ) * a j)) - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / e) ≤ h + γ * t + κ) :=
  Submission.Obl.br3_variable_shape_cap_standardization.variableShape_of_fixedShape
