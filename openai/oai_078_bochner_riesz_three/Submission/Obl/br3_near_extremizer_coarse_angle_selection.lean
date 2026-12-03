import Mathlib
import ChallengeDeps
import Submission.Obl.br3_near_extremizer_coarse_angle_selection.PairCore
set_option linter.unusedVariables false

/-!
# `Submission.br3_near_extremizer_coarse_angle_selection`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_near_extremizer_coarse_angle_selection`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_near_extremizer_coarse_angle_selection/`
belong to this obligation.
-/

theorem Submission.br3_near_extremizer_coarse_angle_selection : ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ K C : ℝ, 1 ≤ K ∧ 1 ≤ C ∧ ∀ U : ℝ → ℝ → Prop, (∀ β E : ℝ, U β E ↔ ∀ κ : ℝ, 0 < κ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) → (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → ρ ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ 1 ∧ |((V i - z j) * r j).im| ≤ ρ ^ a ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ ρ ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ ρ ^ (a + 1)) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ 1 + a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧ |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h)) → (1 - γ) * a - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / ρ) ≤ h + β + κ) → ∀ β : ℝ, 0 ≤ β → β ≤ 2 → (∀ E : ℝ, 0 ≤ E → U β E) → ∀ η E : ℝ, 0 < η → η ≤ 1 → 0 ≤ E → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) → (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → ρ ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ 1 ∧ |((V i - z j) * r j).im| ≤ ρ ^ a ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ ρ ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ ρ ^ (a + 1)) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ 1 + a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧ |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h)) → h + β - η < (1 - γ) * a - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / ρ) → ∃ (q : Fin n → Fin m → ℝ) (μ₁ : Fin n → ℝ) (ν₁ : Fin m → ℝ) (h₁ : ℝ) (u : Fin n → ℂ), (∀ i j, 0 ≤ q i j) ∧ (∑ i, ∑ j, q i j) = 1 ∧ (∀ i, μ₁ i = ∑ j, q i j) ∧ (∀ j, ν₁ j = ∑ i, q i j) ∧ (∀ i j, 0 < q i j → 0 < p i j) ∧ (∀ i, ‖u i‖ = 1) ∧ (∀ i j, 0 < q i j → |(r j * star (u i)).im| ≤ 16 * ρ ^ (max (a - K) 0)) ∧ (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ 1 + a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧ |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ₁ i ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h₁)) ∧ h₁ + β - C * η < (1 - γ) * a - (∑ i, ∑ j, q i j * (Real.log (q i j / (μ₁ i * ν₁ j)) + 2 * Real.log ((∑ k, if c k = c j then q i k else 0) / μ₁ i))) / Real.log (1 / ρ) := by
  intro γ hγ hγ1
  exact Submission.Obl.br3_near_extremizer_coarse_angle_selection.coarse_selection_of_pair_concentration
    (fun γ' hγ' hγ'1 => ⟨9 / γ', by rw [le_div_iff₀ hγ']; linarith,
      Submission.Obl.br3_near_extremizer_coarse_angle_selection.pair_concentration_core hγ' hγ'1⟩)
    γ hγ hγ1
