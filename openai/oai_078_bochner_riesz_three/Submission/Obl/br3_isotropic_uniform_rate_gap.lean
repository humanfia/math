import Mathlib
import ChallengeDeps
import Submission.Obl.br3_isotropic_uniform_rate_gap.ZeroGap
set_option linter.unusedVariables false

/-!
# `Submission.br3_isotropic_uniform_rate_gap`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_isotropic_uniform_rate_gap`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_isotropic_uniform_rate_gap/`
belong to this obligation.
-/

theorem Submission.br3_isotropic_uniform_rate_gap : ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ U : ℝ → ℝ → Prop, (∀ β E : ℝ, U β E ↔ ∀ κ : ℝ, 0 < κ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) → (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → ρ ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ 1 ∧ |((V i - z j) * r j).im| ≤ ρ ^ a ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ ρ ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ ρ ^ (a + 1)) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ 1 + a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧ |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h)) → (1 - γ) * a - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / ρ) ≤ h + β + κ) → ∀ β : ℝ, γ < β → β ≤ 2 → (∀ E : ℝ, 0 ≤ E → U β E) → ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ U (β - δ) A := by
  intro γ hγ0 hγ1 U hU β hγβ hβ2 hUall
  have hiff : ∀ β' E : ℝ, U β' E ↔
      Submission.Obl.br3_isotropic_uniform_rate_gap.UniformRate γ β' E := by
    intro β' E
    rw [hU]
    unfold Submission.Obl.br3_isotropic_uniform_rate_gap.UniformRate
      Submission.Obl.br3_isotropic_uniform_rate_gap.Shape.UnitCase
      Submission.Obl.br3_fixed_shape_cap_standardization.UnitCase
    have e : ∀ h κ : ℝ, h + γ + (β' - γ + κ) = h + β' + κ := fun h κ => by ring
    simp only [e]
  have H : ∀ E : ℝ, 0 ≤ E → Submission.Obl.br3_isotropic_uniform_rate_gap.UniformRate γ β E :=
    fun E hE => (hiff β E).mp (hUall E hE)
  obtain ⟨δ, hδ, Hδ⟩ := Submission.Obl.br3_isotropic_uniform_rate_gap.zero_gap hγ0 hγ1 hγβ hβ2 H
  obtain ⟨A, δ', hA, hδ', HA⟩ :=
    Submission.Obl.br3_isotropic_uniform_rate_gap.small_aspect_gap_of_zero_gap hγ1 ⟨δ, hδ, Hδ⟩
  exact ⟨A, δ', hA, hδ', (hiff (β - δ') A).mpr HA⟩
