import Mathlib
import ChallengeDeps
import Submission.Lib.BR3RateModel
import Submission.Obl.br3_particle_predictable_angle_localization.Localization

set_option linter.unusedVariables false

open Submission.Lib.BR3RateModel
open Submission.Obl.br3_particle_predictable_angle_localization

/-!
Adapted from: here:o062
The predictable-angle comparison is obtained by anisotropic localization
with an absolute finite menu and exact conditioning-entropy cancellation.
-/

theorem Submission.br3_particle_predictable_angle_localization : ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ K : ℝ, 1 ≤ K → ∀ U : ℝ → ℝ → Prop, (∀ β E : ℝ, U β E ↔ ∀ κ : ℝ, 0 < κ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) → (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → ρ ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ 1 ∧ |((V i - z j) * r j).im| ≤ ρ ^ a ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ ρ ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ ρ ^ (a + 1)) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ 1 + a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧ |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h)) → (1 - γ) * a - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / ρ) ≤ h + β + κ) → ∀ b : ℝ, U b (K + 1) → ∀ κ E : ℝ, 0 < κ → 0 ≤ E → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) → (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → ρ ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ 1 ∧ |((V i - z j) * r j).im| ≤ ρ ^ a ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ ρ ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ ρ ^ (a + 1)) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ 1 + a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧ |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h)) → ∀ u : Fin n → ℂ, (∀ i, ‖u i‖ = 1) → (∀ i j, 0 < p i j → |(r j * star (u i)).im| ≤ 16 * ρ ^ (max (a - K) 0)) → (1 - γ) * a - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / ρ) ≤ h + b + κ := by
  intro γ hγ hγ1 K hK U hU b Hb κ E hκ hE
  have H : FiniteBound γ b (K + 1) :=
    (finiteBound_iff_expanded γ b (K + 1)).mpr ((hU b (K + 1)).mp Hb)
  obtain ⟨ρ₀, hρ₀, Hρ⟩ :=
    predictable_localization_of_finiteBound hγ.le (by linarith) H κ hκ
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hρsmall a ha haE n m p μ ν V A₀ c r z w h
    hp hprob hrow hcol hnorm htime hsep hcompat hcap u hu hangle
  let F : FiniteCapData γ ρ a :=
    ⟨n, m, p, μ, ν, V, A₀, c, r, z, w, h, hp, hprob, hrow, hcol,
      hnorm, htime, hsep, hcompat, hcap⟩
  have hh := Hρ ρ hρ hρsmall a ha F u hu hangle
  change (1 - γ) * a - logTransport p μ ν c / Real.log (1 / ρ) - h ≤ b + κ at hh
  change (1 - γ) * a - logTransport p μ ν c / Real.log (1 / ρ) ≤ h + b + κ
  linarith

