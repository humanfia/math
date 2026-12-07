import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.root_parabolic_basin_boettcher
import Submission.Obl.root_characteristic_loop_common_access
import Submission.Obl.root_essential_loop_component_classification
import Submission.Obl.root_repelling_loop_nonzero_height_band.ComponentReduction

open Submission.Obl.root_repelling_loop_nonzero_height_band

set_option linter.unusedVariables false

theorem Submission.root_repelling_loop_nonzero_height_band : ∀ (c z : ℂ) (Ψ : ℂ → ℂ) (R : ℝ) (σ : C(unitInterval, ℂ)), (Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z ∧ (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) ∧ deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 ∧ deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z)) → ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (w)‖ ≤ M} \ {z}) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) → (σ 1 = σ 0 + 1 ∧ (∀ s : unitInterval, (σ s).re < -R - 2 ∧ ¬ (∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n (Ψ (σ s))‖ ≤ M)) ∧ (∀ (s t : unitInterval) (k : ℤ), σ s = σ t + (k : ℂ) → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧ (∀ (s t : unitInterval) (k : ℤ), σ s ≠ starRingEnd ℂ (σ t) + 1 / 2 + (k : ℂ))) → ∀ t : ℝ, t ≠ 0 → |t| ≤ |(σ 0).im| → ∃ ζ : ℂ, ζ.re < -R ∧ ζ.im = t ∧ ¬ (∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n (Ψ ζ)‖ ≤ M) := by
  intro c z Ψ R σ hdata hroot hrep hσ t ht hbound
  obtain ⟨b, hb⟩ := Submission.root_parabolic_basin_boettcher c z hdata
  obtain ⟨γ, p, hγ, hpγ, hpτγ⟩ :=
    Submission.root_characteristic_loop_common_access c z Ψ R b hdata hroot hrep hb
  have hcomponents := Submission.root_essential_loop_component_classification
    c z Ψ R b σ γ hdata hroot hrep hb hσ hγ
  have hcommon :
      AccessibleFrom (pathComponentIn {ξ | TranslatedEscape c Ψ R ξ} (σ 0)) p ∧
      AccessibleFrom (pathComponentIn {ξ | TranslatedEscape c Ψ R ξ}
        (starRingEnd ℂ (σ 0) + 1 / 2)) p := by
    rcases hcomponents with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨h₁.symm ▸ hpγ, h₂.symm ▸ hpτγ⟩
    · exact ⟨h₁.symm ▸ hpτγ, h₂.symm ▸ hpγ⟩
  exact nonzero_height_band_of_common_component_access hrep.1 hrep.2.2.1
    (hσ.2.1 0).1 (hσ.2.1 0).2 hcommon.1 hcommon.2 hbound ht
