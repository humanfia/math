import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.transit_repelling_asymptotics.Main
set_option linter.unusedVariables false

/-!
# `Submission.transit_repelling_asymptotics`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.transit_repelling_asymptotics`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/transit_repelling_asymptotics/`
belong to this obligation.
-/

theorem Submission.transit_repelling_asymptotics : ∀ (c z : ℂ) (Ψ : ℂ → ℂ) (R : ℝ), Complex.im (c ^ 3) ≠ 0 → Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) → ∀ (q β : ℂ) (u ψo : ℂ → ℂ), q = deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z / 2 → β = 1 - deriv (deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10))) z / (6 * q ^ 2) → (∀ w : ℂ, u w = -1 / (q * (w - z))) → (∀ w : ℂ, ψo w = u w - β * Complex.log (-u w)) → ∃ Co : ℂ, ∀ ε H : ℝ, 0 < ε → 0 < H → ∃ X : ℝ, (∀ ξ : ℂ, ξ.re ≤ -X → |ξ.im| ≤ H → 1 + |(u (Ψ ξ)).im| < -(u (Ψ ξ)).re ∧ ‖ψo (Ψ ξ) - (ξ - Co)‖ < ε) ∧ ∀ v : ℂ, 1 + |(u v).im| < -(u v).re → (ψo v).re ≤ -X → |(ψo v).im| ≤ H → ∃ ξ : ℂ, ξ.re < -R ∧ Ψ ξ = v ∧ ‖ξ - (ψo v + Co)‖ < ε := by
  intro c z Ψ R h_im h_inj h_fix h_per h_d1 h_d2 h_tend hΨ q β u ψo hq hβ hu hψo
  obtain ⟨hΨd, hΨi, hΨeq, hΨt⟩ := hΨ
  exact Submission.Obl.transit_repelling_asymptotics.main c z Ψ R h_fix h_d1 h_d2 hΨd hΨi hΨeq
    hΨt q β u ψo hq hβ hu hψo
