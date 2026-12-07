import Submission.Port.RealIrreducible
import Submission.Obl.periodic_access_height_normalization.Reduction
set_option linter.unusedVariables false

/-!
# `Submission.periodic_access_height_normalization`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.periodic_access_height_normalization`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/periodic_access_height_normalization/`
belong to this obligation.
-/

theorem Submission.periodic_access_height_normalization : ∀ (c z : ℂ) (γ : ℝ → ℂ), (fun (F : ℂ → ℕ → ℂ → ℂ) => (Complex.im ((c) ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => F (c) (n) (0)) ∧ F (c) (5) (z) = (z) ∧ (∀ n : ℕ, 0 < n → n < 5 → F (c) (n) (z) ≠ (z)) ∧ deriv (F (c) 10) (z) = 1 ∧ deriv (deriv (F (c) 10)) (z) ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => F (c) (5 * n) (c)) Filter.atTop (nhds (z))) → (Continuous (γ) ∧ Function.Injective (γ) ∧ Filter.Tendsto (γ) Filter.atBot (nhds (z)) ∧ (∀ s : ℝ, F (c) (10) ((γ) s) = (γ) (s + 1)) ∧ (∀ s : ℝ, ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F (c) (n) ((γ) s)‖ ≤ M)) ∧ (∀ s t : ℝ, (γ) s ≠ F (c) (5) ((γ) t))) → (∃ (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (F (c) 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => F (c) (10 * n) (w)) Filter.atTop (nhds (z))) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (F (c) (5) (w)) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => F (c) (10 * n) (c) ∈ U) Filter.atTop) ∧ (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → F (c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds (z))) ∧ ∃ t : ℝ, Filter.Eventually (fun n : ℕ => (Φ (F (c) (10 * n) (c))).im = t) Filter.atTop ∧ ∀ a : ℝ, ∃ (q : ℝ) (ξ : ℂ), q < a ∧ ξ.re < -R - 2 ∧ Ψ ξ = (γ) q ∧ |t| ≤ |ξ.im|) → ∀ (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (F (c) 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => F (c) (10 * n) (w)) Filter.atTop (nhds (z))) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (F (c) (5) (w)) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => F (c) (10 * n) (c) ∈ U) Filter.atTop) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → F (c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds (z))) → ∃ t : ℝ, Filter.Eventually (fun n : ℕ => (Φ (F (c) (10 * n) (c))).im = t) Filter.atTop ∧ ∀ a : ℝ, ∃ (q : ℝ) (ξ : ℂ), q < a ∧ ξ.re < -R - 2 ∧ Ψ ξ = (γ) q ∧ |t| ≤ |ξ.im|) (fun (c : ℂ) (n : ℕ) => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n) := by
  intro c z γ hD hγ h1 Φ Ψ U R hA hR
  exact Submission.Obl.periodic_access_height_normalization.heightBound_all
    hD hγ h1 Φ Ψ U R hA hR
