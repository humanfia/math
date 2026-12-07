import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.attachment_periodic_access_height.AccessHeightChild
set_option linter.unusedVariables false

/-!
# `Submission.attachment_periodic_access_height`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.attachment_periodic_access_height`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/attachment_periodic_access_height/`
belong to this obligation.
-/

theorem Submission.attachment_periodic_access_height : ∀ (L H : Set ℂ) (c z : ℂ), (fun (F : ℂ → ℕ → ℂ → ℂ) (r : OpenPartialHomeomorph ℂ ℂ → ℤ → ℝ → ℂ) => (fun (D : ℂ → OpenPartialHomeomorph ℂ ℂ → Prop) => L = closure {c : ℂ | c ∈ LeanEval.ComplexAnalysis.Mandelbar ∧ ∃ b : OpenPartialHomeomorph ℂ ℂ, D c b ∧ ∃ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) ∧ Filter.Tendsto (r b 404) Filter.atBot (nhds p)} → (H = connectedComponentIn {a : ℂ | ∃ p : ℂ, F a 5 p = p ∧ (∀ n : ℕ, 0 < n → n < 5 → F a n p ≠ p) ∧ ‖deriv (F a 10) p‖ < 1} (Complex.mk (-5883 / 5000) (447 / 2500))) → c ∈ LeanEval.ComplexAnalysis.Mandelbar → c ∈ L ∩ closure (LeanEval.ComplexAnalysis.Mandelbar \ L) → (Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => F c n 0) ∧ F c 5 z = z ∧ (∀ n : ℕ, 0 < n → n < 5 → F c n z ≠ z) ∧ deriv (F c 10) z = 1 ∧ deriv (deriv (F c 10)) z ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => F c (5 * n) c) Filter.atTop (nhds z)) → ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M} \ {z}) → c ∈ frontier H → ∃ γ : ℝ → ℂ, (Continuous γ ∧ Function.Injective γ ∧ Filter.Tendsto γ Filter.atBot (nhds z) ∧ (∀ s : ℝ, F c 10 (γ s) = γ (s + 1)) ∧ (∀ s : ℝ, ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n (γ s)‖ ≤ M)) ∧ (∀ s t : ℝ, γ s ≠ F c 5 (γ t))) ∧ ∃ (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (F c 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => F c (10 * n) w) Filter.atTop (nhds z)) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (F c 5 w) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => F c (10 * n) c ∈ U) Filter.atTop) ∧ (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → F c 5 (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) ∧ ∃ t : ℝ, Filter.Eventually (fun n : ℕ => (Φ (F c (10 * n) c)).im = t) Filter.atTop ∧ ∀ a : ℝ, ∃ (q : ℝ) (ξ : ℂ), q < a ∧ ξ.re < -R - 2 ∧ Ψ ξ = γ q ∧ |t| ≤ |ξ.im|) (fun (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) => b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (F c 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ)))) (fun (c : ℂ) (n : ℕ) => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n) (fun (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) => b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) + Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I))) := by
  exact Submission.Obl.attachment_periodic_access_height.relative_access_height_frozen
