import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.repelling_equator_analytic_chart
import Submission.Obl.continued_equator_contains_critical_tail
import Submission.Obl.equator_in_filled_julia_marked_germ.Reduction

/-!
# From a continued equator to a marked parabolic germ

The two child obligations provide the global continuation and the local
critical-tail identification. The analytic reflection is proved in the
parent-owned Reduction module and completes the marked germ here.
-/

theorem Submission.equator_in_filled_julia_marked_germ : ∀ (c z : ℂ) (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), Complex.im (c ^ 3) ≠ 0 → Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (w)‖ ≤ M} \ {z}) → (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (w)) Filter.atTop (nhds z)) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (w)) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c) ∈ U) Filter.atTop) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) → Filter.Eventually (fun n : ℕ => (Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c))).im = 0) Filter.atTop → (∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (Ψ (x : ℂ))‖ ≤ M) → ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = starRingEnd ℂ z ∧ Filter.Eventually (fun w : ℂ => h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10) (w)) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) (10) (h w)) (nhds z) ∧ (∃ N : ℕ, ∀ n : ℕ, N ≤ n → h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) = starRingEnd ℂ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c))) := by
  intro c z Φ Ψ U R hns hi hz hperiod hmult hsimple ht hroot hatt hrep hheight hfilled
  obtain ⟨σ, hσ, hσd, x₀, hx₀, hequator⟩ :=
    Submission.repelling_equator_analytic_chart c z Φ Ψ U R
      hns hi hz hperiod hmult hsimple ht hroot hatt hrep hheight hfilled
  have htail := Submission.continued_equator_contains_critical_tail c z Φ Ψ U R σ x₀
    hns hi hz hperiod hmult hsimple ht hatt hrep hheight hσ hσd hx₀ hequator
  exact Submission.Obl.equator_in_filled_julia_marked_germ.marked_germ_of_real_chart
    c z σ hi hz ht hσ hσd htail
