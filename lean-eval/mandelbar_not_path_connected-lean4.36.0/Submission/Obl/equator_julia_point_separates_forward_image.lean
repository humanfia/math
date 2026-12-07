import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.equator_julia_point_separates_forward_image.Assembly
import Submission.Obl.equator_julia_point_separates_forward_image.LocalConnectivity
set_option linter.unusedVariables false

/-!
# `Submission.equator_julia_point_separates_forward_image`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.equator_julia_point_separates_forward_image`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/equator_julia_point_separates_forward_image/`
belong to this obligation.
-/

theorem Submission.equator_julia_point_separates_forward_image : ∀ (c z : ℂ) (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), Complex.im (c ^ 3) ≠ 0 → Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (w)‖ ≤ M} \ {z}) → (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (w)) Filter.atTop (nhds z)) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (w)) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c) ∈ U) Filter.atTop) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) → Filter.Eventually (fun n : ℕ => (Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c))).im = 0) Filter.atTop → (∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (Ψ (x : ℂ))‖ ≤ M) → ∀ x : ℝ, x < -R - 1 → (∀ v : ℂ, v ∈ interior {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (w)‖ ≤ M} → Ψ (x : ℂ) ∉ closure (connectedComponentIn (interior {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (w)‖ ≤ M}) v)) → ∀ C : Set ℂ, C ⊆ {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (w)‖ ≤ M} → IsPreconnected C → z ∈ C → Ψ ((x : ℂ) + 1) ∈ C → Ψ (x : ℂ) ∈ C := by
  intro c z Φ Ψ U R hc hinj hfix hperiod hd1 hd2 hcritical hcut hattr hrep hheight
    hreal x hx hfree C hCK hCC hzC hnextC
  suffices hLC : LocallyConnectedSpace
      (Submission.Obl.equator_julia_point_separates_forward_image.filled c) by
    have := hLC
    rcases hrep with ⟨hΨd, hΨi, hΨstep, hΨlim⟩
    apply Submission.Obl.equator_julia_point_separates_forward_image.equator_separates_of_locallyConnected
      (c := c) (z := z) (Ψ := Ψ) (R := R) (x := x) (y := x + 1)
      hΨd hΨi hΨlim hreal (by linarith) (by linarith) hfree hCK hCC hzC
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using hnextC
  exact Submission.Obl.equator_julia_point_separates_forward_image.locallyConnectedSpace_filled
    hinj hfix hperiod hd1 hd2 hcritical
