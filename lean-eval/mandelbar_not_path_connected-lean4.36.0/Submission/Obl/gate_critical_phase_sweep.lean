import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.gate_critical_phase_sweep.Main
set_option linter.unusedVariables false

/-!
The transit visit estimates make the critical phase locally almost continuous.
Compactness excludes bounded transit times at the parabolic parameter, and an
approximate intermediate value argument gives a landing at the prescribed height.
-/

open Submission.Obl.gate_critical_phase_sweep Filter Topology Function

theorem Submission.gate_critical_phase_sweep : ∀ (c z : ℂ) (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ) (τ : ℂ → ℂ) (M : ℝ) (ζ : ℂ), Complex.im (c ^ 3) ≠ 0 → Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (w)) Filter.atTop (nhds z)) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (w)) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c) ∈ U) Filter.atTop) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) → (∀ ρ H ε : ℝ, 0 < ρ → 0 < H → 0 < ε → ∃ X : ℝ, ∀ xin xout : ℝ, X ≤ xin → xout ≤ -X → ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, dist a c < δ → (∀ v : ℂ, dist v z < ρ → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 5 v ≠ v) → |(τ a).im| ≤ M ∧ ∀ w ∈ U, xin ≤ (Φ w).re → (Φ w).re ≤ xin + 1 → |(Φ w).im| ≤ H → ∃ n₀ : ℕ, ∃ ξ₀ : ℂ, xout ≤ ξ₀.re ∧ ξ₀.re < xout + 2 ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n₀) w = Ψ ξ₀ ∧ ‖ξ₀ - (Φ w + (n₀ : ℂ) + τ a)‖ < ε ∧ ∀ n : ℕ, n ≤ n₀ + 2 → ∀ ξ : ℂ, xout - 1 ≤ ξ.re → ξ.re ≤ xout + 3 → |ξ.im| ≤ H + M + 2 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n) w = Ψ ξ → ‖ξ - (Φ w + (n : ℂ) + τ a)‖ < ε) → (∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, dist a c < δ → (∀ v : ℂ, dist v z < ρ → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 5 v ≠ v) → |(τ a).im| < η) → ζ.re < -R → Filter.Eventually (fun n : ℕ => (Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c))).im = ζ.im) Filter.atTop → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ ∀ (γ : C(unitInterval, ℂ)) (t₀ : unitInterval), γ t₀ = c → t₀ < 1 → (∀ t, t₀ < t → dist (γ t) c < r → ∀ w : ℂ, dist w z < ρ → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (γ t)) 5 w ≠ w) → ∃ t, t₀ < t ∧ dist (γ t) c < η ∧ ∃ n : ℕ, dist (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (γ t)) n (γ t)) (Ψ ζ) < η := by
  intro c z Φ Ψ U R τ M ζ hc hinj hfix hperiod hderiv hderiv2 htend hΦ hΨ hTP hIm hζ hheight ρ hρ η hη
  obtain ⟨hUopen, hUconn, hmap, hUconv, hΦdiff, hΦinj, hΦeq, hcover, htail⟩ := hΦ
  obtain ⟨hΨdiff, hΨinj, hΨeq, hΨlim⟩ := hΨ
  obtain ⟨hmapF, hΦF⟩ := attracting_F hmap hΦeq
  have hzF : F c z = z := by
    change (LeanEval.ComplexAnalysis.Tantibar c)^[10] z = z
    rw [show (10 : ℕ) = 5 + 5 from rfl, iterate_add_apply, hfix, hfix]
  have htrans : Transit c z Φ Ψ U τ M := by
    simpa only [Transit, Gate, F_iterate] using hTP
  have hutail : ∀ᶠ n : ℕ in atTop, (F c)^[n] c ∈ U := by
    simpa only [F_iterate] using htail
  have hh : ∀ᶠ n : ℕ in atTop, (Φ ((F c)^[n] c)).im = ζ.im := by
    simpa only [F_iterate] using hheight
  obtain ⟨r, hr, hrρ, hsweep⟩ := sweep hzF (critical_tendsto htend) hUopen hmapF hΦF hΦdiff
    hutail hh hΨdiff hΨinj (repelling_step hΨdiff hΨeq) htrans hIm hζ hρ hη
  refine ⟨r, hr, hrρ, ?_⟩
  intro γ t₀ hγ ht₀ hgate
  obtain ⟨t, htt, htc, n, hn⟩ := hsweep γ t₀ hγ ht₀ hgate
  exact ⟨t, htt, htc, 10 * n, by simpa only [F_iterate] using hn⟩
