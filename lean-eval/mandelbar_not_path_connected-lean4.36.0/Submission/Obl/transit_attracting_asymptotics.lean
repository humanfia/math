import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.transit_attracting_asymptotics.Plane
import Submission.Obl.transit_attracting_asymptotics.Estimates
set_option linter.unusedVariables false

/-!
# `Submission.transit_attracting_asymptotics`

The canonical coordinate has a summable correction to the explicit logarithmic
coordinate. Uniqueness and the identity theorem identify its inverse with the
supplied attracting chart on a right half-plane; the estimates then transfer
uniformly on each bounded-height strip.
-/

open Complex Filter Topology Set Function
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis
open Submission.Obl.normalized_fatou_coordinates_five
open Submission.Obl.marked_parabolic_fatou_reflection
open Submission.Obl.transit_attracting_asymptotics

theorem Submission.transit_attracting_asymptotics : ∀ (c z : ℂ) (Φ : ℂ → ℂ) (U : Set ℂ), Complex.im (c ^ 3) ≠ 0 → Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (w)) Filter.atTop (nhds z)) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (w)) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c) ∈ U) Filter.atTop) → ∀ (q β : ℂ) (u ψi : ℂ → ℂ), q = deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z / 2 → β = 1 - deriv (deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10))) z / (6 * q ^ 2) → (∀ w : ℂ, u w = -1 / (q * (w - z))) → (∀ w : ℂ, ψi w = u w - β * Complex.log (u w)) → ∃ Ci : ℂ, ∀ ε H : ℝ, 0 < ε → 0 < H → ∃ X : ℝ, ∀ w ∈ U, X ≤ (Φ w).re → |(Φ w).im| ≤ H → 1 + |(u w).im| < (u w).re ∧ ‖ψi w - (Φ w - Ci)‖ < ε := by
  intro c z Φ U hc hinj hz hper hd1 hd2 ht hA q β u ψi hq hβ hu hψi
  obtain ⟨hU, hUc, hmU, htU, hΦ, hiΦ, heΦ, hcover, hcritical⟩ := hA
  obtain ⟨hq0, s, e, R1, C, hβe, hF⟩ := normalized_model hz hd1 hd2 hq hβ
  obtain ⟨K, R0, hgood⟩ := hF.exists_good
  let R := max R0 (2 * ‖s‖ + 8)
  have hR0 : R0 ≤ R := le_max_left _ _
  have hRs : 2 * ‖s‖ + 8 ≤ R := le_max_right _ _
  have hgoodR := hgood R hR0
  have hplus : ∀ v ∈ petal R, v + s ≠ 0 := by
    intro v hv he
    have hnorm := half_lt_norm_of_mem_petal hv
    have hv' : v = -s := eq_neg_of_add_eq_zero_left he
    rw [hv', norm_neg] at hnorm
    linarith
  obtain ⟨b, X0, hcompare⟩ := model_comparison hq0 hz hgoodR hplus
    hU hmU htU hΦ hiΦ heΦ hcover
  refine ⟨-(b + s), fun ε H hε hH => ?_⟩
  obtain ⟨X1, hX1⟩ := shifted_asymptotics hgoodR s hε (H + |b.im|)
  refine ⟨max X0 (X1 - b.re), fun w hw hwX hwH => ?_⟩
  obtain ⟨hv, hφ⟩ := hcompare w hw ((le_max_left _ _).trans hwX)
  let G := fun v => coord q z s ((Tantibar c)^[5] (uncoord q z s v))
  have hreal : X1 ≤ (phi G e (coord q z s w)).re := by
    rw [hφ, add_re]
    have hx := (le_max_right X0 (X1 - b.re)).trans hwX
    linarith
  have him : |(phi G e (coord q z s w)).im| ≤ H + |b.im| := by
    rw [hφ, add_im]
    exact (abs_add_le _ _).trans (add_le_add hwH le_rfl)
  obtain ⟨hregion, herror⟩ := hX1 (coord q z s w) hv hreal him
  have hshift : coord q z s w + s = u w := by
    rw [coord, sub_add_cancel, hu w]
    rfl
  rw [hshift] at hregion herror
  refine ⟨hregion, ?_⟩
  rw [← hβe, ← hψi w, hφ] at herror
  convert herror using 2
  ring
