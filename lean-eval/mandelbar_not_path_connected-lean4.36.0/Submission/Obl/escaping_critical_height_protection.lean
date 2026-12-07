import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Seed.Mandelbar.Basic
import Submission.Obl.gate_transit_translation
import Submission.Obl.gate_transit_phase_real
import Submission.Obl.gate_critical_phase_sweep
set_option linter.unusedVariables false

/-!
# `Submission.escaping_critical_height_protection`

The glue of the split of o014. The three children are chained:

* `gate_transit_translation` gives a transit phase `τ` and a bound `M` with the transit
  property `TP(τ, M)`: on the open-gate side, in the unperturbed coordinates `Φ` (incoming) and
  `Ψ⁻¹` (outgoing), the passage of `f_a^10` through the gate is the translation by `n + τ a`;
* `gate_transit_phase_real` turns `TP(τ, M)` into `Im τ a → 0` (heights are preserved);
* `gate_critical_phase_sweep` turns both into a time `t > t₀` along any gate path at which the
  critical orbit of `γ t` passes within `η` of `Ψ ζ`.

The only argument here is that escape is open (`not_mem_mandelbar_of_near_escaping`).
-/

namespace Submission.Obl.escaping_critical_height_protection

open LeanEval.ComplexAnalysis

/-- Escape is open: if `p` escapes under `f_c`, then every parameter `a` near `c` whose critical
orbit passes near `p` lies outside Mandelbar. -/
theorem not_mem_mandelbar_of_near_escaping {c p : ℂ}
    (hesc : ¬ ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] p‖ ≤ M) :
    ∃ η : ℝ, 0 < η ∧ ∀ a : ℂ, dist a c < η → ∀ n : ℕ,
      dist ((Tantibar a)^[n] a) p < η → a ∉ Mandelbar := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 3 < ‖(Tantibar c)^[N] p‖ := by
    by_contra h
    exact hesc ⟨3, fun n => le_of_not_gt fun hn => h ⟨n, hn⟩⟩
  have hcont : ContinuousAt (fun q : ℂ × ℂ => (Tantibar q.1)^[N] q.2) (c, p) :=
    (Submission.Seed.Mandelbar.continuous_iterate_tantibar N).continuousAt
  have hopen : ∀ᶠ y in nhds ((Tantibar c)^[N] p), 2 < ‖y‖ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds
      (show (2 : ℝ) < ‖(Tantibar c)^[N] p‖ by linarith)
  have hev : ∀ᶠ q : ℂ × ℂ in nhds (c, p), 2 < ‖(Tantibar q.1)^[N] q.2‖ := hcont.eventually hopen
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨η, hη, fun a ha n hn hmem => ?_⟩
  have hq : dist (a, (Tantibar a)^[n] a) (c, p) < η := by
    rw [Prod.dist_eq]
    exact max_lt ha hn
  have h2 : 2 < ‖(Tantibar a)^[N] ((Tantibar a)^[n] a)‖ := hball hq
  have hle := (Submission.Seed.Mandelbar.mem_mandelbar_iff a).mp hmem (N + (n + 1))
  have heq : Submission.Seed.Mandelbar.orbit a (N + (n + 1)) =
      (Tantibar a)^[N] ((Tantibar a)^[n] a) := by
    have h0 : Tantibar a 0 = a := by simp [Tantibar]
    simp only [Submission.Seed.Mandelbar.orbit, Function.iterate_add_apply,
      Function.iterate_succ_apply, h0]
  rw [heq] at hle
  linarith

end Submission.Obl.escaping_critical_height_protection

theorem Submission.escaping_critical_height_protection : ∀ (c z : ℂ) (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ) (ζ : ℂ), Complex.im (c ^ 3) ≠ 0 → Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (w)) Filter.atTop (nhds z)) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (w)) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c) ∈ U) Filter.atTop) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) → ζ.re < -R → Filter.Eventually (fun n : ℕ => (Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c))).im = ζ.im) Filter.atTop → ¬ (∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (Ψ ζ)‖ ≤ M) → ∀ ρ : ℝ, 0 < ρ → ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ ∀ (γ : C(unitInterval, ℂ)) (t₀ : unitInterval), γ t₀ = c → t₀ < 1 → (∀ t, t₀ < t → dist (γ t) c < r → ∀ w : ℂ, dist w z < ρ → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (γ t)) 5 w ≠ w) → ∃ t, t₀ < t ∧ γ t ∉ LeanEval.ComplexAnalysis.Mandelbar := by
  intro c z Φ Ψ U R ζ h1 h2 h3 h4 h5 h6 h7 hAtt hRep hζ hheight hesc ρ hρ
  obtain ⟨τ, M, hTP⟩ :=
    Submission.gate_transit_translation c z Φ Ψ U R h1 h2 h3 h4 h5 h6 h7 hAtt hRep
  have hSC := Submission.gate_transit_phase_real c z Φ Ψ U R τ M h1 h2 h3 h4 h5 h6 h7 hAtt hRep hTP
  obtain ⟨η, hη, hesc'⟩ :=
    Submission.Obl.escaping_critical_height_protection.not_mem_mandelbar_of_near_escaping hesc
  obtain ⟨r, hr, hrρ, hsweep⟩ := Submission.gate_critical_phase_sweep c z Φ Ψ U R τ M ζ
    h1 h2 h3 h4 h5 h6 h7 hAtt hRep hTP hSC hζ hheight ρ hρ η hη
  refine ⟨r, hr, hrρ, fun γ t₀ hγ ht₀ hgate => ?_⟩
  obtain ⟨t, ht, hdist, n, hn⟩ := hsweep γ t₀ hγ ht₀ hgate
  exact ⟨t, ht, hesc' (γ t) hdist n hn⟩
