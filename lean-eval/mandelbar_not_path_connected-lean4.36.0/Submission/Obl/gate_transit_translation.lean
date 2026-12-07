import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.transit_gate_root_pair
import Submission.Obl.transit_attracting_asymptotics
import Submission.Obl.transit_repelling_asymptotics
import Submission.Obl.transit_gate_passage
import Submission.Obl.transit_phase_assembly
set_option linter.unusedVariables false

/-!
# `Submission.gate_transit_translation`

Lavaurs's transit theorem for `f_a = conj(w)^2 + a` at a simple period-5 parabolic parameter,
assembled from five children (see `.lot/split/PROOF.md` of this obligation):

* `transit_gate_root_pair`: the open-gate regime (two exchanged fixed points, bounded `Im 1/α`);
* `transit_attracting_asymptotics`: `Φ = u - β log u + Ci + o(1)`;
* `transit_repelling_asymptotics`: `Ψ⁻¹ = u - β log (-u) + Co + o(1)`, with `Ψ` onto that part of the petal;
* `transit_gate_passage`: the passage through the gate is the translation by `n + κ(a)` in the
  explicit coordinates, with orbit control;
* `transit_phase_assembly`: the three conclusions give the transit property with `τ = κ + Co - Ci`.

Here `u w = -1 / (q * (w - z))`, `q = F''(z) / 2`, `β = 1 - F'''(z) / (6 q²)` for `F = f_c^10`.
The children take `q, β, u, ψi, ψo` with their defining equations as hypotheses; the glue
instantiates them and closes the equations by `rfl`.
-/

theorem Submission.gate_transit_translation : ∀ (c z : ℂ) (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), Complex.im (c ^ 3) ≠ 0 → Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (w)) Filter.atTop (nhds z)) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (w)) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c) ∈ U) Filter.atTop) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) → ∃ (τ : ℂ → ℂ) (M : ℝ), ∀ ρ H ε : ℝ, 0 < ρ → 0 < H → 0 < ε → ∃ X : ℝ, ∀ xin xout : ℝ, X ≤ xin → xout ≤ -X → ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, dist a c < δ → (∀ v : ℂ, dist v z < ρ → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 5 v ≠ v) → |(τ a).im| ≤ M ∧ ∀ w ∈ U, xin ≤ (Φ w).re → (Φ w).re ≤ xin + 1 → |(Φ w).im| ≤ H → ∃ n₀ : ℕ, ∃ ξ₀ : ℂ, xout ≤ ξ₀.re ∧ ξ₀.re < xout + 2 ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n₀) w = Ψ ξ₀ ∧ ‖ξ₀ - (Φ w + (n₀ : ℂ) + τ a)‖ < ε ∧ ∀ n : ℕ, n ≤ n₀ + 2 → ∀ ξ : ℂ, xout - 1 ≤ ξ.re → ξ.re ≤ xout + 3 → |ξ.im| ≤ H + M + 2 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n) w = Ψ ξ → ‖ξ - (Φ w + (n : ℂ) + τ a)‖ < ε := by
  intro c z Φ Ψ U R h₁ h₂ h₃ h₄ h₅ h₆ h₇ hAtt hRep
  have hroot := Submission.transit_gate_root_pair c z h₁ h₂ h₃ h₄ h₅ h₆ h₇
  obtain ⟨Ci, hCi⟩ := Submission.transit_attracting_asymptotics c z Φ U h₁ h₂ h₃ h₄ h₅ h₆ h₇ hAtt
    _ _ _ _ rfl rfl (fun _ => rfl) (fun _ => rfl)
  obtain ⟨Co, hCo⟩ := Submission.transit_repelling_asymptotics c z Ψ R h₁ h₂ h₃ h₄ h₅ h₆ h₇ hRep
    _ _ _ _ rfl rfl (fun _ => rfl) (fun _ => rfl)
  obtain ⟨χ, κ, M₀, hpass⟩ := Submission.transit_gate_passage c z h₁ h₂ h₃ h₄ h₅ h₆ h₇ hroot
    _ _ _ _ _ rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  exact Submission.transit_phase_assembly c z Φ Ψ U R _ _ _ Ci Co χ κ M₀ hCi hCo hpass
