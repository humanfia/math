import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.InverseTransit
import Submission.Obl.gate_transit_translation

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Inverse transit for the accepted gate theorem

The accepted `gate_transit_translation` (o049) in the `∀ᶠ` form `ForwardTransit`, with the open-gate
predicate `OpenGate z ρ a` (`f_a^5` has no fixed point within `ρ` of `z`), and its inverse
(`inverse_gate_transit`): for the same phase `τ`, every point `Ψ ξ` of an outgoing window is
`F_a^n w` with `Φ w` in a slightly larger incoming window and `ξ ≈ Φ w + n + τ(a)`.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

/-- The open-gate predicate of `gate_transit_translation`. -/
def OpenGate (z : ℂ) (ρ : ℝ) (a : ℂ) : Prop := ∀ v : ℂ, dist v z < ρ → (Tantibar a)^[5] v ≠ v

/-- The `∃ δ` conclusion of `gate_transit_translation` gives `ForwardTransit`. -/
theorem forwardTransit_of_gate {c z : ℂ} {Φ Ψ : ℂ → ℂ} {U : Set ℂ} {τ : ℂ → ℂ} {M : ℝ}
    (h : ∀ ρ H ε : ℝ, 0 < ρ → 0 < H → 0 < ε → ∃ X : ℝ, ∀ xin xout : ℝ, X ≤ xin → xout ≤ -X →
      ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, dist a c < δ → (∀ v : ℂ, dist v z < ρ → (Tantibar a)^[5] v ≠ v) →
        |(τ a).im| ≤ M ∧ ∀ w ∈ U, xin ≤ (Φ w).re → (Φ w).re ≤ xin + 1 → |(Φ w).im| ≤ H →
          ∃ n₀ : ℕ, ∃ ξ₀ : ℂ, xout ≤ ξ₀.re ∧ ξ₀.re < xout + 2 ∧ (Tantibar a)^[10 * n₀] w = Ψ ξ₀ ∧
            ‖ξ₀ - (Φ w + (n₀ : ℂ) + τ a)‖ < ε ∧ ∀ n : ℕ, n ≤ n₀ + 2 → ∀ ξ : ℂ, xout - 1 ≤ ξ.re →
              ξ.re ≤ xout + 3 → |ξ.im| ≤ H + M + 2 → (Tantibar a)^[10 * n] w = Ψ ξ →
                ‖ξ - (Φ w + (n : ℂ) + τ a)‖ < ε) :
    ForwardTransit c (OpenGate z) Φ Ψ U τ M := by
  intro ρ H ε hρ hH hε
  obtain ⟨X, hX⟩ := h ρ H ε hρ hH hε
  refine ⟨X, fun xin xout hxin hxout => ?_⟩
  obtain ⟨δ, hδ, hδ'⟩ := hX xin xout hxin hxout
  filter_upwards [Metric.ball_mem_nhds c hδ] with a ha hg
  obtain ⟨hM, hw⟩ := hδ' a ha hg
  refine ⟨hM, fun w hwU h1 h2 h3 => ?_⟩
  obtain ⟨n₀, ξ₀, e1, e2, e3, e4, -⟩ := hw w hwU h1 h2 h3
  exact ⟨n₀, ξ₀, e1, e2, e3, e4⟩

/-- **Inverse transit at a simple parabolic parameter.** With the phase `τ` and the bound `M` of
`gate_transit_translation`: for open-gate `a` near `c`, every point `Ψ ξ` of an outgoing window
`xout ≤ Re ξ ≤ xout + 1`, `|Im ξ| ≤ H` is `F_a^n w` for some `w ∈ U` with
`xin - 2 ≤ Re Φ w ≤ xin + 2` and `‖ξ - (Φ w + n + τ a)‖ < ε`. -/
theorem inverse_gate_transit {c z : ℂ} {Φ Ψ : ℂ → ℂ} {U : Set ℂ} {R : ℝ}
    (h3 : (c ^ 3).im ≠ 0) (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (h5 : (Tantibar c)^[5] z = z) (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1) (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hcz : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hU : IsOpen U ∧ IsPreconnected U ∧ MapsTo ((Tantibar c)^[5]) U U ∧
      (∀ w ∈ U, Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)) ∧
      DifferentiableOn ℂ Φ U ∧ InjOn Φ U ∧
      (∀ w ∈ U, Φ ((Tantibar c)^[5] w) = conj (Φ w) + 1 / 2) ∧
      (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧
      ∀ᶠ n : ℕ in atTop, (Tantibar c)^[10 * n] c ∈ U)
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧
      (∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2)) ∧
      Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z)) :
    ∃ (τ : ℂ → ℂ) (M : ℝ), ForwardTransit c (OpenGate z) Φ Ψ U τ M ∧
      ∀ ρ H ε : ℝ, 0 < ρ → 0 < H → 0 < ε → ∃ X : ℝ, ∀ xin xout : ℝ, X ≤ xin → xout ≤ -X →
        ∀ᶠ a in 𝓝 c, OpenGate z ρ a → ∀ ξ : ℂ, xout ≤ ξ.re → ξ.re ≤ xout + 1 → |ξ.im| ≤ H →
          ∃ w ∈ U, ∃ n : ℕ, xin - 2 ≤ (Φ w).re ∧ (Φ w).re ≤ xin + 2 ∧
            (Tantibar a)^[10 * n] w = Ψ ξ ∧ ‖ξ - (Φ w + (n : ℂ) + τ a)‖ < ε := by
  obtain ⟨τ, M, h⟩ :=
    Submission.gate_transit_translation c z Φ Ψ U R h3 hinj h5 hper hd1 hd2 hcz hU hΨ
  have hTT : ForwardTransit c (OpenGate z) Φ Ψ U τ M := forwardTransit_of_gate h
  obtain ⟨hUo, -, -, -, hΦd, hΦi, -, hcover, -⟩ := hU
  obtain ⟨hΨd, hΨi, hΨf, -⟩ := hΨ
  exact ⟨τ, M, hTT, inverse_transit hUo hΦd hΦi hcover hΨd hΨi hΨf hTT⟩

end Submission.Obl.attachment_periodic_access_height
