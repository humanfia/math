import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.RayGateLanding
import Submission.Obl.attachment_periodic_access_height.GateInverseTransit
import Submission.Obl.attachment_periodic_access_height.AccessTail
import Submission.Obl.gate_transit_phase_real

/-!
# Co-landing of two rays for open-gate parameters

At a simple parabolic parameter `c ∈ Mandelbar` (`Data c z`, with coordinates `Att c z Φ U` and
`Rep c z Ψ R`), suppose two dynamic rays of `c` land at `z`. In `Ψ`-coordinates their tails have
heights at most `L`. Suppose further that a strip chart of half-height `h > L` leads to a repelling
fixed point `P` (the single-parameter strip package). Then for every open-gate `a ∈ Mandelbar` near
`c`, the two rays of `a` land at a common point (`colanding_of_open_gate`).

Inputs: the accepted transit theorem `gate_transit_translation` (o049), the reality of its phase
`gate_transit_phase_real` (o050), the lift of an access tail into `Ψ`-coordinates (`access_lift`),
and `ray_lands_through_strip`.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

/-- The tail data of an access in `Ψ`-coordinates, from `access_lift` and a height bound. -/
lemma access_tail_data {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} (hD : Data c z) (hR : Rep c z Ψ R)
    {γ : ℝ → ℂ} (hγ : Access c z γ) {L : ℝ}
    (hheight : ∃ a₀ : ℝ, ∀ q : ℝ, q < a₀ → ∀ ξ : ℂ, ξ.re < -R - 2 → Ψ ξ = γ q → |ξ.im| ≤ L) :
    ∃ (s₁ : ℝ) (ξc : ℝ → ℂ), ContinuousOn ξc (Iic s₁) ∧
      (∀ s ≤ s₁, (ξc s).re < -R - 2 ∧ γ s = Ψ (ξc s)) ∧ (∀ s ≤ s₁, |(ξc s).im| ≤ L) := by
  obtain ⟨-, -, hz5, -, hd1, hd2, -⟩ := hD
  obtain ⟨a, η, hηc, hη, -⟩ := access_lift hz5 hd1 hd2 hγ hR (R + 2)
  obtain ⟨a₀, ha₀⟩ := hheight
  refine ⟨min a a₀ - 1, η, hηc.mono fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have := min_le_left a a₀
    show s < a
    linarith [show s ≤ min a a₀ - 1 from hs]
  · have h1 := min_le_left a a₀
    obtain ⟨h2, h3⟩ := hη s (by linarith)
    exact ⟨by linarith, h3.symm⟩
  · have h1 := min_le_left a a₀
    have h1' := min_le_right a a₀
    obtain ⟨h2, h3⟩ := hη s (by linarith)
    exact ha₀ s (by linarith) (η s) (by linarith) h3

theorem colanding_of_open_gate {c z P : ℂ} {Φ Ψ : ℂ → ℂ} {U : Set ℂ} {R : ℝ}
    (hD : Data c z) (hA : Att c z Φ U) (hR : Rep c z Ψ R) (hc : c ∈ Mandelbar)
    (hP : (Tantibar c)^[10] P = P) (hrep : 1 < ‖deriv ((Tantibar c)^[10]) P‖)
    {χ : ℂ → ℂ} {S : Set ℂ} {h : ℝ} (hSo : IsOpen S) (hχd : DifferentiableOn ℂ χ S)
    (hχi : InjOn χ S) (hχF : ∀ ζ ∈ S, ζ + 1 ∈ S → (Tantibar c)^[10] (χ ζ) = χ (ζ + 1))
    (hS : ∀ ζ : ℂ, |ζ.im| < h → ζ ∈ S)
    (hlim : ∀ ε > 0, ∃ x₀ : ℝ, ∀ ζ : ℂ, ζ.re ≤ x₀ → |ζ.im| < h → ‖χ ζ - P‖ < ε)
    (hχΦ : ∃ R₁ : ℝ, ∀ ζ : ℂ, R₁ < ζ.re → |ζ.im| < h → χ ζ ∈ U ∧ Φ (χ ζ) = ζ)
    {L : ℝ} (hLh : L < h) (k₁ k₂ : ℤ)
    (hγ₁ : Access c z (ray (bchart c) k₁)) (hγ₂ : Access c z (ray (bchart c) k₂))
    (hh₁ : ∃ a₀ : ℝ, ∀ q : ℝ, q < a₀ → ∀ ξ : ℂ, ξ.re < -R - 2 →
      Ψ ξ = ray (bchart c) k₁ q → |ξ.im| ≤ L)
    (hh₂ : ∃ a₀ : ℝ, ∀ q : ℝ, q < a₀ → ∀ ξ : ℂ, ξ.re < -R - 2 →
      Ψ ξ = ray (bchart c) k₂ q → |ξ.im| ≤ L) :
    ∀ ρ > 0, ∀ᶠ a in 𝓝 c, OpenGate z ρ a → a ∈ Mandelbar →
      ∃ q : ℂ, Tendsto (ray (bchart a) k₁) atBot (𝓝 q) ∧
        Tendsto (ray (bchart a) k₂) atBot (𝓝 q) := by
  intro ρ hρ
  obtain ⟨h3, hinj, hz5, hper, hd1, hd2, hcz⟩ := hD
  -- the transit and the reality of its phase
  obtain ⟨τ, M, htr⟩ :=
    Submission.gate_transit_translation c z Φ Ψ U R h3 hinj hz5 hper hd1 hd2 hcz hA hR
  have hTT : ForwardTransit c (OpenGate z) Φ Ψ U τ M := forwardTransit_of_gate htr
  have hreal := Submission.gate_transit_phase_real c z Φ Ψ U R τ M h3 hinj hz5 hper hd1 hd2 hcz
    hA hR htr
  have hτ0 : ∀ ρ η : ℝ, 0 < ρ → 0 < η → ∀ᶠ a in 𝓝 c, OpenGate z ρ a → |(τ a).im| < η := by
    intro ρ' η hρ' hη
    obtain ⟨δ, hδ, hδ'⟩ := hreal ρ' hρ' η hη
    filter_upwards [Metric.ball_mem_nhds c hδ] with a ha hg
    exact hδ' a ha hg
  have hDdata : Data c z := ⟨h3, hinj, hz5, hper, hd1, hd2, hcz⟩
  obtain ⟨hUo, -, hU5, -, hΦd, hΦi, hΦ5, hcover, -⟩ := hA
  have hΨd := hR.1
  have hΨi := hR.2.1
  have hΨf := hR.2.2.1
  obtain ⟨s₁, ξ₁, hξ₁c, hray₁, hht₁⟩ := access_tail_data hDdata hR hγ₁ hh₁
  obtain ⟨s₂, ξ₂, hξ₂c, hray₂, hht₂⟩ := access_tail_data hDdata hR hγ₂ hh₂
  obtain ⟨r₁, hr₁, hl₁⟩ := ray_lands_through_strip hUo hΦd hΦi hU5 hΦ5 hcover hΨd hΨi hΨf hTT
    hτ0 hP hrep hSo hχd hχi hχF hS hlim hχΦ hc hLh k₁ hξ₁c hray₁ hht₁
  obtain ⟨r₂, hr₂, hl₂⟩ := ray_lands_through_strip hUo hΦd hΦi hU5 hΦ5 hcover hΨd hΨi hΨf hTT
    hτ0 hP hrep hSo hχd hχi hχF hS hlim hχΦ hc hLh k₂ hξ₂c hray₂ hht₂
  have hε : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  filter_upwards [hl₁ (min r₁ r₂) hε ρ hρ, hl₂ (min r₁ r₂) hε ρ hρ] with a ha1 ha2
  intro hg haM
  obtain ⟨q₁, hFq₁, hq₁P, -, hq₁⟩ := ha1 hg haM
  obtain ⟨q₂, -, -, huniq₂, hq₂⟩ := ha2 hg haM
  have heq : q₁ = q₂ := huniq₂ q₁ hFq₁ (hq₁P.le.trans (min_le_right _ _))
  refine ⟨q₂, ?_, hq₂⟩
  rw [← heq]
  exact hq₁

end Submission.Obl.attachment_periodic_access_height
