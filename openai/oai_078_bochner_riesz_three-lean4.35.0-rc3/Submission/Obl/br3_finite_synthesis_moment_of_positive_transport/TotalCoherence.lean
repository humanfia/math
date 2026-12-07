import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.ScaleAnalysis

namespace Submission.Obl.br3_finite_synthesis_moment_of_positive_transport

open MeasureTheory
open scoped ContDiff
open br3_restricted_root_packet_bounds (IsRootPhase)

/-- The total Bessel part of the coherence bound: synthesis at one anchor and
scale followed by analysis at another costs a fixed constant. No transport
restriction or phase-space population bound is needed for this part. -/
theorem exists_total_coherence_bound (R a₀ a₁ A : ℝ) (hR : 0 ≤ R)
    (ha₀ : 0 < a₀) (hA : 1 ≤ A) (Js Jt : ℕ) (Ms Mt : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      IsRootPhase a₀ a₁ A σ ζ Φ →
      ∀ cr ct : ℝ, cr ∈ Set.Icc (0 : ℝ) 1 → ct ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ρr ρt : ℝ, 0 < ρr → ρr ≤ 1 → 0 < ρt → ρt ≤ 1 →
      ∀ (n : ℕ) (V X : Fin n → Plane) (η : Fin n → Plane → ℂ)
        (co : Fin n → ℂ) (cols : Fin n → Fin Js),
      (∀ i j, i ≠ j → cols i = cols j →
        ρr ≤ ‖V i - V j‖ ∨ (lam * ρr)⁻¹ ≤ ‖X i - X j‖) →
      (∀ i, IsModelWindow R Ms (η i)) →
      ∀ (m : ℕ) (V₀ X₀ : Fin m → Plane) (ψ : Fin m → Plane → ℂ) (colt : Fin m → Fin Jt),
      (∀ i j, i ≠ j → colt i = colt j →
        ρt ≤ ‖V₀ i - V₀ j‖ ∨ (lam * ρt)⁻¹ ≤ ‖X₀ i - X₀ j‖) →
      (∀ i, IsModelWindow R Mt (ψ i)) →
      (∑ i, (ρt⁻¹ * ‖∫ v,
        Complex.exp (Complex.I * ((lam * Φ ct (X₀ i) v : ℝ) : ℂ)) *
          ψ i (ρt⁻¹ • (v - V₀ i)) * scaleSynthesis Φ lam cr ρr V X η co v‖) ^ 2) ≤
        C * ∑ i, ‖co i‖ ^ 2 := by
  obtain ⟨Cs, hCs, hSyn⟩ := exists_scale_synthesis_bound R a₀ a₁ A hR ha₀ hA Js Ms
  obtain ⟨Ct, hCt, hAna⟩ := exists_scale_analysis_bound R a₀ a₁ A hR ha₀ hA Jt Mt
  refine ⟨Ct * Cs, mul_nonneg hCt hCs, ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase cr ct hcr hct ρr ρt hρr hρr1 hρt hρt1
    n V X η co cols hsep hη m V₀ X₀ ψ colt hsep₀ hψ
  have hnorm := hSyn lam hlam σ hσ ζ Φ hPhase cr hcr ρr hρr hρr1
    n V X η co cols hsep hη
  have hf := memLp_scaleSynthesis hPhase.2.2.2.2.2 hcr lam hρr V X η co hη 2
  have h := hAna lam hlam σ hσ ζ Φ hPhase ct hct ρt hρt hρt1
    m V₀ X₀ ψ colt hsep₀ hψ (scaleSynthesis Φ lam cr ρr V X η co) hf
  exact h.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hnorm hCt)

end Submission.Obl.br3_finite_synthesis_moment_of_positive_transport
