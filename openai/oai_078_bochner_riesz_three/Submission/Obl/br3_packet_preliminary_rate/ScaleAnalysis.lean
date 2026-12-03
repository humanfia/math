-- Adapted from this LOT tree, obligation o060 (br3_finite_synthesis_moment_of_positive_transport),
-- session x0227, branch x0227, commit 813bd77, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/ScaleAnalysis.lean.
-- Only the namespace and the module paths were changed (and, where noted, the class bounds).
import Submission.Obl.br3_packet_preliminary_rate.ScaleAtoms

namespace Submission.Obl.br3_packet_preliminary_rate

open MeasureTheory
open scoped ContDiff ComplexConjugate
open br3_restricted_root_packet_bounds (IsRootPhase)
open br3_restricted_root_packet_bounds.GramDecay

/-- Analysis Bessel at any natural velocity/position scale, for every `L²`
input and independently chosen bounded windows. -/
theorem exists_scale_analysis_bound (R a₀ a₁ A : ℝ) (hR : 0 ≤ R)
    (ha₀ : 0 < a₀) (hA : 1 ≤ A) (J : ℕ) (M : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      IsRootPhase a₀ a₁ A σ ζ Φ →
      ∀ c : ℝ, c ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∀ (n : ℕ) (V X : Fin n → Plane) (ψ : Fin n → Plane → ℂ) (col : Fin n → Fin J),
      (∀ i j, i ≠ j → col i = col j →
        ρ ≤ ‖V i - V j‖ ∨ (lam * ρ)⁻¹ ≤ ‖X i - X j‖) →
      (∀ i, IsModelWindow R M (ψ i)) →
      ∀ f : Plane → ℂ, MemLp f 2 volume →
      ∑ i, (ρ⁻¹ * ‖∫ v,
        Complex.exp (Complex.I * ((lam * Φ c (X i) v : ℝ) : ℂ)) *
          ψ i (ρ⁻¹ • (v - V i)) * f v‖) ^ 2 ≤
        C * (eLpNorm f 2 volume).toReal ^ 2 := by
  obtain ⟨C, hC, hRows⟩ := exists_natural_scale_packet_rows R a₀ a₁ A hR ha₀ hA J M
  refine ⟨C, hC, ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase c hc ρ hρ hρ1 n V X ψ col hsep hψ f hf
  let P : Fin n → Lp ℂ 2 (volume : Measure Plane) := fun i =>
    Packet.packetLp hc hPhase.2.2.2.2.2 lam hρ (V i) (X i) (hψ i).1.continuous (hψ i).2.1
  have hRows' : ∀ i, ∑ j, ‖inner ℂ (P i) (P j)‖ ≤ C :=
    hRows lam hlam σ hσ ζ Φ hPhase c hc ρ hρ hρ1 n V X ψ col hsep hψ
  have hp (i : Fin n) : ‖inner ℂ (P i) (hf.toLp f)‖ =
      ρ⁻¹ * ‖∫ v, Complex.exp (Complex.I * ((lam * Φ c (X i) v : ℝ) : ℂ)) *
        ψ i (ρ⁻¹ • (v - V i)) * f v‖ := by
    have hi : inner ℂ (P i) (hf.toLp f) =
        ∫ v, conj (Packet.packet Φ lam c ρ (V i) (X i) (ψ i) v) * f v :=
      Packet.inner_packetLp_toLp hc hPhase.2.2.2.2.2 lam hρ (V i) (X i)
        (hψ i).1.continuous (hψ i).2.1 hf
    rw [hi, Packet.integral_conj_packet_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
  have hb := Submission.Lib.BR3Packet.packet_analysis_bessel P hC hRows' (hf.toLp f)
  simpa only [hp, Lp.norm_toLp] using hb

end Submission.Obl.br3_packet_preliminary_rate
