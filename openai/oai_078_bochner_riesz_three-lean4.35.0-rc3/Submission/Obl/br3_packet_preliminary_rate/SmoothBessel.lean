-- Adapted from this LOT tree, obligation o060 (br3_finite_synthesis_moment_of_positive_transport),
-- session x0227, branch x0227, commit 813bd77, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/SmoothBessel.lean.
-- Only the namespace and the module paths were changed (and, where noted, the class bounds).
import Submission.Obl.br3_packet_preliminary_rate.SmoothPair
import Submission.Obl.br3_packet_preliminary_rate.ScaleAnalysis

namespace Submission.Obl.br3_packet_preliminary_rate.SmoothBessel

open MeasureTheory
open scoped ContDiff ComplexConjugate
open br3_restricted_root_packet_bounds.GramDecay

/-- The smooth phase assumptions actually needed by Bessel. -/
def Phase (a₀ : ℝ) (G : ℕ → ℝ) (σ : ℝ)
    (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry ζ) ∧
  (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u) ∧
  (∀ k q, ‖iteratedFDeriv ℝ k (GramPhase.pDeriv ζ) q‖ ≤ G k) ∧
  (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v,
    HasGradientAt (Φ c x) (ζ v (x - c • v)) v)

theorem exists_gram (a₀ R : ℝ) (G M : ℕ → ℝ) (ha₀ : 0 < a₀) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      Phase a₀ G σ ζ Φ →
      ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ ψ ψ' : Plane → ℂ,
      IsModelWindow R M ψ → IsModelWindow R M ψ' →
      ∀ (lam ρ : ℝ) (V X V' X' : Plane), 0 < lam → 0 < ρ → ρ ≤ 1 →
      ‖∫ v, conj (Packet.packet Φ lam c ρ V X ψ v) *
        Packet.packet Φ lam c ρ V' X' ψ' v‖ ≤
        if ‖V - V'‖ ≤ 2 * R * ρ then
          D * ((1 + lam * ρ * ‖X - X'‖)⁻¹) ^ 3 else 0 := by
  obtain ⟨D, hD, hPair⟩ := SmoothPair.exists_pair_decay a₀ R G M 3 ha₀
  refine ⟨D, hD, ?_⟩
  intro σ hσ ζ Φ hPhase c hc ψ ψ' hψ hψ' lam ρ V X V' X' hlam hρ hρ1
  split_ifs with hnear
  · rw [Packet.integral_conj_packet_mul_packet Φ lam c hρ V X V' X' ψ ψ']
    exact hPair σ hσ ζ Φ hPhase.1 hPhase.2.1 hPhase.2.2.1 hPhase.2.2.2
      c hc ψ ψ' hψ.1 hψ'.1 hψ.2.1 hψ.2.2 hψ'.2.2
      lam ρ V X X' (ρ⁻¹ • (V - V')) hlam hρ hρ1
  · rw [Packet.integral_conj_packet_mul_packet_eq_zero Φ lam c hρ V X V' X'
      hψ.2.1 hψ'.2.1 (lt_of_not_ge hnear), norm_zero]

theorem exists_rows (R a₀ : ℝ) (G M : ℕ → ℝ) (hR : 0 ≤ R)
    (ha₀ : 0 < a₀) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      ∀ hPhase : Phase a₀ G σ ζ Φ,
      ∀ (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1),
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ 1 →
      ∀ (n : ℕ) (V X : Fin n → Plane) (ψ : Fin n → Plane → ℂ) (col : Fin n → Fin J),
      (∀ i j, i ≠ j → col i = col j →
        ρ ≤ ‖V i - V j‖ ∨ (lam * ρ)⁻¹ ≤ ‖X i - X j‖) →
      ∀ hψ : ∀ i, IsModelWindow R M (ψ i),
      ∀ i, ∑ j, ‖inner ℂ
        (Packet.packetLp hc hPhase.2.2.2 lam hρ (V i) (X i) (hψ i).1.continuous (hψ i).2.1)
        (Packet.packetLp hc hPhase.2.2.2 lam hρ (V j) (X j) (hψ j).1.continuous (hψ j).2.1)‖ ≤ C := by
  obtain ⟨D, hD, hGram⟩ := exists_gram a₀ R G M ha₀
  refine ⟨J * (D * (800 * (8 * (2 * R) + 2) ^ 2)), by positivity, ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase c hc ρ hρ hρ1 n V X ψ col hsep hψ
  let P : Fin n → Lp ℂ 2 (volume : Measure Plane) := fun i =>
    Packet.packetLp hc hPhase.2.2.2 lam hρ (V i) (X i) (hψ i).1.continuous (hψ i).2.1
  have hg (i j : Fin n) : ‖inner ℂ (P i) (P j)‖ ≤
      if ‖V i - V j‖ ≤ 2 * R * ρ then
        D / (1 + ‖X i - X j‖ / (lam * ρ)⁻¹) ^ (0 + 3) else 0 := by
    rw [show inner ℂ (P i) (P j) = ∫ v,
      conj (Packet.packet Φ lam c ρ (V i) (X i) (ψ i) v) *
        Packet.packet Φ lam c ρ (V j) (X j) (ψ j) v from
      Packet.inner_packetLp_packetLp hc hPhase.2.2.2 lam hρ (V i) (X i) (V j) (X j)
        (hψ i).1.continuous (hψ j).1.continuous (hψ i).2.1 (hψ j).2.1]
    simpa only [div_eq_mul_inv, inv_inv, mul_comm (lam * ρ), inv_pow, Nat.zero_add] using
      hGram σ hσ ζ Φ hPhase c hc (ψ i) (ψ j) (hψ i) (hψ j)
        lam ρ (V i) (X i) (V j) (X j) hlam hρ hρ1
  simpa only [Fintype.card_fin] using
    anisotropic_colored_gram_row_bound V X col P hρ (by positivity)
      (by positivity) hD hsep 0 hg

theorem exists_analysis (R a₀ : ℝ) (G M : ℕ → ℝ) (hR : 0 ≤ R)
    (ha₀ : 0 < a₀) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      Phase a₀ G σ ζ Φ →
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
  obtain ⟨C, hC, hRows⟩ := exists_rows R a₀ G M hR ha₀ J
  refine ⟨C, hC, ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase c hc ρ hρ hρ1 n V X ψ col hsep hψ f hf
  let P : Fin n → Lp ℂ 2 (volume : Measure Plane) := fun i =>
    Packet.packetLp hc hPhase.2.2.2 lam hρ (V i) (X i) (hψ i).1.continuous (hψ i).2.1
  have hRows' : ∀ i, ∑ j, ‖inner ℂ (P i) (P j)‖ ≤ C :=
    hRows lam hlam σ hσ ζ Φ hPhase c hc ρ hρ hρ1 n V X ψ col hsep hψ
  have hp (i : Fin n) : ‖inner ℂ (P i) (hf.toLp f)‖ =
      ρ⁻¹ * ‖∫ v, Complex.exp (Complex.I * ((lam * Φ c (X i) v : ℝ) : ℂ)) *
        ψ i (ρ⁻¹ • (v - V i)) * f v‖ := by
    rw [show inner ℂ (P i) (hf.toLp f) =
      ∫ v, conj (Packet.packet Φ lam c ρ (V i) (X i) (ψ i) v) * f v from
      Packet.inner_packetLp_toLp hc hPhase.2.2.2 lam hρ (V i) (X i)
        (hψ i).1.continuous (hψ i).2.1 hf,
      Packet.integral_conj_packet_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
  simpa only [hp, Lp.norm_toLp] using
    Submission.Lib.BR3Packet.packet_analysis_bessel P hC hRows' (hf.toLp f)

theorem exists_synthesis (R a₀ : ℝ) (G M : ℕ → ℝ) (hR : 0 ≤ R)
    (ha₀ : 0 < a₀) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      Phase a₀ G σ ζ Φ →
      ∀ c : ℝ, c ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∀ (n : ℕ) (V X : Fin n → Plane) (η : Fin n → Plane → ℂ)
        (co : Fin n → ℂ) (col : Fin n → Fin J),
      (∀ i j, i ≠ j → col i = col j →
        ρ ≤ ‖V i - V j‖ ∨ (lam * ρ)⁻¹ ≤ ‖X i - X j‖) →
      (∀ i, IsModelWindow R M (η i)) →
      (eLpNorm (scaleSynthesis Φ lam c ρ V X η co) 2 volume).toReal ^ 2 ≤
        C * ∑ i, ‖co i‖ ^ 2 := by
  obtain ⟨C, hC, hRows⟩ := exists_rows R a₀ G M hR ha₀ J
  refine ⟨C, hC, ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase c hc ρ hρ hρ1 n V X η co col hsep hη
  let P : Fin n → Lp ℂ 2 (volume : Measure Plane) := fun i =>
    Packet.packetLp hc hPhase.2.2.2 lam hρ (V i) (X i) (hη i).conj.1.continuous (hη i).conj.2.1
  have hRows' : ∀ i, ∑ j, ‖inner ℂ (P i) (P j)‖ ≤ C :=
    hRows lam hlam σ hσ ζ Φ hPhase c hc ρ hρ hρ1 n V X
      (fun i v => conj (η i v)) col hsep (fun i => (hη i).conj)
  have hb := Submission.Lib.BR3Packet.packet_synthesis_bessel P hC hRows' (WithLp.toLp 2 co)
  calc
    _ = ‖(memLp_scaleSynthesis hPhase.2.2.2 hc lam hρ V X η co hη 2).toLp _‖ ^ 2 := by
      rw [Lp.norm_toLp]
    _ = ‖∑ i, co i • P i‖ ^ 2 := by
      rw [toLp_scaleSynthesis hPhase.2.2.2 hc lam hρ V X η co hη]
    _ ≤ _ := hb

end Submission.Obl.br3_packet_preliminary_rate.SmoothBessel
