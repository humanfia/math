import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.Atoms

namespace Submission.Obl.br3_finite_synthesis_moment_of_positive_transport

open MeasureTheory
open scoped ContDiff ComplexConjugate
open br3_restricted_root_packet_bounds (IsRootPhase)
open br3_restricted_root_packet_bounds.GramDecay

/-- Uniform synthesis Bessel for the model window class. The constant is fixed
before the frequency, phase, sites, windows, and coefficients. -/
theorem exists_model_synthesis_bound (R a₀ a₁ A : ℝ) (hR : 0 ≤ R)
    (ha₀ : 0 < a₀) (hA : 1 ≤ A) (J : ℕ) (M : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 2 ≤ lam →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      IsRootPhase a₀ a₁ A σ ζ Φ →
      ∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) →
      ∀ (n : ℕ) (V X : Fin n → Plane) (η : Fin n → Plane → ℂ)
        (co : Fin n → ℂ) (col : Fin n → Fin J),
      (∀ i j, i ≠ j → col i = col j →
        ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖) →
      (∀ i, IsModelWindow R M (η i)) →
      (eLpNorm (modelSynthesis Φ lam ρ V X η co) 2 volume).toReal ^ 2 ≤
        C * ∑ i, ‖co i‖ ^ 2 := by
  obtain ⟨D, hD, hGram⟩ := Packet.norm_packet_gram_le a₀ A R M 3 ha₀ hA
  refine ⟨J * (D * (800 * (8 * (2 * R) + 2) ^ 2)), by positivity, ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase ρ hρ n V X η co col hsep hη
  have hlam0 : 0 < lam := by linarith
  have hρpos : 0 < ρ := by rw [hρ]; exact Real.rpow_pos_of_pos hlam0 _
  have hρ1 : ρ ≤ 1 := by
    rw [hρ]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hρsq : ρ ^ 2 = lam⁻¹ := by
    rw [hρ, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam0.le]
    norm_num [Real.rpow_neg_one]
  have hfreq : lam * ρ = ρ⁻¹ := by
    apply mul_right_cancel₀ hρpos.ne'
    rw [inv_mul_cancel₀ hρpos.ne']
    nlinarith [mul_inv_cancel₀ hlam0.ne']
  let P : Fin n → Lp ℂ 2 (volume : Measure Plane) := fun i =>
    Packet.packetLp (c := (1 / 2 : ℝ)) (by constructor <;> norm_num) hPhase.2.2.2.2.2 lam hρpos
      (V i) (X i) (hη i).conj.1.continuous (hη i).conj.2.1
  have hgram : ∀ i j, ‖inner ℂ (P i) (P j)‖ ≤
      if ‖V i - V j‖ ≤ (2 * R) * ρ then
        D / (1 + ‖X i - X j‖ / ρ) ^ (0 + 3) else 0 := by
    intro i j
    have heq : inner ℂ (P i) (P j) = ∫ v,
        conj (Packet.packet Φ lam (1 / 2) ρ (V i) (X i) (fun v => conj (η i v)) v) *
          Packet.packet Φ lam (1 / 2) ρ (V j) (X j) (fun v => conj (η j v)) v :=
      Packet.inner_packetLp_packetLp (c := (1 / 2 : ℝ))
        (by constructor <;> norm_num) hPhase.2.2.2.2.2 lam hρpos
        (V i) (X i) (V j) (X j) (hη i).conj.1.continuous (hη j).conj.1.continuous
        (hη i).conj.2.1 (hη j).conj.2.1
    rw [heq]
    have hg := hGram σ hσ ζ Φ hPhase.2.1
      (fun v p u => (hPhase.2.2.2.1 v p u).1) hPhase.2.2.2.2.1 hPhase.2.2.2.2.2
      (1 / 2) (by constructor <;> norm_num)
      (fun v => conj (η i v)) (fun v => conj (η j v))
      (hη i).conj.1 (hη j).conj.1 (hη i).conj.2.1 (hη j).conj.2.1
      (hη i).conj.2.2 (hη j).conj.2.2
      lam ρ (V i) (X i) (V j) (X j) hlam0 hρpos hρ1
    simpa only [hfreq, div_eq_mul_inv, mul_comm ρ⁻¹, inv_pow, Nat.zero_add] using hg
  have hb := colored_synthesis_bessel V X col P hρpos (by positivity) hD hsep 0 hgram
    (WithLp.toLp 2 co)
  calc
    _ = ‖(memLp_modelSynthesis hPhase.2.2.2.2.2 lam hρpos V X η co hη 2).toLp _‖ ^ 2 := by
      rw [Lp.norm_toLp]
    _ = ‖∑ i, co i • P i‖ ^ 2 := by
      rw [toLp_modelSynthesis hPhase.2.2.2.2.2 lam hρpos V X η co hη]
    _ ≤ _ := by simpa only [Fintype.card_fin] using hb

end Submission.Obl.br3_finite_synthesis_moment_of_positive_transport
