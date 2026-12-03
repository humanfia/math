import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet
import Submission.Obl.br3_restricted_root_packet_bounds.Assembly

namespace Submission.Obl.br3_restricted_root_packet_bounds

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

/-- The unnormalized root test kernel in the frozen statement. -/
noncomputable def canonicalRootWindow (Φ : ℝ → Plane → Plane → ℝ) (lam ρ : ℝ)
    (V X : Plane) (ψ : Plane → ℂ) (v : Plane) : ℂ :=
  Complex.exp (Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)) * ψ (ρ⁻¹ • (v - V))

theorem packet_eq_inv_mul_conj_window (Φ : ℝ → Plane → Plane → ℝ) (lam ρ : ℝ)
    (V X : Plane) (ψ : Plane → ℂ) (v : Plane) :
    GramDecay.Packet.packet Φ lam (1 / 2) ρ V X ψ v =
      (ρ⁻¹ : ℂ) * conj (canonicalRootWindow Φ lam ρ V X ψ v) := by
  simp only [GramDecay.Packet.packet, canonicalRootWindow, map_mul, ← Complex.exp_conj,
    Complex.conj_I, Complex.conj_ofReal, neg_mul]
  ring

theorem raw_gram_eq_packet_gram (Φ : ℝ → Plane → Plane → ℝ) (lam : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (V X V' X' : Plane) (ψ ψ' : Plane → ℂ) :
    (∫ v, canonicalRootWindow Φ lam ρ V X ψ v *
      conj (canonicalRootWindow Φ lam ρ V' X' ψ' v)) =
        (ρ ^ 2 : ℂ) * ∫ v,
          conj (GramDecay.Packet.packet Φ lam (1 / 2) ρ V X ψ v) *
            GramDecay.Packet.packet Φ lam (1 / 2) ρ V' X' ψ' v := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  dsimp only
  rw [packet_eq_inv_mul_conj_window, packet_eq_inv_mul_conj_window]
  simp only [map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_conj]
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  push_cast
  field_simp

/-- Uniform raw root Gram decay. The constant precedes all phases,
windows, sites and frequencies, and depends only on the fixed phase class. -/
theorem exists_root_raw_gram_bound (a₀ A : ℝ) (ha₀ : 0 < a₀) (hA : 1 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      ContDiff ℝ ∞ (Function.uncurry ζ) →
      (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u) →
      (∀ k q, ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤
        A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) →
      (∀ c ∈ Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) →
      ∀ (ψ ψ' : Plane → ℂ), ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ ψ' →
      (∀ z, ψ z ≠ 0 → ‖z‖ ≤ 100) → (∀ z, ψ' z ≠ 0 → ‖z‖ ≤ 100) →
      (∀ k z, ‖iteratedFDeriv ℝ k ψ z‖ ≤ (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10) →
      (∀ k z, ‖iteratedFDeriv ℝ k ψ' z‖ ≤ (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10) →
      ∀ (lam ρ : ℝ) (V X V' X' : Plane), 0 < lam → 0 < ρ → ρ ≤ 1 → lam * ρ ^ 2 = 1 →
        ‖∫ v, canonicalRootWindow Φ lam ρ V X ψ v *
          conj (canonicalRootWindow Φ lam ρ V' X' ψ' v)‖ ≤
          if ‖V - V'‖ ≤ 200 * ρ then
            ρ ^ 2 * D / (1 + ‖X - X'‖ / ρ) ^ 3 else 0 := by
  obtain ⟨D, hD, hGram⟩ := GramDecay.Packet.norm_packet_gram_le a₀ A 100
    (fun k => (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10) 3 ha₀ hA
  refine ⟨D, hD, ?_⟩
  intro σ hσ ζ Φ hζ hdef hG hgrad ψ ψ' hψ hψ' hs hs' hB hB' lam ρ V X V' X'
    hlam hρ hρ1 hscale
  have hg := hGram σ hσ ζ Φ hζ hdef hG hgrad (1 / 2) (by constructor <;> norm_num)
    ψ ψ' hψ hψ' hs hs' hB hB' lam ρ V X V' X' hlam hρ hρ1
  have hfreq : lam * ρ = ρ⁻¹ := by
    apply (mul_right_cancel₀ hρ.ne')
    rw [inv_mul_cancel₀ hρ.ne']
    nlinarith only [hscale]
  rw [hfreq] at hg
  rw [raw_gram_eq_packet_gram Φ lam hρ V X V' X' ψ ψ', norm_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  calc
    _ ≤ ρ ^ 2 * (if ‖V - V'‖ ≤ 2 * (100 : ℝ) * ρ then
        D * ((1 + ρ⁻¹ * ‖X - X'‖)⁻¹) ^ 3 else 0) :=
      mul_le_mul_of_nonneg_left hg (sq_nonneg ρ)
    _ = _ := by
      norm_num only [show (2 : ℝ) * 100 = 200 by norm_num]
      split_ifs <;> simp only [mul_zero, div_eq_mul_inv, mul_comm ρ⁻¹, inv_pow] <;> ring

/-- The pairwise Gram hypothesis consumed by the complete root assembly. -/
theorem exists_RootGramBound (a₀ a₁ A : ℝ) (ha₀ : 0 < a₀) (hA : 1 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ RootGramBound a₀ a₁ A D := by
  obtain ⟨D, hD, hGram⟩ := exists_root_raw_gram_bound a₀ A ha₀ hA
  refine ⟨D, hD, ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase ρ hρ V₁ V₂ X₁ X₂ ψ₁ ψ₂ hψ₁ hψ₂
  obtain ⟨hΦ, hζ, hsym, hdef, hG, hgrad⟩ := hPhase
  have hlam0 : 0 < lam := by linarith
  have hρpos : 0 < ρ := by rw [hρ]; exact Real.rpow_pos_of_pos hlam0 _
  have hρ1 : ρ ≤ 1 := by
    rw [hρ]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hρsq : ρ ^ 2 = lam⁻¹ := by
    rw [hρ, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam0.le]
    norm_num [Real.rpow_neg_one]
  have hscale : lam * ρ ^ 2 = 1 := by rw [hρsq, mul_inv_cancel₀ hlam0.ne']
  simpa only [rootPacket, canonicalRootWindow] using
    hGram σ hσ ζ Φ hζ (fun v p u => (hdef v p u).1) hG hgrad ψ₁ ψ₂
      hψ₁.1 hψ₂.1 hψ₁.2.1 hψ₂.2.1 hψ₁.2.2 hψ₂.2.2
      lam ρ V₁ X₁ V₂ X₂ hlam0 hρpos hρ1 hscale

end Submission.Obl.br3_restricted_root_packet_bounds
