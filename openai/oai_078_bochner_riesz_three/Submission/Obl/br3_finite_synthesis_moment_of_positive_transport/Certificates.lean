import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.RootBounds

namespace Submission.Obl.br3_finite_synthesis_moment_of_positive_transport

open MeasureTheory
open scoped ContDiff
open br3_restricted_root_packet_bounds

/-- The three coefficient certificates transfer to the canonical root
certificates of the explicit finite synthesis. -/
theorem exists_model_root_certificates (R a₀ a₁ A B : ℝ) (hR : 0 ≤ R)
    (ha₀ : 0 < a₀) (hA : 1 ≤ A) (hB : 0 ≤ B) (J : ℕ) (M : ℕ → ℝ) :
    ∃ B₁ : ℝ, 1 ≤ B₁ ∧ ∀ lam : ℝ, 2 ≤ lam →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      IsRootPhase a₀ a₁ A σ ζ Φ →
      ∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) →
      ∀ (n : ℕ) (V X : Fin n → Plane) (η : Fin n → Plane → ℂ)
        (co : Fin n → ℂ) (col : Fin n → Fin J),
      (∀ i j, i ≠ j → col i = col j →
        ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖) →
      (∀ i, IsModelWindow R M (η i)) →
      ∀ s : ℝ, 0 < s →
      (∑ i, ‖co i‖ ^ 2) ≤ B * s →
      (∑ i, ‖co i‖ ^ 2) ^ ((3 : ℝ) / 2) ≤ B * s →
      (∀ (cap : Finset (Fin n)) (b a : ℝ), 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
        ∀ (U : Plane →ₗᵢ[ℝ] Plane) (z : Plane),
        (∀ i ∈ cap, V i ∈ capSet U z (lam ^ (-b)) (lam ^ (-a))) →
        (∑ i ∈ cap, ‖co i‖ ^ 2) ≤ B * lam ^ (-(a + b))) →
      MemLp (modelSynthesis Φ lam ρ V X η co) 2 volume ∧
      eLpNorm (modelSynthesis Φ lam ρ V X η co) 2 volume ^ (3 : ℕ) ≤
        ENNReal.ofReal (B₁ * s) ∧
      ∀ (k : ℕ) (V₀ X₀ : Fin k → Plane) (ψ : Fin k → Plane → ℂ),
      (∀ i j, i ≠ j → ρ ≤ ‖V₀ i - V₀ j‖ ∨ ρ ≤ ‖X₀ i - X₀ j‖) →
      (∀ i, IsRootWindow (ψ i)) →
      (∑ i, (ρ⁻¹ * ‖∫ v, rootPacket lam ρ Φ (V₀ i) (X₀ i) (ψ i) v *
        modelSynthesis Φ lam ρ V X η co v‖) ^ 2) ≤ B₁ * s ∧
      ∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
      ∀ (U : Plane →ₗᵢ[ℝ] Plane) (z : Plane),
      (∀ i, V₀ i ∈ capSet U z (lam ^ (-b)) (lam ^ (-a))) →
      (∑ i, (ρ⁻¹ * ‖∫ v, rootPacket lam ρ Φ (V₀ i) (X₀ i) (ψ i) v *
        modelSynthesis Φ lam ρ V X η co v‖) ^ 2) ≤ B₁ * lam ^ (-(a + b)) := by
  obtain ⟨Cs, hCs, hSyn⟩ := exists_model_synthesis_bound R a₀ a₁ A hR ha₀ hA J M
  obtain ⟨Cr, hCr, hRoot⟩ := exists_model_root_bound R a₀ a₁ A hR ha₀ hA J M
  let B₁ : ℝ := max 1 (max (Cs ^ ((3 : ℝ) / 2) * B) (Cr * B))
  have hBs : Cs ^ ((3 : ℝ) / 2) * B ≤ B₁ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hBr : Cr * B ≤ B₁ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B₁, le_max_left _ _, ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase ρ hρ n V X η co col hsep hη s hs htotal hnorm hcap
  have hρpos : 0 < ρ := by
    rw [hρ]
    exact Real.rpow_pos_of_pos (by linarith) _
  let f := modelSynthesis Φ lam ρ V X η co
  have hf : MemLp f 2 volume := memLp_modelSynthesis hPhase.2.2.2.2.2 lam hρpos V X η co hη 2
  have hnorm2 := hSyn lam hlam σ hσ ζ Φ hPhase ρ hρ n V X η co col hsep hη
  have hE : 0 ≤ ∑ i, ‖co i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnorm3 : (eLpNorm f 2 volume).toReal ^ 3 ≤ B₁ * s := by
    have hr := Real.rpow_le_rpow (sq_nonneg (eLpNorm f 2 volume).toReal)
      hnorm2 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hleft : ((eLpNorm f 2 volume).toReal ^ 2) ^ ((3 : ℝ) / 2) =
        (eLpNorm f 2 volume).toReal ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ENNReal.toReal_nonneg]
      norm_num
    rw [hleft, Real.mul_rpow hCs hE] at hr
    calc
      _ ≤ Cs ^ ((3 : ℝ) / 2) * (∑ i, ‖co i‖ ^ 2) ^ ((3 : ℝ) / 2) := hr
      _ ≤ Cs ^ ((3 : ℝ) / 2) * (B * s) :=
        mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hCs _)
      _ ≤ B₁ * s := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hBs hs.le
  refine ⟨hf, ?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal (ENNReal.pow_ne_top hf.eLpNorm_ne_top), ENNReal.toReal_pow]
    exact ENNReal.ofReal_le_ofReal hnorm3
  · intro k V₀ X₀ ψ hsep₀ hψ
    obtain ⟨ht, hc⟩ := hRoot lam hlam σ hσ ζ Φ hPhase ρ hρ n V X η co col hsep hη B hcap
      k V₀ X₀ ψ hsep₀ hψ
    refine ⟨ht.trans ?_, ?_⟩
    · calc
        Cr * ∑ i, ‖co i‖ ^ 2 ≤ Cr * (B * s) := mul_le_mul_of_nonneg_left htotal hCr
        _ ≤ B₁ * s := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hBr hs.le
    · intro b a hb hba ha U z hV₀
      exact (hc b a hb hba ha U z hV₀).trans
        (mul_le_mul_of_nonneg_right hBr (Real.rpow_nonneg (by linarith) _))

end Submission.Obl.br3_finite_synthesis_moment_of_positive_transport
