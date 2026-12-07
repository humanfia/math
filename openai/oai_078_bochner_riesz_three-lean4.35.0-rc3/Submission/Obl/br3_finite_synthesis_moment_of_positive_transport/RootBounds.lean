import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.RootAnalysis

namespace Submission.Obl.br3_finite_synthesis_moment_of_positive_transport

open MeasureTheory Finset
open scoped ContDiff
open br3_restricted_root_packet_bounds

/-- Coefficient energy and exact coefficient-cap bounds give the canonical root
certificates for the synthesized input, uniformly in both finite populations. -/
theorem exists_model_root_bound (R a₀ a₁ A : ℝ) (hR : 0 ≤ R)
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
      ∀ B : ℝ,
      (∀ (cap : Finset (Fin n)) (b a : ℝ), 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
        ∀ (U : Plane →ₗᵢ[ℝ] Plane) (z : Plane),
        (∀ i ∈ cap, V i ∈ capSet U z (lam ^ (-b)) (lam ^ (-a))) →
        (∑ i ∈ cap, ‖co i‖ ^ 2) ≤ B * lam ^ (-(a + b))) →
      ∀ (k : ℕ) (V₀ X₀ : Fin k → Plane) (ψ : Fin k → Plane → ℂ),
      (∀ i j, i ≠ j → ρ ≤ ‖V₀ i - V₀ j‖ ∨ ρ ≤ ‖X₀ i - X₀ j‖) →
      (∀ i, IsRootWindow (ψ i)) →
      (∑ i, (ρ⁻¹ * ‖∫ v, rootPacket lam ρ Φ (V₀ i) (X₀ i) (ψ i) v *
        modelSynthesis Φ lam ρ V X η co v‖) ^ 2) ≤ C * ∑ i, ‖co i‖ ^ 2 ∧
      ∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
      ∀ (U : Plane →ₗᵢ[ℝ] Plane) (z : Plane),
      (∀ i, V₀ i ∈ capSet U z (lam ^ (-b)) (lam ^ (-a))) →
      (∑ i, (ρ⁻¹ * ‖∫ v, rootPacket lam ρ Φ (V₀ i) (X₀ i) (ψ i) v *
        modelSynthesis Φ lam ρ V X η co v‖) ^ 2) ≤ C * B * lam ^ (-(a + b)) := by
  classical
  obtain ⟨Cs, hCs, hSyn⟩ := exists_model_synthesis_bound R a₀ a₁ A hR ha₀ hA J M
  obtain ⟨Cr, hCr, hAna⟩ := exists_root_analysis_constant a₀ a₁ A ha₀ hA
  obtain ⟨K, hK, hCover⟩ := exists_cap_enlargement_constant (101 + R)
  let C : ℝ := Cr * Cs * max 1 K
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCrCs : Cr * Cs ≤ C := by
    dsimp [C]
    exact le_mul_of_one_le_right (mul_nonneg hCr hCs) (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase ρ hρ n V X η co col hsep hη B hcap
    k V₀ X₀ ψ hsep₀ hψ
  have hlam0 : 0 < lam := by linarith
  have hρpos : 0 < ρ := by rw [hρ]; exact Real.rpow_pos_of_pos hlam0 _
  have hcore (co' : Fin n → ℂ) :
      (∑ i, (ρ⁻¹ * ‖∫ v, rootPacket lam ρ Φ (V₀ i) (X₀ i) (ψ i) v *
        modelSynthesis Φ lam ρ V X η co' v‖) ^ 2) ≤ Cr * Cs * ∑ i, ‖co' i‖ ^ 2 := by
    have h1 := hAna lam hlam σ hσ ζ Φ hPhase ρ hρ k V₀ X₀ ψ hsep₀ hψ
      (modelSynthesis Φ lam ρ V X η co')
      (memLp_modelSynthesis hPhase.2.2.2.2.2 lam hρpos V X η co' hη 2)
    have h2 := hSyn lam hlam σ hσ ζ Φ hPhase ρ hρ n V X η co' col hsep hη
    exact h1.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h2 hCr)
  refine ⟨(hcore co).trans (mul_le_mul_of_nonneg_right hCrCs (by positivity)), ?_⟩
  intro b a hb hba ha U z hV₀
  let α := lam ^ (-b)
  let β := lam ^ (-a)
  have hα : 0 < α := Real.rpow_pos_of_pos hlam0 _
  have hβ : 0 < β := Real.rpow_pos_of_pos hlam0 _
  have hρβ : ρ ≤ β := by
    rw [hρ]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hβα : β ≤ α := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  let cap : Finset (Fin n) := univ.filter (fun i =>
    V i ∈ capSet U z (α + (100 + R) * ρ) (β + (100 + R) * ρ))
  let co' : Fin n → ℂ := fun i => if i ∈ cap then co i else 0
  have hEq (i : Fin k) :
      (∫ v, rootPacket lam ρ Φ (V₀ i) (X₀ i) (ψ i) v * modelSynthesis Φ lam ρ V X η co v) =
      ∫ v, rootPacket lam ρ Φ (V₀ i) (X₀ i) (ψ i) v * modelSynthesis Φ lam ρ V X η co' v := by
    simpa only [co', cap, mem_filter, mem_univ, true_and] using
      root_model_pairing_localize Φ lam hρpos V X η co (fun i => (hη i).2.1)
        U z α β (V₀ i) (X₀ i) (ψ i) (hψ i).2.1 (hV₀ i)
  have hEnergy : (∑ i, ‖co' i‖ ^ 2) = ∑ i ∈ cap, ‖co i‖ ^ 2 := by
    calc
      _ = ∑ i ∈ cap, ‖co' i‖ ^ 2 := by
        symm
        exact sum_subset (subset_univ cap) fun i _ hi => by simp [co', hi]
      _ = _ := sum_congr rfl fun i hi => by simp [co', hi]
  have hCapEnergy : (∑ i ∈ cap, ‖co i‖ ^ 2) ≤ K * (B * lam ^ (-(a + b))) := by
    apply hCover V (fun i => ‖co i‖ ^ 2) (fun i => sq_nonneg _)
      U α β (B * lam ^ (-(a + b))) hα.le hβ.le
      (fun s z hs => hcap s b a hb hba ha U z hs) cap z
    have h100 : 0 ≤ 100 + R := by linarith
    have hx : α + (100 + R) * ρ ≤ (101 + R) * α := by
      nlinarith [mul_le_mul_of_nonneg_left (hρβ.trans hβα) h100]
    have hy : β + (100 + R) * ρ ≤ (101 + R) * β := by
      nlinarith [mul_le_mul_of_nonneg_left hρβ h100]
    intro i hi
    have hmem := (mem_filter.mp hi).2
    exact ⟨hmem.1.trans hx, hmem.2.trans hy⟩
  have hE0 : 0 ≤ B * lam ^ (-(a + b)) := by
    have h := hcap ∅ b a hb hba ha U z (by simp)
    simpa only [sum_empty] using h
  simp_rw [hEq]
  calc
    _ ≤ Cr * Cs * ∑ i, ‖co' i‖ ^ 2 := hcore co'
    _ ≤ Cr * Cs * (K * (B * lam ^ (-(a + b)))) := by
      rw [hEnergy]
      exact mul_le_mul_of_nonneg_left hCapEnergy (mul_nonneg hCr hCs)
    _ ≤ C * B * lam ^ (-(a + b)) := by
      dsimp [C]
      calc
        _ = (Cr * Cs * K) * (B * lam ^ (-(a + b))) := by ring
        _ ≤ (Cr * Cs * max 1 K) * (B * lam ^ (-(a + b))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hCr hCs)) hE0
        _ = _ := by ring

end Submission.Obl.br3_finite_synthesis_moment_of_positive_transport
