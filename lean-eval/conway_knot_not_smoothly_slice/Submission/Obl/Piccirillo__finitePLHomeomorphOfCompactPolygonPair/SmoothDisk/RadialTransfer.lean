import Mathlib

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk

open Function Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Carry each ray by the linear equivalence and keep its original radial coordinate. -/
private noncomputable def transferRay (L : E ≃L[ℝ] F) (x : E) : F :=
  (‖x‖ / ‖L x‖) • L x

private theorem norm_transferRay (L : E ≃L[ℝ] F) (x : E) : ‖transferRay L x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, transferRay]
  · have hn : ‖L x‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hx (L.injective (h.trans (map_zero L).symm)))
    rw [transferRay, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact div_mul_cancel₀ _ hn

private theorem continuous_transferRay (L : E ≃L[ℝ] F) : Continuous (transferRay L) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    have h : Tendsto (transferRay L) (𝓝 0) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [norm_transferRay, norm_zero] using (continuous_norm.tendsto (0 : E))
    simpa only [ContinuousAt, transferRay, map_zero, norm_zero, smul_zero] using h
  · have hn : ‖L x‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hx (L.injective (h.trans (map_zero L).symm)))
    exact (continuous_norm.continuousAt.div (continuous_norm.comp L.continuous).continuousAt hn).smul
      L.continuous.continuousAt

private theorem transferRay_leftInverse (L : E ≃L[ℝ] F) : LeftInverse (transferRay L.symm) (transferRay L) := by
  intro x
  by_cases hx : x = 0
  · simp [hx, transferRay]
  · have h₁ : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h₂ : 0 < ‖L x‖ := norm_pos_iff.mpr (fun h => hx (L.injective (h.trans (map_zero L).symm)))
    have hinv : L.symm (transferRay L x) = (‖x‖ / ‖L x‖) • x := by
      simp only [transferRay, map_smul, L.symm_apply_apply]
    change (‖transferRay L x‖ / ‖L.symm (transferRay L x)‖) • L.symm (transferRay L x) = x
    rw [norm_transferRay, hinv, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h₁ h₂), smul_smul]
    have hc : ‖x‖ / (‖x‖ / ‖L x‖ * ‖x‖) * (‖x‖ / ‖L x‖) = 1 := by
      field_simp
    rw [hc, one_smul]

/-- Linearly equivalent real normed spaces admit a homeomorphism preserving each radius. -/
theorem norm_preserving_coordinates (L : E ≃L[ℝ] F) : ∃ h : E ≃ₜ F, ∀ x, ‖h x‖ = ‖x‖ :=
  ⟨⟨⟨transferRay L, transferRay L.symm, transferRay_leftInverse L, transferRay_leftInverse L.symm⟩,
    continuous_transferRay L, continuous_transferRay L.symm⟩, norm_transferRay L⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk
