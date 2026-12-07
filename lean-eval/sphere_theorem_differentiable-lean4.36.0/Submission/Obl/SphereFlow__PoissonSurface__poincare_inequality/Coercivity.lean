import Mathlib

open Set MeasureTheory
open scoped Topology

namespace Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous positive quadratic field controls the squared norm uniformly on compact sets. -/
lemma compact_dual_coercivity {K : Set E} (hK : IsCompact K)
    {Q : E → (E →L[ℝ] ℝ) →L[ℝ] E} (hQ : ContinuousOn Q K)
    (hpos : ∀ y ∈ K, ∀ l : E →L[ℝ] ℝ, l ≠ 0 → 0 < l (Q y l)) :
    ∃ A : ℝ, 0 < A ∧ ∀ y ∈ K, ∀ l : E →L[ℝ] ℝ, ‖l‖ ^ 2 ≤ A * l (Q y l) := by
  let S : Set (E × (E →L[ℝ] ℝ)) := K ×ˢ Metric.sphere 0 1
  have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hc : ContinuousOn (fun p : E × (E →L[ℝ] ℝ) => p.2 (Q p.1 p.2)) S :=
    continuous_snd.continuousOn.clm_apply
      ((hQ.comp (continuous_fst.continuousOn (s := S)) (fun p hp => hp.1)).clm_apply
        continuous_snd.continuousOn)
  obtain ⟨c, hcpos, hlow⟩ := hS.exists_forall_le' hc (a := (0 : ℝ)) (by
    intro p hp
    apply hpos p.1 hp.1 p.2
    intro hzero
    have := mem_sphere_zero_iff_norm.mp hp.2
    simp [hzero] at this)
  refine ⟨c⁻¹, inv_pos.mpr hcpos, fun y hy l => ?_⟩
  by_cases hl : l = 0
  · simp [hl]
  let v : E →L[ℝ] ℝ := ‖l‖⁻¹ • l
  have hv : v ∈ Metric.sphere 0 1 := mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hl)
  have hmin : c ≤ v (Q y v) := hlow (y, v) ⟨hy, hv⟩
  have hn : ‖l‖ ≠ 0 := norm_ne_zero_iff.mpr hl
  have hscale : ‖l‖ ^ 2 * v (Q y v) = l (Q y l) := by
    simp only [v, ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul]
    field_simp
  have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖l‖)
  rw [hscale] at hmul
  exact (le_mul_inv_iff₀ hcpos).2 (by simpa [mul_comm] using hmul) |>.trans_eq (by ring)

end Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality
