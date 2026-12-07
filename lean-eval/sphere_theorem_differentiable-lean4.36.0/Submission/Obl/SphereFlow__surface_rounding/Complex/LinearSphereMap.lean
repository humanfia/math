import Mathlib
open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

/-- An entire map fixing zero, whose coordinate at infinity has a simple zero,
is a nonzero scalar multiple of the identity. -/
theorem linear_of_inversion_chart {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hG0 : G 0 = 0)
    {a : ℂ} (ha : HasDerivAt (fun w => (G w⁻¹)⁻¹) a 0) (ha0 : a ≠ 0) :
    ∀ z : ℂ, G z = a⁻¹ * z := by
  let H : ℂ → ℂ := fun w => (G w⁻¹)⁻¹
  have hH0 : H 0 = 0 := by simp [H, hG0]
  have hr : Differentiable ℂ (dslope G 0) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope (by simp)).mpr hG.differentiableOn
  have hcont : ContinuousAt (dslope H 0) 0 :=
    continuousAt_dslope_same.mpr ha.differentiableAt
  have ht : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    simpa only [Metric.cobounded_eq_cocompact] using (tendsto_inv₀_cobounded (α := ℂ))
  have hlim : Tendsto (fun z : ℂ => (dslope H 0 z⁻¹)⁻¹) (cocompact ℂ) (𝓝 a⁻¹) := by
    have h0 : dslope H 0 0 = a := by rw [dslope_same]; exact ha.deriv
    have h := hcont.tendsto.comp ht
    rw [h0] at h
    exact h.inv₀ ha0
  have heq : dslope G 0 =ᶠ[cocompact ℂ] (fun z : ℂ => (dslope H 0 z⁻¹)⁻¹) := by
    filter_upwards [(isCompact_singleton : IsCompact ({0} : Set ℂ)).compl_mem_cocompact]
      with z hz
    have hz0 : z ≠ 0 := hz
    rw [dslope_of_ne G hz0, dslope_of_ne H (inv_ne_zero hz0)]
    simp [slope_def_field, hG0, H, div_eq_mul_inv, mul_comm]
  have hrconst : ∀ z, dslope G 0 z = a⁻¹ := fun z =>
    hr.apply_eq_of_tendsto_cocompact z (hlim.congr' heq.symm)
  intro z
  have h := sub_smul_dslope G 0 z
  rw [sub_zero, hG0, sub_zero, hrconst, smul_eq_mul] at h
  exact h.symm.trans (mul_comm _ _)

end Submission.Obl.SphereFlow__surface_rounding.Complex
