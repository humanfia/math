import Mathlib

open Set Filter Asymptotics
open scoped Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

/-- A unit-speed metric curve tangent to a smooth unit supporting function has an actual
vector derivative. This is the local analytic regularity step for metric segments. -/
theorem hasDerivAt_of_unit_support
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {z : ℝ → E} {v : E}
    (hz : z 0 = 0) (hcont : ContinuousAt z 0) (hv : ‖v‖ = 1)
    (hF : HasFDerivAt F (innerSL ℝ v) 0)
    (hnorm : ∀ᶠ t in 𝓝 (0 : ℝ), ‖z t‖ = |t|)
    (hvalue : ∀ᶠ t in 𝓝 (0 : ℝ), F (z t) = F 0 + t) :
    HasDerivAt z v 0 := by
  have hzt : Tendsto z (𝓝 0) (𝓝 0) := by
    change Tendsto z (𝓝 0) (𝓝 (z 0)) at hcont
    rwa [hz] at hcont
  have hO : z =O[𝓝 (0 : ℝ)] (fun t : ℝ => t) := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [hnorm] with t ht
    simp only [ht, one_mul, Real.norm_eq_abs, le_refl]
  have ho : (fun t => F (z t) - F 0 - inner ℝ v (z t)) =o[𝓝 (0 : ℝ)] z := by
    simpa only [Function.comp_def, sub_zero, innerSL_apply_apply] using
      hF.isLittleO.comp_tendsto hzt
  have he : Tendsto (fun t => (t - inner ℝ v (z t)) / t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun t => (F (z t) - F 0 - inner ℝ v (z t)) / t)
        (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      ((ho.trans_isBigO hO).tendsto_div_nhds_zero).mono_left nhdsWithin_le_nhds
    apply h.congr'
    filter_upwards [hvalue.filter_mono nhdsWithin_le_nhds] with t ht
    rw [ht]
    congr 1
    ring
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  have hi : Tendsto (fun t => inner ℝ v (z t) / t) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub he
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hne] with t ht
    field_simp
    ring
  have hsquare : Tendsto (fun t => ‖t⁻¹ • z t - v‖ ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun t => 2 - 2 * (inner ℝ v (z t) / t))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      convert tendsto_const_nhds.sub (tendsto_const_nhds.mul hi) using 1 <;> norm_num
    apply h.congr'
    filter_upwards [hne, hnorm.filter_mono nhdsWithin_le_nhds] with t ht hnt
    have hn : ‖t⁻¹ • z t‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, hnt, inv_mul_cancel₀ (abs_ne_zero.mpr ht)]
    rw [norm_sub_sq_real, hn, hv, real_inner_smul_left, real_inner_comm (z t) v]
    simp only [div_eq_mul_inv]
    ring
  have hnormlim : Tendsto (fun t => ‖t⁻¹ • z t - v‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsquare.sqrt
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [zero_add, hz, sub_zero] using tendsto_iff_norm_sub_tendsto_zero.mpr hnormlim

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
