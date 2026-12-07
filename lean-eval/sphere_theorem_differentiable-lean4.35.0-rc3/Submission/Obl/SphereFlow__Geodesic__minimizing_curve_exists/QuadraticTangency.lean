import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.PositiveQuadratic

open Set Filter Asymptotics
open scoped Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

/-- The supporting-function regularity argument works for any positive definite quadratic
form, independently of the chosen norm on the coordinate space. -/
theorem hasDerivWithinAt_of_quadratic_support
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ u v, B u v = B v u)
    (hpos : ∀ v : E, v ≠ 0 → 0 < B v v)
    {F : E → ℝ} {z : ℝ → E} {v : E} {S : Set ℝ}
    (hz : z 0 = 0) (hcont : ContinuousWithinAt z S 0) (hv : B v v = 1)
    (hF : HasFDerivAt F (B v) 0)
    (hnorm : ∀ᶠ t in 𝓝[S] (0 : ℝ), B (z t) (z t) = t ^ 2)
    (hvalue : ∀ᶠ t in 𝓝[S] (0 : ℝ), F (z t) = F 0 + t) :
    HasDerivWithinAt z v S 0 := by
  obtain ⟨c, hc, hcoerce⟩ := positive_quadratic_coercive B hpos
  have hroot : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hzt : Tendsto z (𝓝[S] 0) (𝓝 0) := by
    change Tendsto z (𝓝[S] 0) (𝓝 (z 0)) at hcont
    rwa [hz] at hcont
  have hO : z =O[𝓝[S] (0 : ℝ)] (fun t : ℝ => t) := by
    rw [isBigO_iff]
    refine ⟨(Real.sqrt c)⁻¹, ?_⟩
    filter_upwards [hnorm] with t ht
    have hsq : (Real.sqrt c * ‖z t‖) ^ 2 ≤ |t| ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc.le, sq_abs, ← ht]
      exact hcoerce (z t)
    have hmul : Real.sqrt c * ‖z t‖ ≤ |t| :=
      (sq_le_sq₀ (mul_nonneg hroot.le (norm_nonneg _)) (abs_nonneg t)).mp hsq
    rw [Real.norm_eq_abs]
    calc
      ‖z t‖ = (Real.sqrt c)⁻¹ * (Real.sqrt c * ‖z t‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hroot.ne', one_mul]
      _ ≤ (Real.sqrt c)⁻¹ * |t| :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hroot.le)
  have ho : (fun t => F (z t) - F 0 - B v (z t)) =o[𝓝[S] (0 : ℝ)] z := by
    simpa only [Function.comp_def, sub_zero] using hF.isLittleO.comp_tendsto hzt
  have hl : 𝓝[S \ {0}] (0 : ℝ) ≤ 𝓝[S] 0 := nhdsWithin_mono 0 sdiff_subset
  have herr : Tendsto (fun t => (t - B v (z t)) / t) (𝓝[S \ {0}] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun t => (F (z t) - F 0 - B v (z t)) / t)
        (𝓝[S \ {0}] (0 : ℝ)) (𝓝 0) :=
      ((ho.trans_isBigO hO).tendsto_div_nhds_zero).mono_left hl
    apply h.congr'
    filter_upwards [hvalue.filter_mono hl] with t ht
    rw [ht]
    congr 1
    ring
  have hne : ∀ᶠ t in 𝓝[S \ {0}] (0 : ℝ), t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ht.2
  have hi : Tendsto (fun t => B v (z t) / t) (𝓝[S \ {0}] (0 : ℝ)) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub herr
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hne] with t ht
    field_simp
    ring
  let u : ℝ → E := fun t => t⁻¹ • z t - v
  have hquad : Tendsto (fun t => B (u t) (u t)) (𝓝[S \ {0}] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun t => 2 - 2 * (B v (z t) / t))
        (𝓝[S \ {0}] (0 : ℝ)) (𝓝 0) := by
      convert tendsto_const_nhds.sub (tendsto_const_nhds.mul hi) using 1 <;> norm_num
    apply h.congr'
    filter_upwards [hne, hnorm.filter_mono hl] with t ht hnt
    simp only [u, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [hB (z t) v, hnt, hv]
    field_simp
    ring
  have hsq : Tendsto (fun t => ‖u t‖ ^ 2) (𝓝[S \ {0}] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero (fun t => sq_nonneg ‖u t‖)
      (fun t => (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hcoerce (u t)))
    simpa only [zero_div] using hquad.div_const c
  have hn : Tendsto (fun t => ‖u t‖) (𝓝[S \ {0}] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsq.sqrt
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope : slope z (0 : ℝ) = fun t => t⁻¹ • z t := by
    funext t
    rw [slope_def_module, hz, sub_zero, sub_zero]
  rw [hslope]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn


/-- The two-sided form of the quadratic supporting-function criterion. -/
theorem hasDerivAt_of_quadratic_support
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ u v, B u v = B v u)
    (hpos : ∀ v : E, v ≠ 0 → 0 < B v v)
    {F : E → ℝ} {z : ℝ → E} {v : E}
    (hz : z 0 = 0) (hcont : ContinuousAt z 0) (hv : B v v = 1)
    (hF : HasFDerivAt F (B v) 0)
    (hnorm : ∀ᶠ t in 𝓝 (0 : ℝ), B (z t) (z t) = t ^ 2)
    (hvalue : ∀ᶠ t in 𝓝 (0 : ℝ), F (z t) = F 0 + t) :
    HasDerivAt z v 0 := by
  exact (hasDerivWithinAt_univ).mp
    (hasDerivWithinAt_of_quadratic_support B hB hpos (S := univ) hz hcont.continuousWithinAt
      hv hF (by simpa using hnorm) (by simpa using hvalue))

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
