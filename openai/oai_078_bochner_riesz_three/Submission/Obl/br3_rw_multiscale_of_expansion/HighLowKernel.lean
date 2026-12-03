import Mathlib

namespace Submission.Obl.br3_rw_multiscale_of_expansion

open MeasureTheory

/-- The unit-height interval profile. -/
noncomputable def intervalProfile (r : ℝ) : ℝ → ℝ :=
  (Set.Icc (-r) r).indicator (fun _ => 1)

theorem intervalProfile_apply (r u : ℝ) :
    intervalProfile r u = if |u| ≤ r then 1 else 0 := by
  simp only [intervalProfile, Set.indicator_apply, Set.mem_Icc, ← abs_le]

theorem intervalProfile_integrable (r : ℝ) : Integrable (intervalProfile r) := by
  rw [intervalProfile, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

theorem intervalProfile_nonneg (r u : ℝ) : 0 ≤ intervalProfile r u := by
  rw [intervalProfile_apply]
  split_ifs <;> norm_num

theorem integral_intervalProfile {r : ℝ} (hr : 0 ≤ r) :
    ∫ u : ℝ, intervalProfile r u = 2 * r := by
  simp [intervalProfile, Real.volume_real_Icc, hr]
  ring

/-- The physical-space profile used in a high-low decomposition. -/
noncomputable def highLowKernel (ρ K : ℝ) (u : ℝ) : ℝ :=
  intervalProfile (2 * ρ) u - (4 / K) * intervalProfile (K * ρ / 2) u

theorem highLowKernel_integrable (ρ K : ℝ) : Integrable (highLowKernel ρ K) :=
  (intervalProfile_integrable _).sub ((intervalProfile_integrable _).const_mul _)

theorem integral_highLowKernel {ρ K : ℝ} (hρ : 0 ≤ ρ) (hK : 0 < K) :
    ∫ u : ℝ, highLowKernel ρ K u = 0 := by
  change (∫ u : ℝ, intervalProfile (2 * ρ) u -
    (4 / K) * intervalProfile (K * ρ / 2) u) = 0
  rw [integral_sub (intervalProfile_integrable _)
    ((intervalProfile_integrable _).const_mul _), integral_const_mul,
    integral_intervalProfile (by positivity), integral_intervalProfile (by positivity)]
  field_simp [ne_of_gt hK]
  ring

theorem highLowKernel_even (ρ K u : ℝ) : highLowKernel ρ K (-u) = highLowKernel ρ K u := by
  simp only [highLowKernel, intervalProfile_apply, abs_neg]

theorem highLowKernel_eq_zero {ρ K u : ℝ} (hρ : 0 ≤ ρ) (hK : 4 ≤ K)
    (hu : K * ρ / 2 < |u|) : highLowKernel ρ K u = 0 := by
  have hn : ¬ |u| ≤ 2 * ρ := by nlinarith
  simp only [highLowKernel, intervalProfile_apply, ite_eq_right hn, ite_eq_right (not_le.mpr hu),
    mul_zero, sub_zero]

theorem highLowKernel_bound {ρ K u : ℝ} (hK : 4 ≤ K) : |highLowKernel ρ K u| ≤ 1 := by
  have hK0 : 0 < K := by linarith
  have hratio : 0 ≤ 4 / K := by positivity
  have hratio1 : 4 / K ≤ 1 := (div_le_one hK0).mpr hK
  rw [highLowKernel, intervalProfile_apply, intervalProfile_apply]
  split_ifs <;> norm_num <;> rw [abs_le] <;> constructor <;> linarith

theorem integral_abs_highLowKernel_le {ρ K : ℝ} (hρ : 0 ≤ ρ) (hK : 0 < K) :
    ∫ u : ℝ, |highLowKernel ρ K u| ≤ 8 * ρ := by
  have hpoint u : |highLowKernel ρ K u| ≤
      intervalProfile (2 * ρ) u + (4 / K) * intervalProfile (K * ρ / 2) u := by
    calc
      _ ≤ |intervalProfile (2 * ρ) u| + |(4 / K) * intervalProfile (K * ρ / 2) u| :=
        abs_sub _ _
      _ = _ := by
        rw [abs_of_nonneg (intervalProfile_nonneg _ _), abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 4 / K), abs_of_nonneg (intervalProfile_nonneg _ _)]
  have hint : Integrable (fun u => |highLowKernel ρ K u|) := by
    simpa only [Real.norm_eq_abs] using (highLowKernel_integrable ρ K).norm
  calc
    _ ≤ ∫ u : ℝ, intervalProfile (2 * ρ) u + (4 / K) * intervalProfile (K * ρ / 2) u :=
      integral_mono hint
        ((intervalProfile_integrable _).add ((intervalProfile_integrable _).const_mul _)) hpoint
    _ = 8 * ρ := by
      rw [integral_add (intervalProfile_integrable _)
        ((intervalProfile_integrable _).const_mul _), integral_const_mul,
        integral_intervalProfile (by positivity), integral_intervalProfile (by positivity)]
      field_simp [ne_of_gt hK]
      ring

theorem highLowKernel_sq_le_abs {ρ K u : ℝ} (hK : 4 ≤ K) :
    highLowKernel ρ K u ^ 2 ≤ |highLowKernel ρ K u| := by
  have h := highLowKernel_bound (ρ := ρ) (u := u) hK
  nlinarith [sq_abs (highLowKernel ρ K u), abs_nonneg (highLowKernel ρ K u)]

theorem highLowKernel_sq_integrable {ρ K : ℝ} (hK : 4 ≤ K) :
    Integrable (fun u => highLowKernel ρ K u ^ 2) := by
  have hint := highLowKernel_integrable ρ K
  have habs : Integrable (fun u => |highLowKernel ρ K u|) := by
    simpa only [Real.norm_eq_abs] using hint.norm
  apply habs.mono' (hint.aestronglyMeasurable.pow 2)
  exact Filter.Eventually.of_forall fun u => by
    change ‖highLowKernel ρ K u ^ 2‖ ≤ |highLowKernel ρ K u|
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (highLowKernel ρ K u))]
    exact highLowKernel_sq_le_abs (ρ := ρ) (u := u) hK

theorem integral_sq_highLowKernel_le {ρ K : ℝ} (hρ : 0 ≤ ρ) (hK : 4 ≤ K) :
    ∫ u : ℝ, highLowKernel ρ K u ^ 2 ≤ 8 * ρ := by
  have habs : Integrable (fun u => |highLowKernel ρ K u|) := by
    simpa only [Real.norm_eq_abs] using (highLowKernel_integrable ρ K).norm
  exact (integral_mono (highLowKernel_sq_integrable hK) habs
    (fun u => highLowKernel_sq_le_abs hK)).trans
      (integral_abs_highLowKernel_le hρ (by linarith))

end Submission.Obl.br3_rw_multiscale_of_expansion
