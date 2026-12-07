import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.SobolevMollification

open Set MeasureTheory Filter
open scoped Topology Convolution

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.EuclidAux

theorem mollify_error_of_fderiv_bound {ψ : R2 → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ ψ x‖ ≤ L)
    {ε : ℝ} (hε : 0 < ε) (x : R2) :
    |mollify volume (mollA ε) ψ x - ψ x| ≤ 2 * L * ε := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hs : Function.support (mollA ε) ⊆ Metric.ball 0 (2*ε) :=
    (subset_tsupport _).trans ((mollA_tsupport hε).trans
      (Metric.closedBall_subset_ball (by linarith)))
  have hlocal (y : R2) (hy : y ∈ Metric.ball x (2*ε)) : dist (ψ y) (ψ x) ≤ 2*L*ε := by
    have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hψ.differentiable (by simp) z) (fun z _ => hL z)
      convex_univ (mem_univ x) (mem_univ y)
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [dist_eq_norm]
    calc
      _ ≤ L * ‖y-x‖ := hh
      _ ≤ L * (2*ε) := mul_le_mul_of_nonneg_left hy.le hL0
      _ = _ := by ring
  have hh := dist_convolution_le (show 0 ≤ 2*L*ε by positivity) hs
    (mollA_nonneg ε) (mollA_integral hε) hψ.continuous.aestronglyMeasurable hlocal
  simpa only [convolution_lsmul_swap, smul_eq_mul, mul_comm, mollify,
    dist_eq_norm, Real.norm_eq_abs] using hh

set_option maxHeartbeats 20000000 in
/-- Pairing symmetry converts a uniform derivative bound on the mollifications
into an L2 Cauchy estimate, without assuming a pointwise representative. -/
theorem mollify_difference_sq_bound {u : R2 → ℝ}
    (hu : MemLp u 2 volume) (huc : HasCompactSupport u)
    {ε δ L : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hεD : ∀ x, ‖fderiv ℝ (mollify volume (mollA ε) u) x‖ ≤ L)
    (hδD : ∀ x, ‖fderiv ℝ (mollify volume (mollA δ) u) x‖ ≤ L) :
    (∫ x, (mollify volume (mollA ε) u x - mollify volume (mollA δ) u x)^2) ≤
      4 * L * (ε+δ) * ∫ x, |u x| := by
  let v := mollify volume (mollA ε) u
  let w := mollify volume (mollA δ) u
  let d : R2 → ℝ := fun x => v x - w x
  have hv : ContDiff ℝ (⊤ : ℕ∞) v :=
    contDiff_mollify (mollA_smooth ε) (mollA_hcs hε) (hu.locallyIntegrable (by norm_num))
  have hw : ContDiff ℝ (⊤ : ℕ∞) w :=
    contDiff_mollify (mollA_smooth δ) (mollA_hcs hδ) (hu.locallyIntegrable (by norm_num))
  have hvc : HasCompactSupport v := by
    have h := huc.convolution (μ := volume) (ContinuousLinearMap.mul ℝ ℝ) (mollA_hcs hε)
    exact h
  have hwc : HasCompactSupport w := by
    have h := huc.convolution (μ := volume) (ContinuousLinearMap.mul ℝ ℝ) (mollA_hcs hδ)
    exact h
  have hd : ContDiff ℝ (⊤ : ℕ∞) d := hv.sub hw
  have hdc : HasCompactSupport d := hvc.sub hwc
  have hdD (x : R2) : ‖fderiv ℝ d x‖ ≤ 2*L := by
    rw [fderiv_fun_sub (hv.differentiable (by simp) x) (hw.differentiable (by simp) x)]
    exact (norm_sub_le _ _).trans (by linarith only [hεD x, hδD x])
  have huI := integrable_of_memLp_compact hu huc
  have hup (a : ℝ) (ha : 0 < a) : Integrable (fun x => u x * mollify volume (mollA a) d x) :=
    integrable_partial_test huI.locallyIntegrable
      (contDiff_mollify (mollA_smooth a) (mollA_hcs ha) hd.continuous.locallyIntegrable).continuous
      (by
        have h := hdc.convolution (μ := volume) (ContinuousLinearMap.mul ℝ ℝ) (mollA_hcs ha)
        exact h)
  have hid : (∫ x, d x ^ 2) =
      ∫ x, u x * (mollify volume (mollA ε) d x - mollify volume (mollA δ) d x) := by
    have heq : (fun x => d x ^ 2) = fun x => v x * d x - w x * d x := by
      funext x; dsimp [d]; ring
    rw [heq, integral_sub (integrable_smooth_mul_compact hv hd hdc)
      (integrable_smooth_mul_compact hw hd hdc)]
    rw [mollify_pairing huI (mollA_smooth ε).continuous (mollA_hcs hε) (mollA_even ε)
      hd.continuous hdc, mollify_pairing huI (mollA_smooth δ).continuous
      (mollA_hcs hδ) (mollA_even δ) hd.continuous hdc]
    rw [← integral_sub (hup ε hε) (hup δ hδ)]
    congr 1
    funext x
    ring
  have hpt (x : R2) : |mollify volume (mollA ε) d x - mollify volume (mollA δ) d x| ≤
      4*L*(ε+δ) := by
    have h₁ := mollify_error_of_fderiv_bound hd hdD hε x
    have h₂ := mollify_error_of_fderiv_bound hd hdD hδ x
    have h₃ := abs_sub_le (mollify volume (mollA ε) d x) (d x) (mollify volume (mollA δ) d x)
    rw [abs_sub_comm (d x)] at h₃
    linarith only [h₁, h₂, h₃]
  have hInt : Integrable (fun x => |u x| * (4*L*(ε+δ))) := by
    simpa only [Real.norm_eq_abs] using huI.norm.mul_const (4*L*(ε+δ))
  change (∫ x, d x^2) ≤ _
  rw [hid]
  calc
    _ ≤ |∫ x, u x * (mollify volume (mollA ε) d x - mollify volume (mollA δ) d x)| := le_abs_self _
    _ ≤ ∫ x, |u x| * (4*L*(ε+δ)) := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le hInt
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hpt x) (abs_nonneg _)
    _ = _ := by rw [integral_mul_const]; ring

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
