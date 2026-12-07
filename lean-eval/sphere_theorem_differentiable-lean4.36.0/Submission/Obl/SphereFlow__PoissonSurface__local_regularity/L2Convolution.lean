import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.Mollification
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.EuclidAux

open Set MeasureTheory
open scoped Convolution

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

theorem integrable_mollify_integrand {K f : R2 → ℝ}
    (hK : Continuous K) (hKc : HasCompactSupport K)
    (hf : LocallyIntegrable f) (x : R2) :
    Integrable (fun y => f y * K (x - y)) :=
  hKc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf hK x

/-- The pointwise weighted Cauchy--Schwarz bound also applies to an L2 input. -/
theorem mollify_sq_le {K f : R2 → ℝ}
    (hK : Continuous K) (hKc : HasCompactSupport K) (hK0 : ∀ x, 0 ≤ K x)
    (hf : MemLp f 2 volume) (x : R2) :
    mollify volume K f x ^ 2 ≤ (∫ y, K y) * mollify volume K (fun y => f y ^ 2) x := by
  have h1 : Integrable (fun y => K (x - y)) :=
    (hK.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
    (hKc.comp_homeomorph (Homeomorph.subLeft x))
  have h2 := integrable_mollify_integrand hK hKc (hf.locallyIntegrable (by norm_num)) x
  have h3 := integrable_mollify_integrand hK hKc hf.integrable_sq.locallyIntegrable x
  have h := EuclidAux.wcs (μ := volume) (fun y => K (x - y)) f
    (fun y => hK0 _) h1 (by simpa only [mul_comm] using h2)
    (by simpa only [mul_comm] using h3)
  rw [integral_sub_left_eq_self K volume x] at h
  simpa only [mollify, mul_comm] using h

/-- Young's L2 inequality for continuous compactly supported nonnegative kernels. -/
theorem mollify_memLp_and_sq_le {K f : R2 → ℝ}
    (hK : Continuous K) (hKc : HasCompactSupport K) (hK0 : ∀ x, 0 ≤ K x)
    (hf : MemLp f 2 volume) :
    MemLp (mollify volume K f) 2 volume ∧
      ∫ x, mollify volume K f x ^ 2 ≤ (∫ x, K x) ^ 2 * ∫ x, f x ^ 2 := by
  have hKi : Integrable K := hK.integrable_of_hasCompactSupport hKc
  have hfi := hf.integrable_sq
  have hi : Integrable (mollify volume K (fun x => f x ^ 2)) :=
    hfi.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hKi
  have hbound := hi.const_mul (∫ x, K x)
  have hc : Continuous (mollify volume K f) :=
    hKc.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      (hf.locallyIntegrable (by norm_num)) hK
  have hsq : Integrable (fun x => mollify volume K f x ^ 2) := by
    apply hbound.mono' (hc.pow 2).aestronglyMeasurable
    filter_upwards [] with x
    change ‖mollify volume K f x ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mollify_sq_le hK hKc hK0 hf x
  refine ⟨(memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr hsq, ?_⟩
  calc
    ∫ x, mollify volume K f x ^ 2 ≤
        ∫ x, (∫ y, K y) * mollify volume K (fun y => f y ^ 2) x :=
      integral_mono hsq hbound (mollify_sq_le hK hKc hK0 hf)
    _ = (∫ x, K x) ^ 2 * ∫ x, f x ^ 2 := by
      rw [integral_const_mul, mollify_eq_convolution,
        integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hfi hKi]
      simp only [ContinuousLinearMap.mul_apply']
      ring

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
