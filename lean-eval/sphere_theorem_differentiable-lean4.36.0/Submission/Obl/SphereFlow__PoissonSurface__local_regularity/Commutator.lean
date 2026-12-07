import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.L2Convolution

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.EuclidAux

/-- The differentiated coefficient commutator is an integral against the
difference of the coefficient at the two points. No derivative of the input
function is needed. -/
theorem fderiv_mollify_commutator {K c f : R2 → ℝ}
    (hK : ContDiff ℝ (⊤ : ℕ∞) K) (hKc : HasCompactSupport K)
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hf : LocallyIntegrable f) (x v : R2) :
    fderiv ℝ (fun z => c z * mollify volume K f z -
        mollify volume K (fun y => c y * f y) z) x v =
      ∫ y, f y * (fderiv ℝ c x v * K (x - y) +
        (c x - c y) * fderiv ℝ K (x - y) v) := by
  have hcf : LocallyIntegrable (fun y => c y * f y) := by
    simpa only [mul_comm] using hf.mul_continuous hc.continuous
  have hs := contDiff_mollify hK hKc hf
  have hsc := contDiff_mollify hK hKc hcf
  have hDK : Continuous (fun y => fderiv ℝ K y v) :=
    (hK.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDKc := hKc.fderiv_apply ℝ v
  have hI := integrable_mollify_integrand hK.continuous hKc hf x
  have hJ := integrable_mollify_integrand hDK hDKc hf x
  have hC := integrable_mollify_integrand hDK hDKc hcf x
  rw [fderiv_fun_sub ((hc.mul hs).differentiable (by simp) x)
      (hsc.differentiable (by simp) x),
    fderiv_fun_mul (hc.differentiable (by simp) x) (hs.differentiable (by simp) x)]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_mollify hK hKc hf, fderiv_mollify hK hKc hcf]
  have heq : (fun y => f y * (fderiv ℝ c x v * K (x - y) +
      (c x - c y) * fderiv ℝ K (x - y) v)) =
      (fun y => fderiv ℝ c x v * (f y * K (x - y)) +
        c x * (f y * fderiv ℝ K (x - y) v) -
        (c y * f y) * fderiv ℝ K (x - y) v) := by
    funext y
    ring
  have hI' : Integrable (fun y => fderiv ℝ c x v * (f y * K (x - y))) :=
    hI.const_mul _
  have hJ' : Integrable (fun y => c x * (f y * fderiv ℝ K (x - y) v)) :=
    hJ.const_mul _
  have hIJ : Integrable (fun y => fderiv ℝ c x v * (f y * K (x - y)) +
      c x * (f y * fderiv ℝ K (x - y) v)) := hI'.add hJ'
  rw [heq, integral_sub hIJ hC, integral_add hI' hJ',
    integral_const_mul, integral_const_mul]
  simp only [mollify]
  ring

/-- A scale-independent pointwise bound for the differentiated commutator. -/
theorem abs_fderiv_mollify_commutator_le {ε : ℝ} (hε : 0 < ε)
    {c f : R2 → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    (hf : MemLp f 2 volume) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ c x‖ ≤ L)
    (x v : R2) :
    |fderiv ℝ (fun z => c z * mollify volume (mollA ε) f z -
        mollify volume (mollA ε) (fun y => c y * f y) z) x v| ≤
      L * ‖v‖ * mollify volume (fK ε) (fun y => |f y|) x := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hlip (y : R2) : |c x - c y| ≤ L * ‖x - y‖ := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hc.differentiable (by simp) z) (fun z _ => hL z)
      convex_univ (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs] using h
  have hkernel (y : R2) :
      |fderiv ℝ c x v * mollA ε (x - y) +
        (c x - c y) * fderiv ℝ (mollA ε) (x - y) v| ≤
      L * ‖v‖ * fK ε (x - y) := by
    have hdc : |fderiv ℝ c x v| ≤ L * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ c x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg v))
    have hdK : |fderiv ℝ (mollA ε) (x - y) v| ≤
        ‖fderiv ℝ (mollA ε) (x - y)‖ * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      exact (fderiv ℝ (mollA ε) (x - y)).le_opNorm v
    calc
      _ ≤ |fderiv ℝ c x v| * mollA ε (x - y) +
          |c x - c y| * |fderiv ℝ (mollA ε) (x - y) v| := by
        simpa only [abs_mul, abs_of_nonneg (mollA_nonneg ε (x - y))] using
          abs_add_le (fderiv ℝ c x v * mollA ε (x - y))
            ((c x - c y) * fderiv ℝ (mollA ε) (x - y) v)
      _ ≤ L * ‖v‖ * mollA ε (x - y) +
          (L * ‖x - y‖) * (‖fderiv ℝ (mollA ε) (x - y)‖ * ‖v‖) := by
        exact add_le_add (mul_le_mul_of_nonneg_right hdc (mollA_nonneg _ _))
          (mul_le_mul (hlip y) hdK (abs_nonneg _) (mul_nonneg hL0 (norm_nonneg _)))
      _ = _ := by simp only [fK]; ring
  have hfabs : LocallyIntegrable (fun y => |f y|) := by
    simpa only [Real.norm_eq_abs] using hf.norm.locallyIntegrable (by norm_num)
  have hI := (integrable_mollify_integrand (fK_continuous ε) (fK_hcs hε) hfabs x).const_mul
    (L * ‖v‖)
  rw [fderiv_mollify_commutator (mollA_smooth ε) (mollA_hcs hε) hc
    (hf.locallyIntegrable (by norm_num))]
  calc
    _ ≤ ∫ y, (L * ‖v‖) * (|f y| * fK ε (x - y)) := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le hI
      filter_upwards [] with y
      rw [Real.norm_eq_abs, abs_mul]
      calc
        _ ≤ |f y| * (L * ‖v‖ * fK ε (x - y)) :=
          mul_le_mul_of_nonneg_left (hkernel y) (abs_nonneg _)
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; rfl

/-- The differentiated commutator is bounded on L2 uniformly in the smoothing
scale. This is the estimate used on the weak gradient in the elliptic equation. -/
theorem fderiv_mollify_commutator_memLp_and_sq_le {ε : ℝ} (hε : 0 < ε)
    {c f : R2 → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    (hf : MemLp f 2 volume) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ c x‖ ≤ L)
    (v : R2) :
    let r := fun x => fderiv ℝ (fun z => c z * mollify volume (mollA ε) f z -
      mollify volume (mollA ε) (fun y => c y * f y) z) x v
    MemLp r 2 volume ∧
      ∫ x, r x ^ 2 ≤ (Acst + 1) ^ 2 * L ^ 2 * ‖v‖ ^ 2 * ∫ x, f x ^ 2 := by
  dsimp only
  let r := fun x => fderiv ℝ (fun z => c z * mollify volume (mollA ε) f z -
    mollify volume (mollA ε) (fun y => c y * f y) z) x v
  change MemLp r 2 volume ∧ _
  have hfabs : MemLp (fun y => |f y|) 2 volume := by
    simpa only [Real.norm_eq_abs] using hf.norm
  obtain ⟨hKf, hKbound⟩ := mollify_memLp_and_sq_le
    (fK_continuous ε) (fK_hcs hε) (fK_nonneg ε) hfabs
  have hloc := hf.locallyIntegrable (by norm_num)
  have hcloc : LocallyIntegrable (fun y => c y * f y) := by
    simpa only [mul_comm] using hloc.mul_continuous hc.continuous
  have hsm := (hc.mul (contDiff_mollify (mollA_smooth ε) (mollA_hcs hε) hloc)).sub
    (contDiff_mollify (mollA_smooth ε) (mollA_hcs hε) hcloc)
  have hr : Continuous r := (hsm.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdom : Integrable (fun x => (L * ‖v‖) ^ 2 *
      mollify volume (fK ε) (fun y => |f y|) x ^ 2) := hKf.integrable_sq.const_mul _
  have hsq (x : R2) : r x ^ 2 ≤ (L * ‖v‖) ^ 2 *
      mollify volume (fK ε) (fun y => |f y|) x ^ 2 := by
    rw [← mul_pow, ← sq_abs (r x)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_fderiv_mollify_commutator_le hε hc hf hL x v) 2
  have hri : Integrable (fun x => r x ^ 2) := by
    apply hdom.mono' (hr.pow 2).aestronglyMeasurable
    filter_upwards [] with x
    change ‖r x ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hsq x
  refine ⟨(memLp_two_iff_integrable_sq hr.aestronglyMeasurable).mpr hri, ?_⟩
  calc
    ∫ x, r x ^ 2 ≤ ∫ x, (L * ‖v‖) ^ 2 *
        mollify volume (fK ε) (fun y => |f y|) x ^ 2 := integral_mono hri hdom hsq
    _ = (L * ‖v‖) ^ 2 * ∫ x, mollify volume (fK ε) (fun y => |f y|) x ^ 2 :=
      integral_const_mul _ _
    _ ≤ (L * ‖v‖) ^ 2 * ((∫ x, fK ε x) ^ 2 * ∫ x, |f x| ^ 2) :=
      mul_le_mul_of_nonneg_left hKbound (sq_nonneg _)
    _ = _ := by
      rw [integral_fK hε]
      simp only [sq_abs]
      ring

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
