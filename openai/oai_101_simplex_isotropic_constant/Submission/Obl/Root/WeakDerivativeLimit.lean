import Mathlib

open MeasureTheory Filter Topology

namespace Submission.Obl.Root

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Uniform convergence on the support of a compact continuous test implies
convergence of its integral pairing. -/
theorem tendsto_integral_mul_of_uniformOn_support
    {α : Type*} {l : Filter α} {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {u : α → E → ℝ} {v ψ : E → ℝ}
    (hu : ∀ n, Continuous (u n)) (hv : Continuous v)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hlim : TendstoUniformlyOn u v l (tsupport ψ)) :
    Tendsto (fun n => ∫ x, u n x * ψ x ∂μ) l (𝓝 (∫ x, v x * ψ x ∂μ)) := by
  have hi (n) : Integrable (fun x => u n x * ψ x) μ :=
    ((hu n).mul hψ).integrable_of_hasCompactSupport hψc.mul_left
  have hiv : Integrable (fun x => v x * ψ x) μ :=
    (hv.mul hψ).integrable_of_hasCompactSupport hψc.mul_left
  have hiψ : Integrable (fun x => |ψ x|) μ :=
    (hψ.integrable_of_hasCompactSupport hψc).abs
  let C : ℝ := ∫ x, |ψ x| ∂μ
  have hC : 0 ≤ C := integral_nonneg fun x => abs_nonneg _
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η := ε / (C + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have hηC : η * C < ε := by
    have h := div_mul_cancel₀ ε (show C + 1 ≠ 0 by linarith)
    change η * (C + 1) = ε at h
    nlinarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hlim η hη] with n hn
  rw [dist_eq_norm, ← integral_sub (hi n) hiv]
  calc
    _ ≤ ∫ x, η * |ψ x| ∂μ := by
      apply norm_integral_le_of_norm_le (hiψ.const_mul η)
      exact Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ tsupport ψ
        · have he : |u n x - v x| ≤ η := by
            simpa only [Real.dist_eq, abs_sub_comm] using (hn x hx).le
          rw [← sub_mul, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
        · simp [image_eq_zero_of_notMem_tsupport hx]
    _ = η * C := integral_const_mul _ _
    _ < ε := hηC

/-- Compact-test integration by parts for arbitrary `C¹` scalar fields. -/
theorem integral_fderiv_mul_compact_test {μ : Measure E} [μ.IsAddHaarMeasure]
    {g ψ : E → ℝ} (hg : ContDiff ℝ 1 g) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (w : E) :
    (∫ x, fderiv ℝ g x w * ψ x ∂μ) = -∫ x, g x * fderiv ℝ ψ x w ∂μ := by
  have hgd : Continuous (fun x => fderiv ℝ g x w) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψd : Continuous (fun x => fderiv ℝ ψ x w) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi1 : Integrable (fun x => fderiv ℝ ψ x w * g x) μ :=
    (hψd.mul hg.continuous).integrable_of_hasCompactSupport (hψc.fderiv_apply ℝ w).mul_right
  have hi2 : Integrable (fun x => ψ x * fderiv ℝ g x w) μ :=
    (hψ.continuous.mul hgd).integrable_of_hasCompactSupport hψc.mul_right
  have hi3 : Integrable (fun x => ψ x * g x) μ :=
    (hψ.continuous.mul hg.continuous).integrable_of_hasCompactSupport hψc.mul_right
  simpa only [mul_comm] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi1 hi2 hi3
    (fun x _ => (hψ.differentiable one_ne_zero).differentiableAt)
    (fun x _ => (hg.differentiable one_ne_zero).differentiableAt)

/-- Locally uniform `C¹` fields have weakly convergent derivatives against every
compactly supported `C¹` test; no convergence of the derivatives is assumed. -/
theorem tendsto_integral_fderiv_mul_of_locallyUniform
    {α : Type*} {l : Filter α} {μ : Measure E} [μ.IsAddHaarMeasure]
    {u : α → E → ℝ} {v ψ : E → ℝ}
    (hu : ∀ n, ContDiff ℝ 1 (u n)) (hv : ContDiff ℝ 1 v)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hlim : TendstoLocallyUniformly u v l) (w : E) :
    Tendsto (fun n => ∫ x, fderiv ℝ (u n) x w * ψ x ∂μ) l
      (𝓝 (∫ x, fderiv ℝ v x w * ψ x ∂μ)) := by
  have hψd : Continuous (fun x => fderiv ℝ ψ x w) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc := hψc.fderiv_apply ℝ w
  have ht := tendsto_integral_mul_of_uniformOn_support
    (μ := μ) (fun n => (hu n).continuous) hv.continuous hψd hc
    ((tendstoLocallyUniformly_iff_forall_isCompact.1 hlim) _ hc.isCompact)
  simp_rw [integral_fderiv_mul_compact_test (hu _) hψ hψc w,
    integral_fderiv_mul_compact_test hv hψ hψc w]
  exact ht.neg

end Submission.Obl.Root
