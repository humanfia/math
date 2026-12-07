import Submission.Obl.br3_inward_smooth_realization_of_averaged_trace.Smoothing

namespace Submission.Obl.br3_inward_smooth_realization_of_averaged_trace

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]

/-- Differentiating a Lipschitz smoothing gives the smoothing of its a.e. derivative. -/
theorem fderiv_smooth_eq (φ : ContDiffBump (0 : X)) {f : X → ℝ}
    {K : NNReal} (hf : LipschitzWith K f) (x v : X) :
    fderiv ℝ (smooth φ f) x v = smooth φ (fun y => fderiv ℝ f y v) x := by
  have hk : Integrable (fun y => φ.normed volume (x - y)) :=
    φ.integrable_normed.comp_sub_left x
  have hlim₁ := hf.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul hk v
  have hdiff : DifferentiableAt ℝ (smooth φ f) x :=
    (contDiff_smooth φ hf.continuous).differentiable (by simp) x
  have hlim₂ := (hdiff.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have heq (t : ℝ) :
      (∫ y, t⁻¹ • (f (y + t • v) - f y) * φ.normed volume (x - y)) =
        t⁻¹ • (smooth φ f (x + t • v) - smooth φ f x) := by
    rw [← integral_sub_left_eq_self
      (fun y => t⁻¹ • (f (y + t • v) - f y) * φ.normed volume (x - y)) volume x]
    rw [smooth_eq_integral, smooth_eq_integral,
      ← integral_sub (integrable_smooth_integrand φ hf.continuous _)
        (integrable_smooth_integrand φ hf.continuous _), ← integral_smul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [smul_eq_mul, sub_sub_cancel]
    rw [sub_add_eq_add_sub]
    ring
  have hlim₁' := hlim₁.congr' (.of_forall heq)
  have hvalue : fderiv ℝ (smooth φ f) x v =
      ∫ y, lineDeriv ℝ f y v * φ.normed volume (x - y) :=
    tendsto_nhds_unique hlim₂ hlim₁'
  rw [hvalue, smooth_eq_integral]
  calc
    _ = ∫ y, fderiv ℝ f y v * φ.normed volume (x - y) := by
      apply integral_congr_ae
      filter_upwards [hf.ae_differentiableAt (μ := (volume : Measure X))] with y hy
      rw [hy.lineDeriv_eq_fderiv]
    _ = ∫ y, φ.normed volume y * fderiv ℝ f (x - y) v := by
      rw [← integral_sub_left_eq_self
        (fun y => fderiv ℝ f y v * φ.normed volume (x - y)) volume x]
      apply integral_congr_ae
      filter_upwards with y
      simp only [sub_sub_cancel, mul_comm]

/-- A globally Lipschitz function has bounded, measurable, locally integrable coordinate derivatives. -/
theorem locallyIntegrable_fderiv_apply {f : X → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (v : X) :
    LocallyIntegrable (fun x => fderiv ℝ f x v) volume := by
  apply MemLp.locallyIntegrable (p := (⊤ : ENNReal)) _ le_top
  refine memLp_top_of_bound (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable
    ((K : ℝ) * ‖v‖) (Filter.Eventually.of_forall fun x => ?_)
  exact (fderiv ℝ f x).le_opNorm v |>.trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg v))

/-- A positive normalized smoothing preserves a pointwise norm bound. -/
theorem norm_smooth_le (φ : ContDiffBump (0 : X)) {F : X → ℝ} {M : ℝ}
    (hF : ∀ y, ‖F y‖ ≤ M) (x : X) : ‖smooth φ F x‖ ≤ M := by
  rw [smooth_eq_integral]
  calc
    _ ≤ ∫ y, φ.normed volume y * M := by
      apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const M)
      apply Filter.Eventually.of_forall
      intro y
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left (hF (x - y)) (φ.nonneg_normed y)
    _ = M := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- The directional derivatives of every smoothing retain the global Lipschitz bound. -/
theorem norm_fderiv_smooth_le (φ : ContDiffBump (0 : X)) {f : X → ℝ}
    {K : NNReal} (hf : LipschitzWith K f) (x v : X) :
    ‖fderiv ℝ (smooth φ f) x v‖ ≤ (K : ℝ) * ‖v‖ := by
  rw [fderiv_smooth_eq φ hf]
  apply norm_smooth_le φ
  intro y
  exact (fderiv ℝ f y).le_opNorm v |>.trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg v))

/-- Almost-everywhere ambient gradient convergence follows from Lebesgue differentiation. -/
theorem ae_tendsto_fderiv_smooth {φ : ℕ → ContDiffBump (0 : X)} {B : ℝ}
    (hφ : Tendsto (fun l => (φ l).rOut) atTop (𝓝 0))
    (hratio : ∀ᶠ l in atTop, (φ l).rOut ≤ B * (φ l).rIn)
    {f : X → ℝ} {K : NNReal} (hf : LipschitzWith K f) (v : X) :
    ∀ᵐ x ∂(volume : Measure X),
      Tendsto (fun l => fderiv ℝ (smooth (φ l) f) x v) atTop (𝓝 (fderiv ℝ f x v)) := by
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ hratio
    (locallyIntegrable_fderiv_apply hf v)
  filter_upwards [h] with x hx
  apply hx.congr'
  exact Filter.Eventually.of_forall fun l => (fderiv_smooth_eq (φ l) hf x v).symm

/-- Ambient directional gradients converge strongly in L1 on every finite-measure patch. -/
theorem tendsto_integral_fderiv_smooth {φ : ℕ → ContDiffBump (0 : X)} {B : ℝ}
    (hφ : Tendsto (fun l => (φ l).rOut) atTop (𝓝 0))
    (hratio : ∀ᶠ l in atTop, (φ l).rOut ≤ B * (φ l).rIn)
    {f : X → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    {S : Set X} (hS : volume S < ⊤) (v : X) :
    Tendsto (fun l => ∫ x in S, |fderiv ℝ (smooth (φ l) f) x v - fderiv ℝ f x v|)
      atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.ne
  have hnorm (x : X) : ‖fderiv ℝ f x v‖ ≤ (K : ℝ) * ‖v‖ :=
    (fderiv ℝ f x).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg v))
  have hlim := ae_tendsto_fderiv_smooth hφ hratio hf v
  have hlim' : ∀ᵐ x ∂volume.restrict S,
      Tendsto (fun l => |fderiv ℝ (smooth (φ l) f) x v - fderiv ℝ f x v|)
        atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hlim.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
    simpa using (hx.sub_const (fderiv ℝ f x v)).abs
  have hmeas (l : ℕ) : AEStronglyMeasurable
      (fun x => |fderiv ℝ (smooth (φ l) f) x v - fderiv ℝ f x v|) (volume.restrict S) := by
    simpa only [Pi.sub_def] using
      ((measurable_fderiv_apply_const ℝ (smooth (φ l) f) v).sub
        (measurable_fderiv_apply_const ℝ f v)).abs.aestronglyMeasurable
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (μ := volume.restrict S)
      (F := fun l x => |fderiv ℝ (smooth (φ l) f) x v - fderiv ℝ f x v|)
      (f := fun _ => (0 : ℝ))
      (fun _ => 2 * ((K : ℝ) * ‖v‖))
      hmeas (integrable_const _) (fun l => .of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
        exact (norm_sub_le _ _).trans (by
          linarith only [norm_fderiv_smooth_le (φ l) hf x v, hnorm x]))) hlim'

end Submission.Obl.br3_inward_smooth_realization_of_averaged_trace
