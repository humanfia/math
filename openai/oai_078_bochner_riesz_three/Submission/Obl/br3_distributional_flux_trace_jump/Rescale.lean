import Submission.Obl.br3_distributional_flux_trace_jump.Limits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.br3_distributional_flux_trace_jump

open Filter MeasureTheory Set Topology

noncomputable section

def rescaledTest (c : Plane) (h : ℝ) (ψ : Plane → ℝ) (q : Plane) : ℝ :=
  ψ (h⁻¹ • (q - c))

lemma rescaledTest_contDiff (c : Plane) (h : ℝ) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ 1 ψ) : ContDiff ℝ 1 (rescaledTest c h ψ) := by
  change ContDiff ℝ 1 (ψ ∘ (fun q : Plane => h⁻¹ • (q - c)))
  apply hψ.comp
  fun_prop

lemma rescaledTest_hasCompactSupport (c : Plane) {h : ℝ} (hh : h ≠ 0) {ψ : Plane → ℝ}
    (hψ : HasCompactSupport ψ) : HasCompactSupport (rescaledTest c h ψ) := by
  change HasCompactSupport (fun q : Plane => ψ (h⁻¹ • (q - c)))
  simpa only [Function.comp_def, Homeomorph.subRight_apply] using
    (hψ.comp_smul (inv_ne_zero hh)).comp_homeomorph (Homeomorph.subRight c)

lemma fderiv_rescaledTest (c : Plane) (h : ℝ) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (q v : Plane) :
    fderiv ℝ (rescaledTest c h ψ) q v = h⁻¹ * fderiv ℝ ψ (h⁻¹ • (q - c)) v := by
  have hd := ((hψ.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp q
    (((hasFDerivAt_id q).sub_const c).const_smul h⁻¹)
  change fderiv ℝ (fun q : Plane => ψ (h⁻¹ • (q - c))) q v = _
  simpa only [Function.comp_def, id_eq, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul] using congrArg (fun f : Plane →L[ℝ] ℝ => f v) hd.fderiv

/-- The planar Jacobian and the inverse derivative scaling leave one positive factor of h. -/
lemma integral_rescaledTest (c : Plane) {h : ℝ} (hh : 0 < h) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (g : Plane → ℝ) (v : Plane) :
    (∫ q, g q * fderiv ℝ (rescaledTest c h ψ) q v) =
      h * ∫ q, g (c + h • q) * fderiv ℝ ψ q v := by
  have hcv (f : Plane → ℝ) : (∫ q, f q) = h ^ 2 * ∫ q, f (h • q) := by
    simpa only [Module.finrank_prod, Module.finrank_self,
      Nat.reduceAdd, smul_smul, mul_inv_cancel₀ hh.ne', one_smul, smul_eq_mul] using
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane)
        (fun q => f (h • q)) hh.le
  rw [← integral_add_left_eq_self
    (fun q => g q * fderiv ℝ (rescaledTest c h ψ) q v) c]
  rw [hcv]
  simp_rw [fderiv_rescaledTest c h hψ, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ hh.ne', one_smul]
  simp_rw [mul_left_comm _ h⁻¹]
  rw [integral_const_mul]
  field_simp

lemma rescaledTest_support_subset {W : Set Plane} {c : Plane} {r h : ℝ}
    (hr : Metric.ball c r ⊆ W) (hh : 0 < h) (hhr : h < r) {ψ : Plane → ℝ}
    (hsψ : tsupport ψ ⊆ Metric.ball 0 1) : tsupport (rescaledTest c h ψ) ⊆ W := by
  intro q hq
  change q ∈ tsupport (ψ ∘ (fun x : Plane => h⁻¹ • (x - c))) at hq
  have hq' : h⁻¹ • (q - c) ∈ tsupport ψ :=
    tsupport_comp_subset_preimage ψ (f := fun x : Plane => h⁻¹ • (x - c)) (by fun_prop) hq
  have hnorm : ‖h⁻¹ • (q - c)‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hsψ hq'
  apply hr
  rw [Metric.mem_ball, dist_eq_norm]
  have heq : ‖q - c‖ = h * ‖h⁻¹ • (q - c)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
    field_simp
  rw [heq]
  exact (mul_lt_of_lt_one_right hh hnorm).trans hhr

/-- Every nonnegative unit-ball test obeys the weak inequality for all small blow-up scales. -/
lemma eventually_blowup_weak_ineq {W : Set Plane} (hW : IsOpen W) {c : Plane} (hc : c ∈ W)
    (L : ℝ) (z D : Plane → ℝ)
    (hweak : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ W → (∀ q, 0 ≤ φ q) →
      (∫ q, z q * fderiv ℝ φ q (-L, 1)) ≤ ∫ q, D q * fderiv ℝ φ q (1, 0))
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ 1 ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ Metric.ball 0 1) (hψ0 : ∀ q, 0 ≤ ψ q) :
    ∀ᶠ h : ℝ in 𝓝[Set.Ioi 0] 0,
      (∫ q, z (c + h • q) * fderiv ℝ ψ q (-L, 1)) ≤
        ∫ q, D (c + h • q) * fderiv ℝ ψ q (1, 0) := by
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW c hc
  filter_upwards [eventually_mem_nhdsWithin,
    ((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds)] with h hh hhr
  have hh' : 0 < h := hh
  have hineq := hweak (rescaledTest c h ψ) (rescaledTest_contDiff c h hψ)
    (rescaledTest_hasCompactSupport c hh'.ne' hcψ)
    (rescaledTest_support_subset hrW hh' hhr hsψ) (fun q => hψ0 _)
  rw [integral_rescaledTest c hh' hψ, integral_rescaledTest c hh' hψ] at hineq
  exact le_of_mul_le_mul_left hineq hh'

/-- The local weak inequality is retained by the two constant mean traces. -/
lemma step_ineq_of_traces {W : Set Plane} (hW : IsOpen W) {c : Plane} (hc : c ∈ W)
    (L p : ℝ) {z D : Plane → ℝ} (hz : Measurable z) (hD : Measurable D)
    {M : ℝ} (hzM : ∀ q, |z q| ≤ M) (hDM : ∀ q, |D q| ≤ M)
    (hweak : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ W → (∀ q, 0 ≤ φ q) →
      (∫ q, z q * fderiv ℝ φ q (-L, 1)) ≤ ∫ q, D q * fderiv ℝ φ q (1, 0))
    (Z d : Fin 2 → ℝ)
    (htraceZ : ∀ k : Fin 2, Tendsto
      (fun h : ℝ => ∫ q in halfBall p k, |z (c + h • q) - Z k|)
      (𝓝[Set.Ioi 0] 0) (𝓝 0))
    (htraced : ∀ k : Fin 2, Tendsto
      (fun h : ℝ => ∫ q in halfBall p k, |D (c + h • q) - d k|)
      (𝓝[Set.Ioi 0] 0) (𝓝 0))
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ 1 ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ Metric.ball 0 1) (hψ0 : ∀ q, 0 ≤ ψ q) :
    (∫ q, stepField p Z q * fderiv ℝ ψ q (-L, 1)) ≤
      ∫ q, stepField p d q * fderiv ℝ ψ q (1, 0) := by
  apply le_of_tendsto_of_tendsto
    (tendsto_integral_blowup_mul_test hz hzM c p Z htraceZ
      ((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
      (hcψ.fderiv_apply ℝ (-L, 1))
      ((tsupport_fderiv_apply_subset ℝ (-L, 1)).trans hsψ))
    (tendsto_integral_blowup_mul_test hD hDM c p d htraced
      ((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
      (hcψ.fderiv_apply ℝ (1, 0))
      ((tsupport_fderiv_apply_subset ℝ (1, 0)).trans hsψ))
    (eventually_blowup_weak_ineq hW hc L z D hweak hψ hcψ hsψ hψ0)

end

end Submission.Obl.br3_distributional_flux_trace_jump
