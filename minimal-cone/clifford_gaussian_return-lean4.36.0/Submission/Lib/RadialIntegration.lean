import Mathlib

/-! # Radial integration of a divergence inequality

Test against weights depending on squared radius. A vector field tangent to
centered spheres differentiates every such weight to zero. Compact annular
truncations then give an inequality for nonnegative integrals by Fatou.
-/

set_option autoImplicit false
open MeasureTheory Module Filter Set
open scoped Topology ContDiff ENNReal RealInnerProductSpace
noncomputable section
namespace Submission.Lib.RadialIntegration
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Each directional derivative of a compactly supported C¹ test integrates to zero. -/
theorem integral_fderiv_compact {f : E → ℝ} (v : E)
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    Integrable (fun x => fderiv ℝ f x v) μ ∧ (∫ x, fderiv ℝ f x v ∂μ) = 0 := by
  have h : Integrable (fun x => fderiv ℝ f x v) μ :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hs.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L v) rfl)
  refine ⟨h, ?_⟩
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
    (f := fun _ : E => (1 : ℝ)) (g := f) (v := v)
    (by simp) (by simpa using h)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ := μ) hs)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa using he

/-- Trace form of the integral of the divergence of a compactly supported field. -/
theorem integral_div_compact {Z : E → E}
    (hz : ContDiff ℝ 1 Z) (hs : HasCompactSupport Z) :
    Integrable (fun x => LinearMap.trace ℝ E (fderiv ℝ Z x).toLinearMap) μ ∧
    (∫ x, LinearMap.trace ℝ E (fderiv ℝ Z x).toLinearMap ∂μ) = 0 := by
  let b := Module.finBasis ℝ E
  let a (i : Fin (finrank ℝ E)) := (b.coord i).toContinuousLinearMap
  let g (i : Fin (finrank ℝ E)) := fun x => fderiv ℝ (a i ∘ Z) x (b i)
  have hg (i) : Integrable (g i) μ ∧ (∫ x, g i x ∂μ) = 0 :=
    integral_fderiv_compact _ ((a i).contDiff.comp hz) (hs.comp_left (map_zero _))
  have he (x : E) : LinearMap.trace ℝ E (fderiv ℝ Z x).toLinearMap = ∑ i, g i x := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    dsimp only [g]
    rw [fderiv_comp _ (a i).differentiableAt (hz.differentiable one_ne_zero x), (a i).fderiv]
    rfl
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => (hg i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hg i).1)]
  exact Finset.sum_eq_zero fun i _ => (hg i).2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem deriv_orthogonal {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    {x v : E} (h : ⟪x, v⟫ = 0) :
    fderiv ℝ (fun u : E => p (‖u‖ ^ 2)) x v = 0 := by
  have hq := (hp.differentiable one_ne_zero _).hasFDerivAt.comp x
    (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq
  change fderiv ℝ (p ∘ fun u : E => ‖id u‖^2) x v = 0
  rw [hq.fderiv]
  simp [h]

omit [MeasurableSpace E] [BorelSpace E] in
theorem div_mul_radial {Z : E → E} {x : E} (hZ : ContDiffAt ℝ 1 Z x)
    {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) (ho : ⟪x, Z x⟫ = 0) :
    LinearMap.trace ℝ E (fderiv ℝ ((fun u : E => p (‖u‖ ^ 2)) • Z) x).toLinearMap =
      p (‖x‖ ^ 2) * LinearMap.trace ℝ E (fderiv ℝ Z x).toLinearMap := by
  let q := fun u : E => p (‖u‖ ^ 2)
  have hq : ContDiff ℝ 1 q := hp.comp (contDiff_id.norm_sq ℝ)
  rw [((hq.differentiable one_ne_zero x).hasFDerivAt.smul
    (hZ.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
  change LinearMap.trace ℝ E (q x • (fderiv ℝ Z x).toLinearMap +
    (fderiv ℝ q x).toLinearMap.smulRight (Z x)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight]
  change _ + fderiv ℝ (fun u : E => p (‖u‖ ^ 2)) x (Z x) = _
  rw [deriv_orthogonal hp ho, add_zero]
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_weighted {q f : E → ℝ} (hq : Continuous q) (hq0 : q =ᶠ[𝓝 0] 0)
    (hf : ∀ u, u ≠ 0 → ContinuousAt f u) : Continuous (fun x => f x * q x) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hq0] with y hy
    simp [hy]
  exact (hf x hx).mul hq.continuousAt


theorem weighted_compact {p : ℝ → ℝ} {a b : ℝ} {Z : E → E} {f g : E → ℝ}
    (h0 : ∀ᵐ x ∂μ, x ≠ 0) (ha : 0 < a) (hb : 0 ≤ b)
    (hp : ContDiff ℝ 1 p) (hp0 : ∀ t, 0 ≤ p t)
    (hs : HasCompactSupport fun u : E => p (‖u‖ ^ 2))
    (hn : (fun u : E => p (‖u‖ ^ 2)) =ᶠ[𝓝 0] 0)
    (hZ : ∀ u, u ≠ 0 → ContDiffAt ℝ 1 Z u ∧ ⟪u, Z u⟫ = 0)
    (hf : ∀ u, u ≠ 0 → ContinuousAt f u ∧ 0 ≤ f u)
    (hg : ∀ u, u ≠ 0 → ContinuousAt g u ∧ 0 ≤ g u)
    (hle : ∀ u, u ≠ 0 → LinearMap.trace ℝ E (fderiv ℝ Z u).toLinearMap ≤ b * g u - a * f u) :
    (∫⁻ u, ENNReal.ofReal (f u) * ENNReal.ofReal (p (‖u‖ ^ 2)) ∂μ) ≤
      ENNReal.ofReal (b / a) * ∫⁻ u, ENNReal.ofReal (g u) * ENNReal.ofReal (p (‖u‖ ^ 2)) ∂μ := by
  let q := fun u : E => p (‖u‖ ^ 2)
  have hq : ContDiff ℝ 1 q := hp.comp (contDiff_id.norm_sq ℝ)
  have hz : ContDiff ℝ 1 (q • Z) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [hn] with y hy
      change q y = 0 at hy
      simp [hy]
    exact hq.contDiffAt.smul (hZ x hx).1
  have hfi : Integrable (fun u => f u * q u) μ :=
    (continuous_weighted hq.continuous hn fun x hx => (hf x hx).1).integrable_of_hasCompactSupport
      (hs.mul_left (f := f))
  have hgi : Integrable (fun u => g u * q u) μ :=
    (continuous_weighted hq.continuous hn fun x hx => (hg x hx).1).integrable_of_hasCompactSupport
      (hs.mul_left (f := g))
  have hd := integral_div_compact (μ := μ) hz hs.smul_right
  have h := integral_mono_ae hd.1 ((hgi.const_mul b).sub (hfi.const_mul a)) (by
    filter_upwards [h0] with u hu
    rw [div_mul_radial (hZ u hu).1 hp (hZ u hu).2]
    refine (mul_le_mul_of_nonneg_left (hle u hu) (hp0 _)).trans_eq ?_
    change q u * _ = b * (g u * q u) - a * (f u * q u)
    ring)
  simp only [Pi.sub_apply, hd.2, integral_sub (hgi.const_mul b) (hfi.const_mul a),
    integral_const_mul] at h
  have he : (∫ u, f u * q u ∂μ) ≤ b/a * ∫ u, g u * q u ∂μ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]
    exact sub_nonneg.mp h
  have hh := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul (div_nonneg hb ha.le),
    ofReal_integral_eq_lintegral_ofReal hfi (h0.mono fun x hx =>
      mul_nonneg (hf x hx).2 (hp0 _)),
    ofReal_integral_eq_lintegral_ofReal hgi (h0.mono fun x hx =>
      mul_nonneg (hg x hx).2 (hp0 _))] at hh
  simpa only [q, ENNReal.ofReal_mul' (hp0 _)] using hh


omit [MeasurableSpace E] [BorelSpace E] in
theorem truncate_radial {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) (hp0 : ∀ t, 0 ≤ p t)
    {r : ℝ} (hr : 0 < r) :
    ∃ q : ℝ → ℝ, ContDiff ℝ 1 q ∧ (∀ t, 0 ≤ q t) ∧ (∀ t, q t ≤ p t) ∧
      HasCompactSupport (fun u : E => q (‖u‖ ^ 2)) ∧
      ((fun u : E => q (‖u‖ ^ 2)) =ᶠ[𝓝 0] 0) ∧
      ∀ t, r⁻¹ ≤ t → t ≤ r → q t = p t := by
  let c : ContDiffBump (0 : ℝ) := ⟨r, r+1, hr, by linarith⟩
  let d : ContDiffBump (0 : ℝ) :=
    ⟨r⁻¹/2, r⁻¹, by positivity, half_lt_self (inv_pos.mpr hr)⟩
  refine ⟨fun t => p t * (c t * (1 - d t)), hp.mul (c.contDiff.mul
    (contDiff_const.sub d.contDiff)), fun t => mul_nonneg (hp0 _) (mul_nonneg
    c.nonneg (sub_nonneg.mpr d.le_one)), fun t => ?_, ?_, ?_, ?_⟩
  · exact mul_le_of_le_one_right (hp0 _) ((mul_le_of_le_one_right c.nonneg
      (sub_le_self _ d.nonneg)).trans c.le_one)
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (r+1)) ?_
    intro x hx
    have hc : c (‖x‖ ^ 2) = 0 := by
      apply c.zero_of_le_dist
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
      change r + 1 ≤ _
      nlinarith
    simp [hc]
  · have ht : Tendsto (fun x : E => ‖x‖ ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun x : E => ‖x‖ ^ 2) by fun_prop).tendsto 0
    filter_upwards [ht.eventually d.eventuallyEq_one] with x hx
    change d (‖x‖ ^ 2) = 1 at hx
    simp [hx]
  · intro t ht ht'
    have ht0 := (inv_pos.mpr hr).le.trans ht
    have hc : c t = 1 := c.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg ht0]
      exact ht')
    have hd : d t = 0 := d.zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_of_nonneg ht0]
      exact ht)
    simp [hc, hd]

/-- Integrate a divergence comparison on a punctured Euclidean space. The field
is tangent to centered spheres, so any nonnegative smooth radial weight is allowed.
No growth assumptions near zero or infinity are needed. -/
theorem radial_comparison {p : ℝ → ℝ} {a b : ℝ} {Z : E → E} {f g : E → ℝ}
    (h0 : ∀ᵐ x ∂μ, x ≠ 0) (ha : 0 < a) (hb : 0 ≤ b)
    (hp : ContDiff ℝ 1 p) (hp0 : ∀ t, 0 ≤ p t)
    (hZ : ∀ u, u ≠ 0 → ContDiffAt ℝ 1 Z u ∧ ⟪u, Z u⟫ = 0)
    (hf : ∀ u, u ≠ 0 → ContinuousAt f u ∧ 0 ≤ f u)
    (hg : ∀ u, u ≠ 0 → ContinuousAt g u ∧ 0 ≤ g u)
    (hle : ∀ u, u ≠ 0 → LinearMap.trace ℝ E (fderiv ℝ Z u).toLinearMap ≤ b * g u - a * f u) :
    (∫⁻ u, ENNReal.ofReal (f u) * ENNReal.ofReal (p (‖u‖ ^ 2)) ∂μ) ≤
      ENNReal.ofReal (b / a) * ∫⁻ u, ENNReal.ofReal (g u) * ENNReal.ofReal (p (‖u‖ ^ 2)) ∂μ := by
  choose q hq hn hl hs hnear he using fun j : ℕ =>
    truncate_radial (E := E) hp hp0 (show 0 < (j : ℝ) + 1 by positivity)
  let F := fun (j : ℕ) (u : E) => ENNReal.ofReal (f u) * ENNReal.ofReal (q j (‖u‖ ^ 2))
  have hm (j) : Measurable (F j) := by
    have hc : Continuous (fun u : E => q j (‖u‖ ^ 2)) :=
      (hq j).continuous.comp (continuous_norm.pow 2)
    have hh := continuous_weighted hc (hnear j) fun x hx => (hf x hx).1
    simpa only [F, ENNReal.ofReal_mul' (hn j _)] using hh.measurable.ennreal_ofReal
  have hfAt (x : E) (hx : x ≠ 0) : liminf (fun j => F j x) atTop =
      ENNReal.ofReal (f x) * ENNReal.ofReal (p (‖x‖ ^ 2)) := by
    apply Tendsto.liminf_eq
    apply EventuallyEq.tendsto
    have hp' : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    obtain ⟨n, hn'⟩ := exists_nat_ge (max (‖x‖ ^ 2) (‖x‖ ^ 2)⁻¹)
    filter_upwards [eventually_ge_atTop n] with j hj
    have h : max (‖x‖ ^ 2) (‖x‖ ^ 2)⁻¹ ≤ (j : ℝ) + 1 :=
      hn'.trans ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one))
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    exact congrArg (fun v => ENNReal.ofReal (f x) * ENNReal.ofReal v)
      (he j _ (inv_le_of_inv_le₀ hp' h₂) h₁)
  refine (lintegral_congr_ae (h0.mono fun x hx => (hfAt x hx).symm)).le.trans
    ((lintegral_liminf_le (u := atTop) hm).trans ?_)
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  refine Eventually.of_forall fun j => ?_
  refine (weighted_compact h0 ha hb (hq j) (hn j) (hs j) (hnear j) hZ hf hg hle).trans ?_
  exact mul_le_mul_right (lintegral_mono fun x =>
    mul_le_mul_right (ENNReal.ofReal_le_ofReal (hl j _)) _) _

end Submission.Lib.RadialIntegration
