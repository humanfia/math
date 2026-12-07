import Mathlib

/-!
# A separable test function and its step-field coefficient

For a slope `p`, `testFn p r = α (r.1 + p * r.2) * β r.2` with `α`, `β` smooth bumps on `ℝ`.
It is `C¹`, nonnegative, compactly supported in the sup-norm ball of radius `1/2`, and against
the step field `if r.1 + p * r.2 < 0 then T 0 else T 1` its directional derivative integrates to

  `∫ step * ∂_v testFn = (v.1 + p * v.2) * (T 0 - T 1) * testFnMass p`,  `testFnMass p > 0`.

The computation is Fubini in the sheared variables `(r.1 + p * r.2, r.2)`.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_distributional_flux_trace_jump

open Filter MeasureTheory Set Topology

noncomputable section

/-- The bump in the normal variable `s = r.1 + p * r.2`. -/
def normalBump : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- Radius of the tangential bump. -/
def tanRad (p : ℝ) : ℝ := 1 / (4 * (|p| + 1))

lemma tanRad_pos (p : ℝ) : 0 < tanRad p := by
  unfold tanRad; positivity

lemma tanRad_le (p : ℝ) : tanRad p ≤ 1 / 4 := by
  unfold tanRad
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [abs_nonneg p]

lemma abs_mul_tanRad_le (p : ℝ) : |p| * tanRad p ≤ 1 / 4 := by
  unfold tanRad
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [abs_nonneg p]

/-- The bump in the tangential variable `r.2`. -/
def tanBump (p : ℝ) : ContDiffBump (0 : ℝ) :=
  ⟨tanRad p / 2, tanRad p, by linarith [tanRad_pos p], by linarith [tanRad_pos p]⟩

/-- The separable test function `ψ(r) = α(r.1 + p * r.2) * β(r.2)`. -/
def testFn (p : ℝ) (r : ℝ × ℝ) : ℝ := normalBump (r.1 + p * r.2) * tanBump p r.2

/-- The coefficient `α(0) * ∫ β = ∫ β` of the line measure. -/
def testFnMass (p : ℝ) : ℝ := ∫ y, tanBump p y

lemma testFnMass_pos (p : ℝ) : 0 < testFnMass p :=
  (tanBump p).integral_pos

lemma normalBump_zero : normalBump (0 : ℝ) = 1 :=
  normalBump.one_of_mem_closedBall (by simp [normalBump])

lemma testFn_contDiff (p : ℝ) : ContDiff ℝ 1 (testFn p) := by
  have h1 : ContDiff ℝ 1 (normalBump : ℝ → ℝ) := normalBump.contDiff (n := 1)
  have h2 : ContDiff ℝ 1 (tanBump p : ℝ → ℝ) := (tanBump p).contDiff (n := 1)
  unfold testFn
  exact (h1.comp (contDiff_fst.add (contDiff_const.mul contDiff_snd))).mul (h2.comp contDiff_snd)

lemma testFn_nonneg (p : ℝ) (r : ℝ × ℝ) : 0 ≤ testFn p r :=
  mul_nonneg normalBump.nonneg (tanBump p).nonneg

lemma norm_lt_of_testFn_ne_zero (p : ℝ) {r : ℝ × ℝ} (hr : testFn p r ≠ 0) : ‖r‖ < 1 / 2 := by
  have ha : normalBump (r.1 + p * r.2) ≠ 0 := left_ne_zero_of_mul hr
  have hb : tanBump p r.2 ≠ 0 := right_ne_zero_of_mul hr
  have ha' : r.1 + p * r.2 ∈ Metric.ball (0 : ℝ) (1 / 4) := by
    have := normalBump.support_eq ▸ (Function.mem_support.2 ha)
    simpa [normalBump] using this
  have hb' : r.2 ∈ Metric.ball (0 : ℝ) (tanRad p) := by
    have := (tanBump p).support_eq ▸ (Function.mem_support.2 hb)
    simpa [tanBump] using this
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ha' hb'
  have h2 : |r.2| < 1 / 2 := by linarith [tanRad_le p]
  have hpr : |p * r.2| ≤ 1 / 4 := by
    rw [abs_mul]
    calc |p| * |r.2| ≤ |p| * tanRad p := mul_le_mul_of_nonneg_left hb'.le (abs_nonneg p)
      _ ≤ 1 / 4 := abs_mul_tanRad_le p
  have h1 : |r.1| < 1 / 2 := by
    have : r.1 = (r.1 + p * r.2) - p * r.2 := by ring
    rw [this]
    calc |(r.1 + p * r.2) - p * r.2| ≤ |r.1 + p * r.2| + |p * r.2| := abs_sub _ _
      _ < 1 / 2 := by linarith
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_lt h1 h2

lemma testFn_eq_zero_of_le (p : ℝ) {r : ℝ × ℝ} (hr : 1 / 2 ≤ ‖r‖) : testFn p r = 0 := by
  by_contra h
  exact absurd (norm_lt_of_testFn_ne_zero p h) (not_lt.2 hr)

lemma support_testFn_subset (p : ℝ) :
    Function.support (testFn p) ⊆ Metric.ball 0 (1 / 2) := by
  intro r hr
  rw [Metric.mem_ball, dist_zero_right]
  exact norm_lt_of_testFn_ne_zero p hr

lemma tsupport_testFn_subset (p : ℝ) :
    tsupport (testFn p) ⊆ Metric.closedBall 0 (1 / 2) :=
  closure_minimal ((support_testFn_subset p).trans Metric.ball_subset_closedBall)
    Metric.isClosed_closedBall

lemma tsupport_testFn_subset_ball (p : ℝ) : tsupport (testFn p) ⊆ Metric.ball 0 1 :=
  (tsupport_testFn_subset p).trans (Metric.closedBall_subset_ball (by norm_num))

lemma testFn_hasCompactSupport (p : ℝ) : HasCompactSupport (testFn p) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) (1 / 2)) (fun r hr => by
    by_contra h
    exact hr (Metric.ball_subset_closedBall (support_testFn_subset p h)))

lemma hasFDerivAt_testFn (p : ℝ) (r : ℝ × ℝ) :
    HasFDerivAt (testFn p)
      (normalBump (r.1 + p * r.2) •
          (deriv (tanBump p) r.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        tanBump p r.2 • (deriv normalBump (r.1 + p * r.2) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ + p • ContinuousLinearMap.snd ℝ ℝ ℝ))) r := by
  have hα : ∀ x, HasDerivAt (normalBump : ℝ → ℝ) (deriv normalBump x) x := fun x =>
    ((normalBump.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
  have hβ : ∀ x, HasDerivAt (tanBump p : ℝ → ℝ) (deriv (tanBump p) x) x := fun x =>
    (((tanBump p).contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
  have hl : HasFDerivAt (fun q : ℝ × ℝ => q.1 + p * q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + p • ContinuousLinearMap.snd ℝ ℝ ℝ) r :=
    hasFDerivAt_fst.add (hasFDerivAt_snd.const_mul p)
  have hc := (hα (r.1 + p * r.2)).comp_hasFDerivAt r hl
  have hd := (hβ r.2).comp_hasFDerivAt r (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := r))
  exact hc.mul hd

lemma fderiv_testFn_apply (p : ℝ) (r v : ℝ × ℝ) :
    fderiv ℝ (testFn p) r v =
      normalBump (r.1 + p * r.2) * (deriv (tanBump p) r.2 * v.2) +
        tanBump p r.2 * (deriv normalBump (r.1 + p * r.2) * (v.1 + p * v.2)) := by
  rw [(hasFDerivAt_testFn p r).fderiv]
  simp [smul_eq_mul]
  ring

/-- Fubini in the sheared variables `(r.1 + p * r.2, r.2)`. -/
lemma shear_integrable_and_integral {H G : ℝ → ℝ} (p : ℝ) (hHm : Measurable H)
    (hGm : Measurable G) (hH : Integrable H) (hG : Integrable G) :
    Integrable (fun r : ℝ × ℝ => H (r.1 + p * r.2) * G r.2) ∧
      ∫ r : ℝ × ℝ, H (r.1 + p * r.2) * G r.2 = (∫ x, H x) * ∫ y, G y := by
  have hmeas : Measurable (fun r : ℝ × ℝ => H (r.1 + p * r.2) * G r.2) :=
    (hHm.comp (measurable_fst.add (measurable_const.mul measurable_snd))).mul
      (hGm.comp measurable_snd)
  have hint : Integrable (fun r : ℝ × ℝ => H (r.1 + p * r.2) * G r.2)
      ((volume : Measure ℝ).prod volume) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    refine ⟨ae_of_all _ (fun y => ?_), ?_⟩
    · exact (hH.comp_add_right (p * y)).mul_const (G y)
    · have hfun : (fun y => ∫ x, ‖H (x + p * y) * G y‖) = fun y => (∫ x, ‖H x‖) * ‖G y‖ := by
        ext y
        simp_rw [norm_mul]
        rw [integral_mul_const]
        congr 1
        exact integral_add_right_eq_self (fun x => ‖H x‖) (p * y)
      rw [hfun]
      exact hG.norm.const_mul _
  refine ⟨hint, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint]
  have hin : ∀ y, ∫ x, H (x + p * y) * G y = (∫ x, H x) * G y := by
    intro y
    rw [integral_mul_const]
    congr 1
    exact integral_add_right_eq_self H (p * y)
  simp_rw [hin]
  rw [integral_const_mul]

/-- The one-dimensional jump: `∫ step * f' = (T 0 - T 1) * f 0`. -/
lemma integral_step_mul_deriv (T : Fin 2 → ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    ∫ y, (if y < 0 then T 0 else T 1) * deriv f y = (T 0 - T 1) * f 0 := by
  have hd : ∀ x, HasDerivAt f (deriv f x) x := fun x =>
    (hf.differentiable one_ne_zero x).hasDerivAt
  have hint : Integrable (deriv f) :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  have hfint : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have h0 : ∫ y, deriv f y = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hd hint hfint
  have hbot : Tendsto f atBot (𝓝 0) := hc.is_zero_at_infty.mono_left atBot_le_cocompact
  have h1 : ∫ y in Iic 0, deriv f y = f 0 - 0 :=
    integral_Iic_of_hasDerivAt_of_tendsto hf.continuous.continuousWithinAt
      (fun x _ => hd x) hint.integrableOn hbot
  have hsplit : (fun y => (if y < 0 then T 0 else T 1) * deriv f y) =
      fun y => T 1 * deriv f y + (T 0 - T 1) * (Iio (0 : ℝ)).indicator (deriv f) y := by
    ext y
    by_cases hy : y < 0
    · simp [hy]; ring
    · simp [hy]
  rw [hsplit, integral_add (hint.const_mul _) ((hint.indicator measurableSet_Iio).const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator measurableSet_Iio, h0,
    ← integral_Iic_eq_integral_Iio, h1]
  ring

lemma measurable_step (T : Fin 2 → ℝ) : Measurable (fun y : ℝ => if y < 0 then T 0 else T 1) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma abs_step_le (T : Fin 2 → ℝ) (y : ℝ) : |(if y < 0 then T 0 else T 1)| ≤ max |T 0| |T 1| := by
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The step-field coefficient of the separable test function. -/
theorem integral_step_fderiv_testFn (p : ℝ) (T : Fin 2 → ℝ) (v : ℝ × ℝ) :
    ∫ q : ℝ × ℝ, (if q.1 + p * q.2 < 0 then T 0 else T 1) * fderiv ℝ (testFn p) q v =
      (v.1 + p * v.2) * (T 0 - T 1) * testFnMass p := by
  set S : ℝ → ℝ := fun y => if y < 0 then T 0 else T 1 with hS
  have hα1 : ContDiff ℝ 1 (normalBump : ℝ → ℝ) := normalBump.contDiff (n := 1)
  have hβ1 : ContDiff ℝ 1 (tanBump p : ℝ → ℝ) := (tanBump p).contDiff (n := 1)
  have hαc : HasCompactSupport (normalBump : ℝ → ℝ) := normalBump.hasCompactSupport
  have hβc : HasCompactSupport (tanBump p : ℝ → ℝ) := (tanBump p).hasCompactSupport
  have hSm : Measurable S := measurable_step T
  have hSb : ∀ᵐ y ∂(volume : Measure ℝ), ‖S y‖ ≤ max |T 0| |T 1| :=
    ae_of_all _ (fun y => by rw [Real.norm_eq_abs]; exact abs_step_le T y)
  have hdα : Continuous (deriv (normalBump : ℝ → ℝ)) := hα1.continuous_deriv le_rfl
  have hdβ : Continuous (deriv (tanBump p : ℝ → ℝ)) := hβ1.continuous_deriv le_rfl
  have hdαi : Integrable (deriv (normalBump : ℝ → ℝ)) :=
    hdα.integrable_of_hasCompactSupport hαc.deriv
  have hdβi : Integrable (deriv (tanBump p : ℝ → ℝ)) :=
    hdβ.integrable_of_hasCompactSupport hβc.deriv
  have hαi : Integrable (normalBump : ℝ → ℝ) :=
    normalBump.continuous.integrable_of_hasCompactSupport hαc
  have hβi : Integrable (tanBump p : ℝ → ℝ) :=
    (tanBump p).continuous.integrable_of_hasCompactSupport hβc
  obtain ⟨hi1, he1⟩ := shear_integrable_and_integral (H := fun y => S y * deriv normalBump y)
    (G := tanBump p) p (hSm.mul hdα.measurable) (tanBump p).continuous.measurable
    (hdαi.bdd_mul hSm.aestronglyMeasurable hSb) hβi
  obtain ⟨hi2, he2⟩ := shear_integrable_and_integral (H := fun y => S y * normalBump y)
    (G := deriv (tanBump p)) p (hSm.mul normalBump.continuous.measurable) hdβ.measurable
    (hαi.bdd_mul hSm.aestronglyMeasurable hSb) hdβi
  have key : ∀ q : ℝ × ℝ,
      (if q.1 + p * q.2 < 0 then T 0 else T 1) * fderiv ℝ (testFn p) q v =
        (v.1 + p * v.2) * (S (q.1 + p * q.2) * deriv normalBump (q.1 + p * q.2) * tanBump p q.2) +
          v.2 * (S (q.1 + p * q.2) * normalBump (q.1 + p * q.2) * deriv (tanBump p) q.2) := by
    intro q
    rw [fderiv_testFn_apply]
    simp only [hS]
    ring
  simp_rw [key]
  rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
    he1, he2]
  have hS1 : ∫ y, S y * deriv normalBump y = (T 0 - T 1) * normalBump (0 : ℝ) :=
    integral_step_mul_deriv T hα1 hαc
  have hβ0 : ∫ y, deriv (tanBump p) y = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun x => (hβ1.differentiable one_ne_zero x).hasDerivAt) hdβi hβi
  rw [hS1, hβ0, normalBump_zero, testFnMass]
  ring

end

end Submission.Obl.br3_distributional_flux_trace_jump
