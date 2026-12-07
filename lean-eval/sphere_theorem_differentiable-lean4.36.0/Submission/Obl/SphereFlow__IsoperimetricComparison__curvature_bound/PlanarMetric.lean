import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.ScalarJets
import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.BilinearMoments
import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.IntegralCalculus

open Set Filter MeasureTheory
open scoped Topology

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound

/-- A metric in coordinates that are orthonormal to first order at the center. -/
structure PlanarMetricJet where
  g₁₁ : ℝ × ℝ → ℝ
  g₁₂ : ℝ × ℝ → ℝ
  g₂₂ : ℝ × ℝ → ℝ
  smooth₁₁ : ContDiffAt ℝ 2 g₁₁ 0
  smooth₁₂ : ContDiffAt ℝ 2 g₁₂ 0
  smooth₂₂ : ContDiffAt ℝ 2 g₂₂ 0
  value₁₁ : g₁₁ 0 = 1
  value₁₂ : g₁₂ 0 = 0
  value₂₂ : g₂₂ 0 = 1
  first₁₁ : fderiv ℝ g₁₁ 0 = 0
  first₁₂ : fderiv ℝ g₁₂ 0 = 0
  first₂₂ : fderiv ℝ g₂₂ 0 = 0

lemma contDiffAt_line_zero {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → ℝ} (hf : ContDiffAt ℝ 2 f 0) (p : P) :
    ContDiffAt ℝ 2 (fun r : ℝ => f (r • p)) 0 := by
  have hs : ContDiffAt ℝ 2 (fun r : ℝ => r • p) 0 := contDiffAt_id.smul contDiffAt_const
  apply ContDiffAt.comp 0 _ hs
  simpa only [zero_smul] using hf

lemma contDiffAt_smul_family_zero {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → ℝ} (hf : ContDiffAt ℝ 2 f 0) (p : P) :
    ContDiffAt ℝ 2 (fun q : ℝ × P => f (q.1 • q.2)) (0, p) := by
  have hs : ContDiffAt ℝ 2 (fun q : ℝ × P => q.1 • q.2) (0, p) :=
    contDiffAt_fst.smul contDiffAt_snd
  apply ContDiffAt.comp (0, p) _ hs
  simpa only [zero_smul] using hf

lemma deriv_line_zero {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hfirst : fderiv ℝ f 0 = 0) (p : P) :
    deriv (fun r : ℝ => f (r • p)) 0 = 0 := by
  rw [deriv_line p (by simpa using hf.differentiableAt (by norm_num)), zero_smul, hfirst]
  rfl

namespace PlanarMetricJet

variable (J : PlanarMetricJet)

def second₁₁ := fderiv ℝ (fderiv ℝ J.g₁₁) 0
def second₁₂ := fderiv ℝ (fderiv ℝ J.g₁₂) 0
def second₂₂ := fderiv ℝ (fderiv ℝ J.g₂₂) 0

def curvature : ℝ := J.second₁₂ e₁ e₂ - (J.second₁₁ e₂ e₂ + J.second₂₂ e₁ e₁) / 2

def areaFamily (q : ℝ × (ℝ × ℝ)) : ℝ :=
  Real.sqrt (J.g₁₁ (q.1 • q.2) * J.g₂₂ (q.1 • q.2) - J.g₁₂ (q.1 • q.2) ^ 2)

def lengthFamily (q : ℝ × ℝ) : ℝ :=
  Real.sqrt (Real.sin q.2 ^ 2 * J.g₁₁ (q.1 • circle q.2) +
    (-2 * Real.sin q.2 * Real.cos q.2) * J.g₁₂ (q.1 • circle q.2) +
    Real.cos q.2 ^ 2 * J.g₂₂ (q.1 • circle q.2))

def reducedArea (r : ℝ) : ℝ := ∫ p in unitDisk, J.areaFamily (r, p)
def reducedLength (r : ℝ) : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), J.lengthFamily (r, θ)

lemma areaFamily_zero (p : ℝ × ℝ) : J.areaFamily (0, p) = 1 := by
  simp [areaFamily, J.value₁₁, J.value₁₂, J.value₂₂]

lemma lengthFamily_zero (θ : ℝ) : J.lengthFamily (0, θ) = 1 := by
  simp [lengthFamily, J.value₁₁, J.value₁₂, J.value₂₂, Real.sin_sq_add_cos_sq]

lemma areaFamily_smooth (p : ℝ × ℝ) : ContDiffAt ℝ 2 J.areaFamily (0, p) := by
  have hf := contDiffAt_smul_family_zero J.smooth₁₁ p
  have hg := contDiffAt_smul_family_zero J.smooth₂₂ p
  have hh := contDiffAt_smul_family_zero J.smooth₁₂ p
  apply ((hf.mul hg).sub (hh.pow 2)).sqrt
  simp [J.value₁₁, J.value₁₂, J.value₂₂]

lemma lengthFamily_smooth (θ : ℝ) : ContDiffAt ℝ 2 J.lengthFamily (0, θ) := by
  have hs : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => q.1 • circle q.2) (0, θ) := by
    unfold circle
    fun_prop
  have hf : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => J.g₁₁ (q.1 • circle q.2)) (0, θ) :=
    by apply ContDiffAt.comp (0, θ) _ hs; simpa only [zero_smul] using J.smooth₁₁
  have hg : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => J.g₁₂ (q.1 • circle q.2)) (0, θ) :=
    by apply ContDiffAt.comp (0, θ) _ hs; simpa only [zero_smul] using J.smooth₁₂
  have hh : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => J.g₂₂ (q.1 • circle q.2)) (0, θ) :=
    by apply ContDiffAt.comp (0, θ) _ hs; simpa only [zero_smul] using J.smooth₂₂
  apply (((contDiffAt_snd.sin.pow 2).mul hf).add
    (((contDiffAt_const.mul contDiffAt_snd.sin).mul contDiffAt_snd.cos).mul hg)).add
      ((contDiffAt_snd.cos.pow 2).mul hh) |>.sqrt
  simp [J.value₁₁, J.value₁₂, J.value₂₂, Real.sin_sq_add_cos_sq]

lemma areaFamily_jets (p : ℝ × ℝ) :
    parameterDeriv J.areaFamily (0, p) = 0 ∧
    parameterDeriv (parameterDeriv J.areaFamily) (0, p) =
      (J.second₁₁ p p + J.second₂₂ p p) / 2 := by
  have h := determinant_density_jets (contDiffAt_line_zero J.smooth₁₁ p)
    (contDiffAt_line_zero J.smooth₂₂ p) (contDiffAt_line_zero J.smooth₁₂ p)
    (by simpa using J.value₁₁) (by simpa using J.value₂₂) (by simpa using J.value₁₂)
    (deriv_line_zero J.smooth₁₁ J.first₁₁ p) (deriv_line_zero J.smooth₂₂ J.first₂₂ p)
    (deriv_line_zero J.smooth₁₂ J.first₁₂ p)
  rw [parameterDeriv_eq_deriv ((J.areaFamily_smooth p).differentiableAt (by norm_num)),
    parameterDeriv_twice_eq_deriv (J.areaFamily_smooth p)]
  simpa only [areaFamily, second_deriv_line J.smooth₁₁,
    second_deriv_line J.smooth₂₂, second₁₁, second₂₂] using h

lemma lengthFamily_jets (θ : ℝ) :
    parameterDeriv J.lengthFamily (0, θ) = 0 ∧
    parameterDeriv (parameterDeriv J.lengthFamily) (0, θ) =
      (Real.sin θ ^ 2 * J.second₁₁ (circle θ) (circle θ) +
        (-2 * Real.sin θ * Real.cos θ) * J.second₁₂ (circle θ) (circle θ) +
        Real.cos θ ^ 2 * J.second₂₂ (circle θ) (circle θ)) / 2 := by
  have h := length_density_jets (contDiffAt_line_zero J.smooth₁₁ (circle θ))
    (contDiffAt_line_zero J.smooth₁₂ (circle θ)) (contDiffAt_line_zero J.smooth₂₂ (circle θ))
    (by simpa using J.value₁₁) (by simpa using J.value₁₂) (by simpa using J.value₂₂)
    (deriv_line_zero J.smooth₁₁ J.first₁₁ (circle θ))
    (deriv_line_zero J.smooth₁₂ J.first₁₂ (circle θ))
    (deriv_line_zero J.smooth₂₂ J.first₂₂ (circle θ))
    (b := -2 * Real.sin θ * Real.cos θ) (Real.sin_sq_add_cos_sq θ)
  rw [parameterDeriv_eq_deriv ((J.lengthFamily_smooth θ).differentiableAt (by norm_num)),
    parameterDeriv_twice_eq_deriv (J.lengthFamily_smooth θ)]
  simpa only [lengthFamily, second_deriv_line J.smooth₁₁,
    second_deriv_line J.smooth₁₂, second_deriv_line J.smooth₂₂, second₁₁, second₁₂, second₂₂] using h

lemma reducedLength_eq_setIntegral (r : ℝ) :
    J.reducedLength r = ∫ θ in Icc (0 : ℝ) (2 * Real.pi), J.lengthFamily (r, θ) := by
  rw [reducedLength, intervalIntegral.integral_of_le (by positivity), integral_Icc_eq_integral_Ioc]

lemma reducedArea_zero : J.reducedArea 0 = Real.pi := by
  simp only [reducedArea, J.areaFamily_zero, integral_unitDisk_one]

lemma reducedLength_zero : J.reducedLength 0 = 2 * Real.pi := by
  simp [reducedLength, J.lengthFamily_zero]

lemma reducedArea_continuousAt : ContinuousAt J.reducedArea 0 :=
  (hasDerivAt_integral_smooth_family unitDisk_isCompact (fun p _ => J.areaFamily_smooth p)).continuousAt

lemma reducedLength_continuousAt : ContinuousAt J.reducedLength 0 := by
  have h := (hasDerivAt_integral_smooth_family (μ := volume)
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))
    (fun θ _ => J.lengthFamily_smooth θ)).continuousAt
  simpa only [← J.reducedLength_eq_setIntegral] using h

def areaCoefficient : ℝ := Real.pi / 16 *
  (J.second₁₁ e₁ e₁ + J.second₁₁ e₂ e₂ + J.second₂₂ e₁ e₁ + J.second₂₂ e₂ e₂)

def lengthCoefficient : ℝ := Real.pi / 16 *
  (J.second₁₁ e₁ e₁ + 3 * J.second₁₁ e₂ e₂ + 3 * J.second₂₂ e₁ e₁ + J.second₂₂ e₂ e₂ -
    2 * (J.second₁₂ e₁ e₂ + J.second₁₂ e₂ e₁))

lemma area_second_integral :
    (∫ p in unitDisk, parameterDeriv (parameterDeriv J.areaFamily) (0, p)) / 2 =
      J.areaCoefficient := by
  have hjet (p : ℝ × ℝ) := (J.areaFamily_jets p).2
  simp_rw [hjet]
  rw [integral_div, integral_add, integral_unitDisk_bilinear, integral_unitDisk_bilinear]
  · unfold areaCoefficient
    ring
  all_goals apply ContinuousOn.integrableOn_compact unitDisk_isCompact; fun_prop

lemma length_second_integral :
    (∫ θ in Icc (0 : ℝ) (2 * Real.pi),
      parameterDeriv (parameterDeriv J.lengthFamily) (0, θ)) / 2 = J.lengthCoefficient := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
  have hjet (θ : ℝ) : parameterDeriv (parameterDeriv J.lengthFamily) (0, θ) =
      (1 * (J.second₁₁ (circle θ) (circle θ) * Real.sin θ ^ 2) +
        (-2) * (J.second₁₂ (circle θ) (circle θ) * (Real.sin θ * Real.cos θ)) +
        1 * (J.second₂₂ (circle θ) (circle θ) * Real.cos θ ^ 2)) / 2 := by
    rw [(J.lengthFamily_jets θ).2]
    ring
  simp_rw [hjet]
  rw [intervalIntegral.integral_div, integral_circle_linear_three
    (by unfold circle; fun_prop) (by unfold circle; fun_prop) (by unfold circle; fun_prop),
    integral_circle_bilinear_sin_sq, integral_circle_bilinear_sin_cos,
    integral_circle_bilinear_cos_sq]
  unfold lengthCoefficient
  ring

lemma reducedArea_second_order :
    Tendsto (fun r => (J.reducedArea r - Real.pi) / r ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 J.areaCoefficient) := by
  have h := integral_second_order_smooth_family (μ := volume) unitDisk_isCompact
    (fun p _ => J.areaFamily_smooth p) (fun p _ => (J.areaFamily_jets p).1)
  rw [J.area_second_integral] at h
  change Tendsto (fun r => (J.reducedArea r - J.reducedArea 0) / r ^ 2)
    (𝓝[>] (0 : ℝ)) (𝓝 J.areaCoefficient) at h
  simpa only [J.reducedArea_zero] using h

lemma reducedLength_second_order :
    Tendsto (fun r => (J.reducedLength r - 2 * Real.pi) / r ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 J.lengthCoefficient) := by
  have h := integral_second_order_smooth_family (μ := volume)
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))
    (fun θ _ => J.lengthFamily_smooth θ) (fun θ _ => (J.lengthFamily_jets θ).1)
  rw [J.length_second_integral] at h
  simpa only [← J.reducedLength_eq_setIntegral, J.reducedLength_zero] using h

lemma coefficient_curvature : 4 * (J.areaCoefficient - J.lengthCoefficient) / Real.pi =
    J.curvature := by
  have hs := (J.smooth₁₂.isSymmSndFDerivAt (by norm_num)).eq e₂ e₁
  change J.second₁₂ e₂ e₁ = J.second₁₂ e₁ e₂ at hs
  unfold areaCoefficient lengthCoefficient curvature
  rw [hs]
  field_simp
  ring

/-- Every metric whose first derivatives vanish has the same disk deficit
coefficient as its sectional curvature at the center. -/
theorem deficit_limit :
    Tendsto (fun r => (4 * Real.pi * (r ^ 2 * J.reducedArea r) -
      (r * J.reducedLength r) ^ 2) / (r ^ 2 * J.reducedArea r) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 J.curvature) := by
  have ha : Tendsto J.reducedArea (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
    simpa only [J.reducedArea_zero] using
      J.reducedArea_continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hb : Tendsto J.reducedLength (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi)) := by
    simpa only [J.reducedLength_zero] using
      J.reducedLength_continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [J.coefficient_curvature] using
    disk_deficit_limit ha hb J.reducedArea_second_order J.reducedLength_second_order

lemma area_tendsto_zero : Tendsto (fun r => r ^ 2 * J.reducedArea r)
    (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := ((continuousAt_id.pow 2).mul J.reducedArea_continuousAt).tendsto
  simpa only [Pi.mul_def, Pi.pow_def, id_eq, zero_pow (by decide : 2 ≠ 0), zero_mul] using h.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

lemma area_eventually_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ^ 2 * J.reducedArea r := by
  have h : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < J.reducedArea r :=
    J.reducedArea_continuousAt.eventually
      (eventually_gt_nhds (by simpa only [J.reducedArea_zero] using Real.pi_pos))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hra hr
  exact mul_pos (sq_pos_of_pos hr) hra

theorem curvature_le_of_comparison {k z : ℝ} (hk : 0 < k) (hz : 0 < z)
    (hc : ∀ᶠ r in 𝓝[>] (0 : ℝ), 16 * Real.pi ^ 2 / k *
      rosenauProfile z (k * (r ^ 2 * J.reducedArea r) / (4 * Real.pi)) ≤
        (r * J.reducedLength r) ^ 2) :
    J.curvature ≤ k * (z * Real.cosh z / Real.sinh z) :=
  curvature_le_of_disk_comparison hk hz J.area_tendsto_zero J.area_eventually_pos J.deficit_limit hc

end PlanarMetricJet

end Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound
