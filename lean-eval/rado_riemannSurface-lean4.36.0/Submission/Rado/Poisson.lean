import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.TietzeExtension

namespace Submission.Rado

open Complex Filter InnerProductSpace Metric Real Set Topology

noncomputable section

/-- The Cauchy transform of continuous real circle data, regarded as complex-valued data. -/
def circleCauchyTransform (f : ContinuousMap ℂ ℝ) (c : ℂ) (R : NNReal) (w : ℂ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ •
    ∮ z in C(c, (R : ℝ)), (z - w)⁻¹ • ((f z : ℝ) : ℂ)

/-- The holomorphic Herglotz extension associated to continuous real circle data. -/
def herglotzExtension (f : ContinuousMap ℂ ℝ) (c : ℂ) (R : NNReal) (w : ℂ) : ℂ :=
  (2 : ℂ) • circleCauchyTransform f c R w - circleCauchyTransform f c R c

/-- The Poisson integral in the open disk. -/
def poissonInterior (f : ContinuousMap ℂ ℝ) (c : ℂ) (R : NNReal) (w : ℂ) : ℝ :=
  circleAverage (fun z => poissonKernel c w z * f z) c R

/-- The Poisson integral, extended to the closed disk by its boundary limits. -/
def poissonExtension (f : ContinuousMap ℂ ℝ) (c : ℂ) (R : NNReal) : ℂ → ℝ :=
  extendFrom (ball c R) (poissonInterior f c R)

private theorem circleIntegrable_ofReal (f : ContinuousMap ℂ ℝ) (c : ℂ) (R : NNReal) :
    CircleIntegrable (fun z => ((f z : ℝ) : ℂ)) c R := by
  apply ContinuousOn.circleIntegrable R.coe_nonneg
  fun_prop

theorem analyticAt_circleCauchyTransform (f : ContinuousMap ℂ ℝ) (c : ℂ) {R : NNReal}
    (hR : 0 < R) {w : ℂ} (hw : w ∈ ball c R) :
    AnalyticAt ℂ (circleCauchyTransform f c R) w := by
  apply (hasFPowerSeriesOn_cauchy_integral (circleIntegrable_ofReal f c R) hR).analyticAt_of_mem
  simpa [mem_ball, Metric.mem_eball, edist_dist] using hw

theorem analyticAt_herglotzExtension (f : ContinuousMap ℂ ℝ) (c : ℂ) {R : NNReal}
    (hR : 0 < R) {w : ℂ} (hw : w ∈ ball c R) :
    AnalyticAt ℂ (herglotzExtension f c R) w := by
  have h₁ := (analyticAt_circleCauchyTransform f c hR hw).const_smul (c := (2 : ℂ))
  have h₂ : AnalyticAt ℂ (fun _ : ℂ => circleCauchyTransform f c R c) w := analyticAt_const
  change AnalyticAt ℂ ((2 : ℂ) • circleCauchyTransform f c R -
    fun _ => circleCauchyTransform f c R c) w
  exact h₁.sub h₂

private theorem sphere_sub_ne_center {c z : ℂ} {R : NNReal} (hR : 0 < R)
    (hz : z ∈ sphere c R) : z - c ≠ 0 := by
  intro h
  have : z = c := sub_eq_zero.mp h
  subst z
  have hzero : (0 : ℝ) = R := by simpa [mem_sphere] using hz
  exact (NNReal.coe_pos.mpr hR).ne' hzero.symm

private theorem sphere_sub_ne_of_mem_ball {c w z : ℂ} {R : NNReal}
    (hw : w ∈ ball c R) (hz : z ∈ sphere c R) : z - w ≠ 0 := by
  intro h
  have : z = w := sub_eq_zero.mp h
  subst z
  exact (ne_of_lt (mem_ball.mp hw)) (mem_sphere.mp hz)

private theorem circleIntegrable_cauchyKernel (f : ContinuousMap ℂ ℝ) (c : ℂ) {R : NNReal}
    {w : ℂ} (hw : w ∈ ball c R) :
    CircleIntegrable (fun z => (z - w)⁻¹ • ((f z : ℝ) : ℂ)) c R := by
  apply ContinuousOn.circleIntegrable R.coe_nonneg
  apply ContinuousOn.mul
  · apply ContinuousOn.inv₀
    · fun_prop
    intro z hz
    exact sphere_sub_ne_of_mem_ball hw hz
  · fun_prop

private theorem circleIntegrable_centerKernel (f : ContinuousMap ℂ ℝ) (c : ℂ) {R : NNReal}
    (hR : 0 < R) :
    CircleIntegrable (fun z => (z - c)⁻¹ • ((f z : ℝ) : ℂ)) c R := by
  apply ContinuousOn.circleIntegrable R.coe_nonneg
  apply ContinuousOn.mul
  · apply ContinuousOn.inv₀
    · fun_prop
    intro z hz
    exact sphere_sub_ne_center hR hz
  · fun_prop

private theorem circleIntegrable_herglotz (f : ContinuousMap ℂ ℝ) (c : ℂ) {R : NNReal}
    {w : ℂ} (hw : w ∈ ball c R) :
    CircleIntegrable (fun z => herglotzRieszKernel c w z * ((f z : ℝ) : ℂ)) c R := by
  apply ContinuousOn.circleIntegrable R.coe_nonneg
  apply ContinuousOn.mul
  · rw [herglotzRieszKernel_fun_def]
    apply ContinuousOn.div₀
    · fun_prop
    · fun_prop
    intro z hz
    convert sphere_sub_ne_of_mem_ball hw hz using 1
    ring
  · fun_prop

theorem circleAverage_herglotz_eq_extension (f : ContinuousMap ℂ ℝ) (c : ℂ) {R : NNReal}
    (hR : 0 < R) {w : ℂ} (hw : w ∈ ball c R) :
    circleAverage (fun z => herglotzRieszKernel c w z * ((f z : ℝ) : ℂ)) c R =
      herglotzExtension f c R w := by
  have hcw := circleIntegrable_cauchyKernel f c hw
  have hcc := circleIntegrable_centerKernel f c hR
  rw [circleAverage_eq_circleIntegral (NNReal.coe_ne_zero.mpr hR.ne')]
  have hintegrand : ∀ z ∈ sphere c R,
      (z - c)⁻¹ • (herglotzRieszKernel c w z • ((f z : ℝ) : ℂ)) =
        (2 : ℂ) • ((z - w)⁻¹ • ((f z : ℝ) : ℂ)) -
          (z - c)⁻¹ • ((f z : ℝ) : ℂ) := by
    intro z hz
    rw [herglotzRieszKernel_def]
    have hzc := sphere_sub_ne_center hR hz
    have hzw := sphere_sub_ne_of_mem_ball hw hz
    simp only [smul_eq_mul]
    field_simp [hzc, hzw]
    ring
  have hintegral :
      (∮ z in C(c, (R : ℝ)),
        (z - c)⁻¹ • (herglotzRieszKernel c w z * ((f z : ℝ) : ℂ))) =
      ∮ z in C(c, (R : ℝ)),
        (2 : ℂ) • ((z - w)⁻¹ • ((f z : ℝ) : ℂ)) -
          (z - c)⁻¹ • ((f z : ℝ) : ℂ) := by
    apply circleIntegral.integral_congr hR.le
    intro z hz
    change (z - c)⁻¹ * (herglotzRieszKernel c w z * ((f z : ℝ) : ℂ)) =
      (2 : ℂ) * ((z - w)⁻¹ * ((f z : ℝ) : ℂ)) -
        (z - c)⁻¹ * ((f z : ℝ) : ℂ)
    simpa only [smul_eq_mul, mul_assoc] using hintegrand z hz
  have hsplit :
      (∮ z in C(c, (R : ℝ)),
        (2 : ℂ) • ((z - w)⁻¹ • ((f z : ℝ) : ℂ)) -
          (z - c)⁻¹ • ((f z : ℝ) : ℂ)) =
      (∮ z in C(c, (R : ℝ)), (2 : ℂ) • ((z - w)⁻¹ • ((f z : ℝ) : ℂ))) -
        ∮ z in C(c, (R : ℝ)), (z - c)⁻¹ • ((f z : ℝ) : ℂ) := by
    exact circleIntegral.integral_sub (hcw.const_fun_smul (a := (2 : ℂ))) hcc
  rw [hintegral, hsplit]
  simp only [circleIntegral.integral_const_mul, circleCauchyTransform, herglotzExtension,
    smul_eq_mul]
  ring

theorem poissonInterior_eq_re_herglotzExtension (f : ContinuousMap ℂ ℝ) (c : ℂ) {R : NNReal}
    (hR : 0 < R) {w : ℂ} (hw : w ∈ ball c R) :
    poissonInterior f c R w = (herglotzExtension f c R w).re := by
  have hci := circleIntegrable_herglotz f c hw
  calc
    poissonInterior f c R w =
        circleAverage (fun z => (re ∘ herglotzRieszKernel c w) z * f z) c R := by
      rw [poissonInterior, poissonKernel_eq_re_herglotzRieszKernel]
    _ = circleAverage (re ∘
        (fun z => herglotzRieszKernel c w z * ((f z : ℝ) : ℂ))) c R := by
      apply circleAverage_congr_sphere
      intro z _
      simp [Function.comp_apply]
    _ = (circleAverage
        (fun z => herglotzRieszKernel c w z * ((f z : ℝ) : ℂ)) c R).re :=
      reCLM.circleAverage_comp_comm hci
    _ = (herglotzExtension f c R w).re := by
      rw [circleAverage_herglotz_eq_extension f c hR hw]

theorem harmonicOn_poissonInterior (f : ContinuousMap ℂ ℝ) (c : ℂ) {R : NNReal}
    (hR : 0 < R) : HarmonicOnNhd (poissonInterior f c R) (ball c R) := by
  intro w hw
  have heq : poissonInterior f c R =ᶠ[𝓝 w]
      fun z => (herglotzExtension f c R z).re := by
    filter_upwards [isOpen_ball.eventually_mem hw] with z hz
    exact poissonInterior_eq_re_herglotzExtension f c hR hz
  rw [harmonicAt_congr_nhds heq]
  exact AnalyticAt.harmonicAt_re (analyticAt_herglotzExtension f c hR hw)

theorem poissonKernel_nonneg_on_sphere {c w z : ℂ} {R : NNReal}
    (hw : w ∈ ball c R) (hz : z ∈ sphere c R) :
    0 ≤ poissonKernel c w z := by
  rw [poissonKernel_def]
  have hnorm_z : ‖z - c‖ = R := by
    simpa [dist_eq_norm] using mem_sphere.mp hz
  have hnorm_w : ‖w - c‖ < R := by
    simpa [dist_eq_norm] using mem_ball.mp hw
  have hdenom : 0 ≤ ‖(z - c) - (w - c)‖ ^ 2 := sq_nonneg _
  apply div_nonneg
  · rw [hnorm_z]
    exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) R.coe_nonneg).2 hnorm_w.le)
  · exact hdenom

private theorem circleAverage_poissonKernel_eq_one {c w : ℂ} {R : NNReal}
    (hw : w ∈ ball c R) :
    circleAverage (poissonKernel c w) c R = 1 := by
  calc
    circleAverage (poissonKernel c w) c R =
        circleAverage (poissonKernel c w • fun _ => (1 : ℝ)) c R := by
      apply circleAverage_congr_sphere
      intro z _
      change poissonKernel c w z = poissonKernel c w z * 1
      ring
    _ = 1 :=
      (harmonicOnNhd_const (s := closedBall c (R : ℝ))
        (1 : ℝ)).circleAverage_poissonKernel_smul hw

private theorem poissonKernel_le_far {c y z ζ : ℂ} {R : NNReal} {δ : ℝ}
    (hy : y ∈ ball c R) (hz : z ∈ sphere c R) (hζ : ζ ∈ sphere c R)
    (hδ : 0 < δ) (hfar : δ ≤ dist z ζ) (hclose : dist y ζ < δ / 2) :
    poissonKernel c y z ≤ 8 * (R : ℝ) * dist y ζ / δ ^ 2 := by
  have hnorm_z : ‖z - c‖ = R := by
    simpa [dist_eq_norm] using mem_sphere.mp hz
  have hnorm_ζ : ‖ζ - c‖ = R := by
    simpa [dist_eq_norm] using mem_sphere.mp hζ
  have hnorm_y : ‖y - c‖ < R := by
    simpa [dist_eq_norm] using mem_ball.mp hy
  have hradial : (R : ℝ) - ‖y - c‖ ≤ dist y ζ := by
    calc
      (R : ℝ) - ‖y - c‖ = ‖ζ - c‖ - ‖y - c‖ := by rw [hnorm_ζ]
      _ ≤ ‖(ζ - c) - (y - c)‖ := norm_sub_norm_le _ _
      _ = ‖ζ - y‖ := by
        congr 1
        ring
      _ = ‖y - ζ‖ := norm_sub_rev _ _
      _ = dist y ζ := by rw [dist_eq_norm]
  have hnumerator :
      (R : ℝ) ^ 2 - ‖y - c‖ ^ 2 ≤ 2 * (R : ℝ) * dist y ζ := by
    calc
      (R : ℝ) ^ 2 - ‖y - c‖ ^ 2 =
          ((R : ℝ) - ‖y - c‖) * ((R : ℝ) + ‖y - c‖) := by ring
      _ ≤ dist y ζ * ((R : ℝ) + ‖y - c‖) :=
        mul_le_mul_of_nonneg_right hradial (by positivity)
      _ ≤ dist y ζ * (2 * (R : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (dist_nonneg)
        linarith
      _ = 2 * (R : ℝ) * dist y ζ := by ring
  have hdist : δ / 2 < dist z y := by
    have htriangle := dist_triangle z y ζ
    linarith
  have hnorm_denom : ‖(z - c) - (y - c)‖ = dist z y := by
    rw [dist_eq_norm]
    congr 1
    ring
  rw [poissonKernel_def, hnorm_z, hnorm_denom]
  have hdist_sq : 0 < dist z y ^ 2 := sq_pos_of_pos (lt_trans (half_pos hδ) hdist)
  have hδ_sq : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rw [div_le_div_iff₀ hdist_sq hδ_sq]
  calc
    ((R : ℝ) ^ 2 - ‖y - c‖ ^ 2) * δ ^ 2 ≤
        (2 * (R : ℝ) * dist y ζ) * δ ^ 2 :=
      mul_le_mul_of_nonneg_right hnumerator (sq_nonneg _)
    _ ≤ (2 * (R : ℝ) * dist y ζ) * (4 * dist z y ^ 2) := by
      apply mul_le_mul_of_nonneg_left _
      · positivity
      · nlinarith
    _ = 8 * (R : ℝ) * dist y ζ * dist z y ^ 2 := by ring

theorem continuousOn_poissonKernel {c y : ℂ} {R : NNReal}
    (hy : y ∈ ball c R) : ContinuousOn (poissonKernel c y) (sphere c R) := by
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  apply continuous_re.comp_continuousOn
  rw [herglotzRieszKernel_fun_def]
  apply ContinuousOn.div₀
  · fun_prop
  · fun_prop
  intro z hz
  convert sphere_sub_ne_of_mem_ball hy hz using 1
  ring

theorem circleIntegrable_poissonKernel {c y : ℂ} {R : NNReal}
    (hy : y ∈ ball c R) : CircleIntegrable (poissonKernel c y) c R :=
  (continuousOn_poissonKernel hy).circleIntegrable R.coe_nonneg

private theorem abs_poissonInterior_sub_le (f : ContinuousMap ℂ ℝ) (c : ℂ) {R : NNReal}
    {y ζ : ℂ} (hy : y ∈ ball c R) (hζ : ζ ∈ sphere c R)
    {δ η C : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hC : ∀ z ∈ sphere c R, |f z| ≤ C)
    (hnear : ∀ z ∈ sphere c R, dist z ζ < δ → |f z - f ζ| ≤ η)
    (hclose : dist y ζ < δ / 2) :
    |poissonInterior f c R y - f ζ| ≤
      η + (16 * (R : ℝ) * C / δ ^ 2) * dist y ζ := by
  let kernel : ℂ → ℝ := poissonKernel c y
  let difference : ℂ → ℝ := fun z => f z - f ζ
  let farBound : ℝ := 16 * (R : ℝ) * C / δ ^ 2
  have hC_nonneg : 0 ≤ C := by
    exact (abs_nonneg (f ζ)).trans (hC ζ hζ)
  have hfarBound_nonneg : 0 ≤ farBound := by
    dsimp [farBound]
    positivity
  have hkernel : CircleIntegrable kernel c R := circleIntegrable_poissonKernel hy
  have hkernel_continuous : ContinuousOn kernel (sphere c R) :=
    continuousOn_poissonKernel hy
  have hdifference : Continuous difference := by
    dsimp [difference]
    fun_prop
  have hproduct : CircleIntegrable (fun z => kernel z * difference z) c R := by
    apply ContinuousOn.circleIntegrable R.coe_nonneg
    apply ContinuousOn.mul
    · exact hkernel_continuous
    · exact hdifference.continuousOn
  have hpointwise : ∀ z ∈ sphere c R,
      |kernel z * difference z| ≤ η * kernel z + farBound * dist y ζ := by
    intro z hz
    have hkernel_nonneg : 0 ≤ kernel z := poissonKernel_nonneg_on_sphere hy hz
    by_cases hnear_z : dist z ζ < δ
    · rw [abs_mul, abs_of_nonneg hkernel_nonneg]
      calc
        kernel z * |difference z| ≤ kernel z * η :=
          mul_le_mul_of_nonneg_left (hnear z hz hnear_z) hkernel_nonneg
        _ ≤ η * kernel z + farBound * dist y ζ := by
          rw [mul_comm]
          exact le_add_of_nonneg_right (mul_nonneg hfarBound_nonneg dist_nonneg)
    · have hkernel_far : kernel z ≤ 8 * (R : ℝ) * dist y ζ / δ ^ 2 :=
        poissonKernel_le_far hy hz hζ hδ (le_of_not_gt hnear_z) hclose
      have hdifference_bound : |difference z| ≤ 2 * C := by
        dsimp [difference]
        calc
          |f z - f ζ| ≤ |f z| + |f ζ| := abs_sub _ _
          _ ≤ C + C := add_le_add (hC z hz) (hC ζ hζ)
          _ = 2 * C := by ring
      rw [abs_mul, abs_of_nonneg hkernel_nonneg]
      calc
        kernel z * |difference z| ≤
            (8 * (R : ℝ) * dist y ζ / δ ^ 2) * |difference z| :=
          mul_le_mul_of_nonneg_right hkernel_far (abs_nonneg _)
        _ ≤
            (8 * (R : ℝ) * dist y ζ / δ ^ 2) * (2 * C) :=
          mul_le_mul_of_nonneg_left hdifference_bound (by positivity)
        _ = farBound * dist y ζ := by
          dsimp [farBound]
          ring
        _ ≤ η * kernel z + farBound * dist y ζ := by
          exact le_add_of_nonneg_left (mul_nonneg hη hkernel_nonneg)
  have hbound_integrable :
      CircleIntegrable (fun z => η * kernel z + farBound * dist y ζ) c R := by
    apply ContinuousOn.circleIntegrable R.coe_nonneg
    exact (hkernel_continuous.const_mul _).add continuousOn_const
  have hdifference_average :
      poissonInterior f c R y - f ζ =
        circleAverage (fun z => kernel z * difference z) c R := by
    have hkernel_data : CircleIntegrable (fun z => kernel z * f z) c R := by
      apply ContinuousOn.circleIntegrable R.coe_nonneg
      exact hkernel_continuous.mul f.continuous.continuousOn
    have hkernel_const : CircleIntegrable (fun z => kernel z * f ζ) c R := by
      apply ContinuousOn.circleIntegrable R.coe_nonneg
      exact hkernel_continuous.mul continuousOn_const
    rw [poissonInterior]
    change circleAverage (fun z => kernel z * f z) c R - f ζ = _
    rw [show circleAverage (fun z => kernel z * difference z) c R =
        circleAverage (fun z => kernel z * f z) c R -
          circleAverage (fun z => kernel z * f ζ) c R by
      rw [← circleAverage_fun_sub hkernel_data hkernel_const]
      apply circleAverage_congr_sphere
      intro z _
      dsimp [difference]
      ring]
    have hconst_average : circleAverage (fun z => kernel z * f ζ) c R = f ζ := by
      calc
        circleAverage (fun z => kernel z * f ζ) c R =
            circleAverage (fun z => f ζ * kernel z) c R := by
          apply circleAverage_congr_sphere
          intro z _
          exact mul_comm _ _
        _ = f ζ * circleAverage kernel c R := by
          simpa only [smul_eq_mul] using
            (circleAverage_fun_smul (f := kernel) (c := c) (R := (R : ℝ)) (a := f ζ))
        _ = f ζ := by
          rw [circleAverage_poissonKernel_eq_one hy]
          simp
    rw [hconst_average]
  rw [hdifference_average]
  calc
    |circleAverage (fun z => kernel z * difference z) c R| ≤
        circleAverage (fun z => |kernel z * difference z|) c R :=
      abs_circleAverage_le_circleAverage_abs
    _ ≤ circleAverage (fun z => η * kernel z + farBound * dist y ζ) c R :=
      circleAverage_mono hproduct.abs hbound_integrable (fun z hz =>
        hpointwise z (by simpa using hz))
    _ = η + farBound * dist y ζ := by
      have hηkernel : CircleIntegrable (fun z => η * kernel z) c R := by
        apply ContinuousOn.circleIntegrable R.coe_nonneg
        exact hkernel_continuous.const_mul _
      have hconst : CircleIntegrable (fun _ : ℂ => farBound * dist y ζ) c R :=
        circleIntegrable_const _ _ _
      calc
        circleAverage (fun z => η * kernel z + farBound * dist y ζ) c R =
            circleAverage (fun z => η * kernel z) c R +
              circleAverage (fun _ : ℂ => farBound * dist y ζ) c R :=
          circleAverage_fun_add hηkernel hconst
        _ = η * circleAverage kernel c R + farBound * dist y ζ := by
          rw [show circleAverage (fun z => η * kernel z) c R =
              η * circleAverage kernel c R by
            simpa only [smul_eq_mul] using
              (circleAverage_fun_smul (f := kernel) (c := c) (R := (R : ℝ)) (a := η)),
            circleAverage_const]
        _ = η + farBound * dist y ζ := by
          rw [circleAverage_poissonKernel_eq_one hy]
          ring
    _ = η + (16 * (R : ℝ) * C / δ ^ 2) * dist y ζ := by rfl

theorem tendsto_poissonInterior_boundary (f : ContinuousMap ℂ ℝ) (c : ℂ) {R : NNReal}
    (hR : 0 < R) {ζ : ℂ} (hζ : ζ ∈ sphere c R) :
    Tendsto (poissonInterior f c R) (𝓝[ball c R] ζ) (𝓝 (f ζ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hlocal⟩ :=
    (Metric.continuousAt_iff.mp f.continuous.continuousAt) (ε / 2) (half_pos hε)
  obtain ⟨C, hC⟩ :=
    ((isCompact_sphere c (R : ℝ)).image_of_continuousOn
      f.continuous.continuousOn).isBounded.exists_norm_le
  have hC' : ∀ z ∈ sphere c R, |f z| ≤ C := by
    intro z hz
    simpa [Real.norm_eq_abs] using hC (f z) ⟨z, hz, rfl⟩
  have hC_nonneg : 0 ≤ C := (abs_nonneg (f ζ)).trans (hC' ζ hζ)
  let farBound : ℝ := 16 * (R : ℝ) * C / δ ^ 2
  have hfarBound_nonneg : 0 ≤ farBound := by
    dsimp [farBound]
    positivity
  let ρ : ℝ := min (δ / 2) (ε / (2 * (farBound + 1)))
  have hρ : 0 < ρ := by
    dsimp [ρ]
    apply lt_min (half_pos hδ)
    positivity
  have hρ_eventually : ∀ᶠ y in 𝓝[ball c R] ζ, dist y ζ < ρ := by
    have hball : ∀ᶠ y in 𝓝 ζ, y ∈ ball ζ ρ := Metric.ball_mem_nhds ζ hρ
    exact (hball.filter_mono inf_le_left).mono fun y hy => mem_ball.mp hy
  filter_upwards [hρ_eventually, self_mem_nhdsWithin] with y hyρ hy
  have hyδ : dist y ζ < δ / 2 := hyρ.trans_le (min_le_left _ _)
  have hnear : ∀ z ∈ sphere c R, dist z ζ < δ → |f z - f ζ| ≤ ε / 2 := by
    intro z _ hz
    have := hlocal hz
    simpa [Real.dist_eq] using this.le
  have hbound := abs_poissonInterior_sub_le f c hy hζ hδ (half_pos hε).le hC' hnear hyδ
  have hy_small : dist y ζ < ε / (2 * (farBound + 1)) :=
    hyρ.trans_le (min_le_right _ _)
  have hfarBound_lt : farBound * dist y ζ < ε / 2 := by
    have hlarger : farBound * dist y ζ ≤ (farBound + 1) * dist y ζ := by
      exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    have hscaled := mul_lt_mul_of_pos_left hy_small (by linarith : 0 < farBound + 1)
    have hsimplify : (farBound + 1) * (ε / (2 * (farBound + 1))) = ε / 2 := by
      field_simp
    exact hlarger.trans_lt (hsimplify ▸ hscaled)
  rw [Real.dist_eq]
  exact hbound.trans_lt (by linarith)

theorem poissonExtension_eq_interior (f : ContinuousMap ℂ ℝ) (c : ℂ) {R : NNReal}
    (hR : 0 < R) {w : ℂ} (hw : w ∈ ball c R) :
    poissonExtension f c R w = poissonInterior f c R w := by
  apply extendFrom_extends (x := w)
  · exact (harmonicOn_poissonInterior f c hR).continuousOn
  · exact hw

theorem poissonExtension_eq_boundary (f : ContinuousMap ℂ ℝ) (c : ℂ) {R : NNReal}
    (hR : 0 < R) : EqOn (poissonExtension f c R) f (sphere c R) := by
  intro ζ hζ
  apply extendFrom_eq
  · rw [closure_ball c (NNReal.coe_ne_zero.mpr hR.ne')]
    exact sphere_subset_closedBall hζ
  · exact tendsto_poissonInterior_boundary f c hR hζ

theorem continuousOn_poissonExtension (f : ContinuousMap ℂ ℝ) (c : ℂ) {R : NNReal}
    (hR : 0 < R) : ContinuousOn (poissonExtension f c R) (closedBall c R) := by
  apply continuousOn_extendFrom
  · intro w hw
    rwa [closure_ball c (NNReal.coe_ne_zero.mpr hR.ne')]
  · intro w hw
    by_cases hw_ball : w ∈ ball c R
    · refine ⟨poissonInterior f c R w, ?_⟩
      exact ((harmonicOn_poissonInterior f c hR w hw_ball).1.continuousAt.tendsto).mono_left
        inf_le_left
    · have hw_sphere : w ∈ sphere c R := by
        rw [← closedBall_sdiff_ball]
        exact ⟨hw, hw_ball⟩
      exact ⟨f w, tendsto_poissonInterior_boundary f c hR hw_sphere⟩

theorem harmonicOn_poissonExtension (f : ContinuousMap ℂ ℝ) (c : ℂ) {R : NNReal}
    (hR : 0 < R) : HarmonicOnNhd (poissonExtension f c R) (ball c R) := by
  intro w hw
  have heq : poissonExtension f c R =ᶠ[𝓝 w] poissonInterior f c R := by
    filter_upwards [isOpen_ball.eventually_mem hw] with z hz
    exact poissonExtension_eq_interior f c hR hz
  rw [harmonicAt_congr_nhds heq]
  exact harmonicOn_poissonInterior f c hR w hw

/-- A continuous solution of the Dirichlet problem on a nondegenerate Euclidean disk. -/
structure DiskDirichletSolution (c : ℂ) (R : NNReal) (boundary : ℂ → ℝ) where
  u : ℂ → ℝ
  continuousOn_closedBall : ContinuousOn u (closedBall c R)
  harmonicOn_ball : HarmonicOnNhd u (ball c R)
  eqOn_sphere : EqOn u boundary (sphere c R)

namespace DiskDirichletSolution

theorem leOn_closedBall {c : ℂ} {R : NNReal} {firstBoundary secondBoundary : ℂ → ℝ}
    (first : DiskDirichletSolution c R firstBoundary)
    (second : DiskDirichletSolution c R secondBoundary)
    (hboundary : ∀ z ∈ sphere c R, firstBoundary z ≤ secondBoundary z) :
    ∀ z ∈ closedBall c R, first.u z ≤ second.u z := by
  intro w hw
  by_cases hw_ball : w ∈ ball c R
  · have hfirst :=
      (HarmonicContOnCl.mk_ball first.harmonicOn_ball
        first.continuousOn_closedBall).circleAverage_poissonKernel_smul hw_ball
    have hsecond :=
      (HarmonicContOnCl.mk_ball second.harmonicOn_ball
        second.continuousOn_closedBall).circleAverage_poissonKernel_smul hw_ball
    rw [← hfirst, ← hsecond]
    apply circleAverage_mono
    · exact (continuousOn_poissonKernel hw_ball).mul
        (first.continuousOn_closedBall.mono sphere_subset_closedBall) |>.circleIntegrable
          R.coe_nonneg
    · exact (continuousOn_poissonKernel hw_ball).mul
        (second.continuousOn_closedBall.mono sphere_subset_closedBall) |>.circleIntegrable
          R.coe_nonneg
    · intro z hz
      have hz' : z ∈ sphere c (R : ℝ) := by simpa using hz
      change poissonKernel c w z * first.u z ≤ poissonKernel c w z * second.u z
      apply mul_le_mul_of_nonneg_left _ (poissonKernel_nonneg_on_sphere hw_ball hz')
      rw [first.eqOn_sphere hz', second.eqOn_sphere hz']
      exact hboundary z hz'
  · have hw_sphere : w ∈ sphere c R := by
      rw [← closedBall_sdiff_ball]
      exact ⟨hw, hw_ball⟩
    rw [first.eqOn_sphere hw_sphere, second.eqOn_sphere hw_sphere]
    exact hboundary w hw_sphere

theorem dist_leOn_closedBall {c : ℂ} {R : NNReal}
    {firstBoundary secondBoundary : ℂ → ℝ}
    (first : DiskDirichletSolution c R firstBoundary)
    (second : DiskDirichletSolution c R secondBoundary) {ε : ℝ}
    (hboundary : ∀ z ∈ sphere c R, dist (firstBoundary z) (secondBoundary z) ≤ ε) :
    ∀ z ∈ closedBall c R, dist (first.u z) (second.u z) ≤ ε := by
  let secondPlus : DiskDirichletSolution c R (fun z => secondBoundary z + ε) := {
    u := fun z => second.u z + ε
    continuousOn_closedBall := second.continuousOn_closedBall.add continuousOn_const
    harmonicOn_ball := second.harmonicOn_ball.add (harmonicOnNhd_const ε)
    eqOn_sphere := by
      intro z hz
      change second.u z + ε = secondBoundary z + ε
      rw [second.eqOn_sphere hz]
  }
  let firstPlus : DiskDirichletSolution c R (fun z => firstBoundary z + ε) := {
    u := fun z => first.u z + ε
    continuousOn_closedBall := first.continuousOn_closedBall.add continuousOn_const
    harmonicOn_ball := first.harmonicOn_ball.add (harmonicOnNhd_const ε)
    eqOn_sphere := by
      intro z hz
      change first.u z + ε = firstBoundary z + ε
      rw [first.eqOn_sphere hz]
  }
  have hfirst_le : ∀ z ∈ closedBall c R, first.u z ≤ secondPlus.u z := by
    apply first.leOn_closedBall secondPlus
    intro z hz
    have := hboundary z hz
    rw [Real.dist_eq, abs_le] at this
    linarith
  have hsecond_le : ∀ z ∈ closedBall c R, second.u z ≤ firstPlus.u z := by
    apply second.leOn_closedBall firstPlus
    intro z hz
    have := hboundary z hz
    rw [Real.dist_eq, abs_le] at this
    linarith
  intro z hz
  rw [Real.dist_eq, abs_le]
  have h₁ := hsecond_le z hz
  have h₂ := hfirst_le z hz
  dsimp [firstPlus, secondPlus] at h₁ h₂
  constructor <;> linarith

theorem eqOn_closedBall {c : ℂ} {R : NNReal} {boundary : ℂ → ℝ}
    (first second : DiskDirichletSolution c R boundary) :
    EqOn first.u second.u (closedBall c R) := by
  intro w hw
  by_cases hw_ball : w ∈ ball c R
  · have hfirst :=
      (HarmonicContOnCl.mk_ball first.harmonicOn_ball
        first.continuousOn_closedBall).circleAverage_poissonKernel_smul hw_ball
    have hsecond :=
      (HarmonicContOnCl.mk_ball second.harmonicOn_ball
        second.continuousOn_closedBall).circleAverage_poissonKernel_smul hw_ball
    rw [← hfirst, ← hsecond]
    apply circleAverage_congr_sphere
    intro z hz
    have hz' : z ∈ sphere c (R : ℝ) := by simpa using hz
    change poissonKernel c w z * first.u z = poissonKernel c w z * second.u z
    rw [first.eqOn_sphere hz', second.eqOn_sphere hz']
  · have hw_sphere : w ∈ sphere c R := by
      rw [← closedBall_sdiff_ball]
      exact ⟨hw, hw_ball⟩
    rw [first.eqOn_sphere hw_sphere, second.eqOn_sphere hw_sphere]

end DiskDirichletSolution

/-- The Poisson construction solves the disk Dirichlet problem for arbitrary continuous boundary
data. This is the local harmonic-replacement theorem used by Perron's method. -/
theorem exists_diskDirichletSolution (c : ℂ) {R : NNReal} (hR : 0 < R)
    (boundary : ℂ → ℝ) (hboundary : ContinuousOn boundary (sphere c R)) :
    Nonempty (DiskDirichletSolution c R boundary) := by
  let boundaryMap : ContinuousMap (sphere c R) ℝ :=
    ⟨fun z => boundary z, hboundary.restrict⟩
  obtain ⟨f, hf⟩ := boundaryMap.exists_restrict_eq (isClosed_sphere : IsClosed (sphere c R))
  have hf_boundary : EqOn f boundary (sphere c R) := by
    intro z hz
    have hvalue := congrArg (fun g : ContinuousMap (sphere c R) ℝ => g ⟨z, hz⟩) hf
    change f z = boundary z at hvalue
    exact hvalue
  exact ⟨{
    u := poissonExtension f c R
    continuousOn_closedBall := continuousOn_poissonExtension f c hR
    harmonicOn_ball := harmonicOn_poissonExtension f c hR
    eqOn_sphere := (poissonExtension_eq_boundary f c hR).trans hf_boundary
  }⟩

/-- A disk Dirichlet solution transported through a complex coordinate chart. Harmonicity is
stated in the chosen coordinate, which is the form needed by local harmonic replacement. -/
structure CoordinateDiskDirichletSolution {X : Type*} [TopologicalSpace X]
    (chart : OpenPartialHomeomorph X ℂ) (c : ℂ) (R : NNReal) (boundary : X → ℝ) where
  u : X → ℝ
  continuousOn_closedDisk :
    ContinuousOn u (chart.source ∩ chart ⁻¹' closedBall c R)
  harmonicOn_ball_inCoordinates : HarmonicOnNhd (u ∘ chart.symm) (ball c R)
  eqOn_boundaryCircle :
    EqOn u boundary (chart.source ∩ chart ⁻¹' sphere c R)

/-- Transport the Poisson disk solution through an open complex coordinate chart. -/
theorem exists_coordinateDiskDirichletSolution {X : Type*} [TopologicalSpace X]
    (chart : OpenPartialHomeomorph X ℂ) (c : ℂ) {R : NNReal} (hR : 0 < R)
    (hclosedBall : closedBall c R ⊆ chart.target) (boundary : X → ℝ)
    (hboundary : ContinuousOn (boundary ∘ chart.symm) (sphere c R)) :
    Nonempty (CoordinateDiskDirichletSolution chart c R boundary) := by
  let coordinateBoundary : ℂ → ℝ := boundary ∘ chart.symm
  let solution : DiskDirichletSolution c R coordinateBoundary :=
    Classical.choice (exists_diskDirichletSolution c hR coordinateBoundary hboundary)
  let transported : X → ℝ := fun x => solution.u (chart x)
  have hcontinuous :
      ContinuousOn transported (chart.source ∩ chart ⁻¹' closedBall c R) := by
    exact solution.continuousOn_closedBall.comp
      (chart.continuousOn.mono inter_subset_left) fun x hx => hx.2
  have hharmonic : HarmonicOnNhd (transported ∘ chart.symm) (ball c R) := by
    intro z hz
    have heq : transported ∘ chart.symm =ᶠ[𝓝 z] solution.u := by
      filter_upwards [isOpen_ball.eventually_mem hz] with w hw
      change solution.u (chart (chart.symm w)) = solution.u w
      rw [chart.right_inv (hclosedBall (ball_subset_closedBall hw))]
    rw [harmonicAt_congr_nhds heq]
    exact solution.harmonicOn_ball z hz
  have hboundary_eq :
      EqOn transported boundary (chart.source ∩ chart ⁻¹' sphere c R) := by
    intro x hx
    change solution.u (chart x) = boundary x
    rw [solution.eqOn_sphere hx.2]
    change boundary (chart.symm (chart x)) = boundary x
    rw [chart.left_inv hx.1]
  exact ⟨{
    u := transported
    continuousOn_closedDisk := hcontinuous
    harmonicOn_ball_inCoordinates := hharmonic
    eqOn_boundaryCircle := hboundary_eq
  }⟩

end

end Submission.Rado
