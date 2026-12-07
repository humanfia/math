import Submission.Obl.Root.TransportSupportGrowth

open Set Metric MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace Submission.Obl.Root
open Submission.Obl.Entropy__smooth_approximation

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

lemma quadratic_upper_envelope {V : E → ℝ} (hV : SmoothPotential V) :
    ∃ b B : ℝ, 0 < b ∧ ∀ x : E, V x ≤ b * ‖x‖^2 + B := by
  obtain ⟨hVs, c, C, hc, hC, hess⟩ := hV
  have hCp : 0 < C := hc.trans_le hC
  let L := fderiv ℝ V 0
  refine ⟨C+1, V 0 + ‖L‖^2, by positivity, ?_⟩
  intro x
  have h := HessianTaylor.quadratic_upper
    (hVs.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤)))
    (fun x v => (hess x v).2) 0 x
  simp only [zero_add] at h
  have hlin : L x ≤ ‖L‖ * ‖x‖ := by
    have ht := L.le_opNorm x
    rw [Real.norm_eq_abs] at ht
    exact (abs_le.mp ht).2
  change V x ≤ V 0 + L x + C / 2 * ‖x‖^2 at h
  nlinarith [sq_nonneg (‖L‖-‖x‖), mul_nonneg hCp.le (sq_nonneg ‖x‖)]

/-- A regular density supplies Gaussian lower bounds for fixed-radius balls. -/
lemma regular_density_ball_lower_bound {V : E → ℝ} (hV : Regular V) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ z : E,
      c * Real.exp (-b * (1+‖z‖)^2) ≤
        (volume.withDensity (fun x => ENNReal.ofReal (density V x))).real (ball z (1/2:ℝ)) := by
  obtain ⟨b,B,hb,hupper⟩ := quadratic_upper_envelope hV.1
  let d := Real.exp (-B)
  have hd : 0 < d := Real.exp_pos _
  have hv : 0 < (volume : Measure E).real (ball 0 (1/2:ℝ)) := by
    apply ENNReal.toReal_pos
    · exact (measure_ball_pos volume 0 (by norm_num : (0:ℝ)<1/2)).ne'
    · exact measure_ball_lt_top.ne
  refine ⟨b,d*(volume : Measure E).real (ball 0 (1/2:ℝ)),hb,mul_pos hd hv,?_⟩
  intro z
  let g := d*Real.exp (-b*(1+‖z‖)^2)
  have hg : 0 ≤ g := mul_nonneg hd.le (Real.exp_pos _).le
  have hl : ENNReal.ofReal g * volume (ball z (1/2:ℝ)) ≤
      volume.withDensity (fun x => ENNReal.ofReal (density V x)) (ball z (1/2:ℝ)) := by
    rw [withDensity_apply _ isOpen_ball.measurableSet]
    calc
      _ = ∫⁻ _ in ball z (1/2:ℝ), ENNReal.ofReal g := by simp [mul_comm]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
        apply ENNReal.ofReal_le_ofReal
        change Real.exp (-B)*Real.exp (-b*(1+‖z‖)^2) ≤ Real.exp (-V x)
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hn : ‖x‖ ≤ 1+‖z‖ := by
          have ht := norm_add_le (x-z) z
          rw [sub_add_cancel] at ht
          have hh : ‖x-z‖ < (1/2:ℝ) := by simpa only [mem_ball,dist_eq_norm] using hx
          linarith
        have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hn 2) hb.le
        linarith [hupper x]
  haveI hfin : IsFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (density V x))) := by
    apply isFiniteMeasure_withDensity
    exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le)).mp hV.2.1.hasFiniteIntegral).ne
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) hl
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hg, Measure.addHaar_ball_center] at ht
  change g * (volume : Measure E).real (ball 0 (1/2:ℝ)) ≤ _ at ht
  simpa only [Measure.real, g, mul_assoc, mul_left_comm, mul_comm] using ht

/-- The standard Gaussian has a positive squared-norm exponential moment. -/
lemma gaussian_integrable_exp_norm_sq :
    Integrable (fun x : E => Real.exp ((1/4:ℝ)*‖x‖^2)) (stdGaussian E) := by
  rw [stdGaussian_eq_withDensity]
  apply (integrable_withDensity_iff_integrable_smul₀'
    (show AEMeasurable (fun x : E => ENNReal.ofReal
      (((Real.sqrt (2*Real.pi))⁻¹)^m * gaussianKernel x)) volume by unfold gaussianKernel; fun_prop)
    (by simp)).2
  have hnon (x : E) : 0 ≤ ((Real.sqrt (2*Real.pi))⁻¹)^m * gaussianKernel x := by
    unfold gaussianKernel
    positivity
  simp only [ENNReal.toReal_ofReal (hnon _), smul_eq_mul]
  convert! (integrable_exp_neg_norm_sq (m := m) (by norm_num : (0:ℝ)<1/4)).const_mul
    (((Real.sqrt (2*Real.pi))⁻¹)^m) using 1
  ext x
  unfold gaussianKernel
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma gaussian_norm_tail_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r →
      (stdGaussian (EuclideanSpace ℝ (Fin m))).real {x | r ≤ ‖x‖} ≤
        C * Real.exp (-(1/4:ℝ)*r^2) :=
  gaussian_tail_of_exponential_moment (by norm_num) gaussian_integrable_exp_norm_sq

end Submission.Obl.Root
