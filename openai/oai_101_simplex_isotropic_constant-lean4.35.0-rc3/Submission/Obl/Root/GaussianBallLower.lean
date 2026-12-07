import Submission.Obl.Root.GaussianMeasure

open Set Metric MeasureTheory ProbabilityTheory

namespace Submission.Obl.Root

/-- Every fixed-radius Gaussian ball has a lower bound with a Gaussian decay
rate in the norm of its center. -/
theorem gaussian_ball_lower_bound (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : EuclideanSpace ℝ (Fin m),
      c * Real.exp (-(1 / 2 : ℝ) * (1 + ‖z‖)^2) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin m))).real (ball z (1 / 2 : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin m)
  let d : ℝ := ((Real.sqrt (2 * Real.pi))⁻¹)^m
  have hd : 0 < d := by dsimp [d]; positivity
  have hv : 0 < (volume : Measure E).real (ball 0 (1 / 2 : ℝ)) := by
    apply ENNReal.toReal_pos
    · exact (measure_ball_pos volume 0 (by norm_num : (0 : ℝ) < 1 / 2)).ne'
    · exact measure_ball_lt_top.ne
  refine ⟨d * (volume : Measure E).real (ball 0 (1 / 2 : ℝ)), mul_pos hd hv, ?_⟩
  intro z
  let g := d * Real.exp (-(1 / 2 : ℝ) * (1 + ‖z‖)^2)
  have hg : 0 ≤ g := mul_nonneg hd.le (Real.exp_pos _).le
  have hmass : ENNReal.ofReal g * volume (ball z (1 / 2 : ℝ)) ≤
      stdGaussian E (ball z (1 / 2 : ℝ)) := by
    rw [stdGaussian_eq_withDensity, withDensity_apply _ isOpen_ball.measurableSet]
    calc
      ENNReal.ofReal g * volume (ball z (1 / 2 : ℝ)) =
          ∫⁻ _ in ball z (1 / 2 : ℝ), ENNReal.ofReal g := by simp [mul_comm]
      _ ≤ ∫⁻ x in ball z (1 / 2 : ℝ), ENNReal.ofReal (d * gaussianKernel x) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ hd.le
        apply Real.exp_le_exp.mpr
        have hdist : ‖x - z‖ < (1 / 2 : ℝ) := by
          simpa only [mem_ball, dist_eq_norm] using hx
        have hn : ‖x‖ ≤ 1 + ‖z‖ := by
          have h := norm_add_le (x - z) z
          rw [sub_add_cancel] at h
          linarith
        have hsq := pow_le_pow_left₀ (norm_nonneg x) hn 2
        nlinarith
  have h := ENNReal.toReal_mono (measure_ne_top _ _) hmass
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hg, Measure.addHaar_ball_center] at h
  change g * (volume : Measure E).real (ball 0 (1 / 2 : ℝ)) ≤
    (stdGaussian E).real (ball z (1 / 2 : ℝ)) at h
  convert! h using 1
  dsimp [g]
  ring

end Submission.Obl.Root
