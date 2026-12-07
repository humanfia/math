import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Secants

open Function Set Metric MeasureTheory ContinuousLinearMap
open LeanEval.KnotTheory
open scoped Topology NNReal Convolution ContDiff

namespace Submission.Obl.Piccirillo__inscribedPolygonRoundings

noncomputable section

def roundedCurve (q : ℝ → R3) (φ : ContDiffBump (0:ℝ)) : ℝ → R3 :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] q

theorem roundedCurve_smooth {q : ℝ → R3} (hq : Continuous q) (φ : ContDiffBump (0:ℝ)) :
    ContDiff ℝ ∞ (roundedCurve q φ) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hq.locallyIntegrable

theorem roundedCurve_periodic {q : ℝ → R3} (hq : Periodic q period) (φ : ContDiffBump (0:ℝ)) :
    Periodic (roundedCurve q φ) period := by
  intro s
  unfold roundedCurve convolution
  apply integral_congr_ae
  filter_upwards with t
  rw [add_sub_right_comm,hq]

/-- Translating the smooth curve a short distance in its parameter changes it by a
function with small Lipschitz constant, by uniform continuity of the derivative. -/
private theorem translated_error (J : Knot) (k : ℝ≥0) (hk : 0 < k) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ ball (0:ℝ) r,
      LipschitzWith k (fun x => J.curve (x+z) - J.curve x) := by
  obtain ⟨r,hr,hδ⟩ := Metric.uniformContinuous_iff.mp (velocity_uniformContinuous J) (k:ℝ) hk
  refine ⟨r,hr,fun z hz => ?_⟩
  have dJ : Differentiable ℝ J.curve := J.smooth.differentiable (by simp)
  have dt : Differentiable ℝ (fun x : ℝ => J.curve (x+z)) :=
    dJ.comp (differentiable_id.add_const z)
  apply lipschitzWith_of_nnNorm_deriv_le (dt.sub dJ)
  intro x
  change ‖deriv (fun y => J.curve (y+z) - J.curve y) x‖ ≤ (k:ℝ)
  rw [deriv_fun_sub (dt x) (dJ x), deriv_comp_add_const]
  apply (hδ (a := x+z) (b := x) ?_).le
  simpa only [mem_ball,Real.dist_eq,add_sub_cancel_left,sub_zero] using hz

/-- A normalized smoothing averages translated secants. The error comes from the
polygon displacement and the oscillation of the smooth knot's velocity. -/
theorem rounding_error (J : Knot) (k : ℝ≥0) (hk : 0 < k) :
    ∃ r : ℝ, 0 < r ∧ ∀ (φ : ContDiffBump (0:ℝ)), φ.rOut < r →
      ∀ (q : ℝ → R3), LipschitzWith k (q - J.curve) →
        LipschitzWith (k+k) (roundedCurve q φ - J.curve) := by
  obtain ⟨r,hr,hshift⟩ := translated_error J k hk
  refine ⟨r,hr,fun φ hφ q hq => ?_⟩
  have hcont : Continuous q := by
    simpa using hq.continuous.add J.smooth.continuous
  have hi (x : ℝ) : Integrable (fun y => φ.normed volume y • q (x-y)) :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) φ.continuous_normed.locallyIntegrable hcont x
  apply LipschitzWith.of_dist_le_mul
  intro s t
  let increments (z : ℝ) := q (s+z) - q (t+z)
  have hc : Continuous increments := by dsimp [increments]; fun_prop
  have hinc (z : ℝ) (hz : z ∈ ball (0:ℝ) φ.rOut) :
      dist (increments z) (J.curve s - J.curve t) ≤ ((k+k:ℝ≥0):ℝ) * dist s t := by
    have h₁ := hq.dist_le_mul (s+z) (t+z)
    have h₂ := (hshift z (ball_subset_ball hφ.le hz)).dist_le_mul s t
    simp only [dist_add_right] at h₁
    rw [dist_eq_norm] at h₁ h₂ ⊢
    have he : increments z - (J.curve s - J.curve t) =
        ((q - J.curve) (s+z) - (q - J.curve) (t+z)) +
        ((J.curve (s+z) - J.curve s) - (J.curve (t+z) - J.curve t)) := by
      dsimp [increments]
      abel
    rw [he, NNReal.coe_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  have hb := dist_convolution_le (mul_nonneg (k+k).property dist_nonneg)
    (φ.support_normed_eq (μ := volume)).subset (φ.nonneg_normed (μ := volume))
    (φ.integral_normed (μ := volume)) hc.aestronglyMeasurable hinc
  have hconv : roundedCurve increments φ 0 = roundedCurve q φ s - roundedCurve q φ t := by
    unfold roundedCurve convolution
    simp only [lsmul_apply, increments, zero_sub, ← sub_eq_add_neg, smul_sub,
      integral_sub (hi s) (hi t)]
  change dist (roundedCurve increments φ 0) _ ≤ _ at hb
  rw [hconv, dist_eq_norm] at hb
  rw [dist_eq_norm]
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_comm (roundedCurve q φ s) (J.curve s) (roundedCurve q φ t)]
  exact hb

end
end Submission.Obl.Piccirillo__inscribedPolygonRoundings
