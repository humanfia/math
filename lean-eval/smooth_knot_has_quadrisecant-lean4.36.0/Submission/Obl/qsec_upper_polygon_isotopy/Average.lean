import Submission.Obl.qsec_upper_polygon_isotopy.Estimates

open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant

namespace Submission.Obl.qsec_upper_polygon_isotopy

noncomputable def average (f : ℝ → Space) (ε t : ℝ) : Space :=
  (2 * ε)⁻¹ • (∫ u in t - ε..t + ε, f u)

lemma average_hasDerivAt {f : ℝ → Space} (hf : Continuous f) (ε t : ℝ) :
    HasDerivAt (average f ε) ((2 * ε)⁻¹ • (f (t + ε) - f (t - ε))) t := by
  have hint := intervalIntegral.integral_hasFDerivAt (hf.intervalIntegrable (t - ε) (t + ε))
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt hf.continuousAt
  have harg : HasDerivAt (fun x : ℝ => (x - ε, x + ε)) (1, 1) t :=
    ((hasDerivAt_id t).sub_const ε).prodMk ((hasDerivAt_id t).add_const ε)
  have h := (hint.comp_hasDerivAt t harg).const_smul ((2 * ε)⁻¹)
  unfold average
  convert h using 1 <;> first | rfl | simp

lemma average_deriv {f : ℝ → Space} (hf : Continuous f) (ε t : ℝ) :
    deriv (average f ε) t = (2 * ε)⁻¹ • (f (t + ε) - f (t - ε)) :=
  (average_hasDerivAt hf ε t).deriv

lemma average_contDiff {f : ℝ → Space} (hf : Continuous f) (ε : ℝ) :
    ContDiff ℝ 1 (average f ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (average_hasDerivAt hf ε t).differentiableAt, ?_⟩
  have he : deriv (average f ε) = fun t => (2 * ε)⁻¹ • (f (t + ε) - f (t - ε)) :=
    funext (average_deriv hf ε)
  rw [he]
  exact ((hf.comp (continuous_id.add continuous_const)).sub
    (hf.comp (continuous_id.sub continuous_const))).const_smul ((2 * ε)⁻¹)

lemma average_periodic {f : ℝ → Space} (hp : Function.Periodic f period) (ε : ℝ) :
    Function.Periodic (average f ε) period := by
  intro t
  unfold average
  congr 1
  rw [show t + period - ε = (t - ε) + period by ring,
    show t + period + ε = (t + ε) + period by ring,
    ← intervalIntegral.integral_comp_add_right]
  exact intervalIntegral.integral_congr (fun x _ => hp x)

lemma average_deriv_error {f r : ℝ → Space} (hf : Continuous f)
    (hr : Differentiable ℝ r) {C M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε)
    (hd : ∀ x y : ℝ, ‖deriv r y - deriv r x‖ ≤ M * |y - x|)
    (he : ∀ x y : ℝ, ‖(f y - r y) - (f x - r x)‖ ≤ C * |y - x|) (t : ℝ) :
    ‖deriv (average f ε) t - deriv r t‖ ≤ C + 2 * M * ε := by
  have hlen : t + ε - (t - ε) = 2 * ε := by ring
  have hpos : 0 < 2 * ε := by positivity
  have hsec := norm_secant_sub_deriv hr hM hd
    (l := t - ε) (u := t + ε) (t := t) (by linarith) ⟨by linarith, by linarith⟩
  rw [hlen] at hsec
  have hdiff : ‖(2 * ε)⁻¹ • (f (t + ε) - f (t - ε)) -
      (2 * ε)⁻¹ • (r (t + ε) - r (t - ε))‖ ≤ C := by
    rw [← smul_sub, show f (t + ε) - f (t - ε) - (r (t + ε) - r (t - ε)) =
      (f (t + ε) - r (t + ε)) - (f (t - ε) - r (t - ε)) by abel,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc
      (2 * ε)⁻¹ * ‖(f (t + ε) - r (t + ε)) - (f (t - ε) - r (t - ε))‖ ≤
          (2 * ε)⁻¹ * (C * |t + ε - (t - ε)|) :=
        mul_le_mul_of_nonneg_left (he (t - ε) (t + ε)) (by positivity)
      _ = C := by rw [hlen, abs_of_pos hpos]; field_simp
  rw [average_deriv hf]
  calc
    ‖(2 * ε)⁻¹ • (f (t + ε) - f (t - ε)) - deriv r t‖ ≤
        ‖(2 * ε)⁻¹ • (f (t + ε) - f (t - ε)) -
          (2 * ε)⁻¹ • (r (t + ε) - r (t - ε))‖ +
        ‖(2 * ε)⁻¹ • (r (t + ε) - r (t - ε)) - deriv r t‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C + 2 * M * ε := by nlinarith

end Submission.Obl.qsec_upper_polygon_isotopy
