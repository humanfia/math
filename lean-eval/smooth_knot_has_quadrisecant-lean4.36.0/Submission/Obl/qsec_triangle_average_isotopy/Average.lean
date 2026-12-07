import Submission.Obl.qsec_triangle_average_isotopy.Isotopy

open LeanEval.KnotTheory.Quadrisecant
open MeasureTheory intervalIntegral

namespace Submission.Obl.qsec_triangle_average_isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def average (ε : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  (2 * ε)⁻¹ • ∫ u in t - ε..t + ε, f u

lemma average_hasDerivAt {f : ℝ → E} (hf : Continuous f) (ε t : ℝ) :
    HasDerivAt (average ε f) ((2 * ε)⁻¹ • (f (t + ε) - f (t - ε))) t := by
  have h := intervalIntegral.integral_hasFDerivAt (hf.intervalIntegrable (t - ε) (t + ε))
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt hf.continuousAt
  have hc := h.comp_hasDerivAt t
    (((hasDerivAt_id t).sub_const ε).prodMk ((hasDerivAt_id t).add_const ε))
  have hc' : HasDerivAt (fun x => ∫ u in x - ε..x + ε, f u)
      (f (t + ε) - f (t - ε)) t := by
    simpa [Function.comp_def] using hc
  exact hc'.const_smul ((2 * ε)⁻¹)

lemma average_deriv {f : ℝ → E} (hf : Continuous f) (ε t : ℝ) :
    deriv (average ε f) t = (2 * ε)⁻¹ • (f (t + ε) - f (t - ε)) :=
  (average_hasDerivAt hf ε t).deriv

lemma average_contDiff {f : ℝ → E} (hf : Continuous f) (ε : ℝ) :
    ContDiff ℝ 1 (average ε f) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (average_hasDerivAt hf ε t).differentiableAt, ?_⟩
  have he : deriv (average ε f) = fun t => (2 * ε)⁻¹ • (f (t + ε) - f (t - ε)) :=
    funext (average_deriv hf ε)
  rw [he]
  exact continuous_const.smul ((hf.comp (by fun_prop)).sub (hf.comp (by fun_prop)))

lemma average_periodic {f : ℝ → E} {P : ℝ} (hf : Function.Periodic f P) (ε : ℝ) :
    Function.Periodic (average ε f) P := by
  intro t
  dsimp [average]
  congr 1
  have h := intervalIntegral.integral_comp_add_right f P (a := t - ε) (b := t + ε)
  rw [hf.funext] at h
  convert h.symm using 2 <;> ring

lemma average_neg {f : ℝ → E} (ε t : ℝ) :
    average ε f (-t) = average ε (fun u => f (-u)) t := by
  dsimp [average]
  congr 1
  have h := intervalIntegral.integral_comp_neg f (a := t - ε) (b := t + ε)
  convert h.symm using 2 <;> ring

lemma average_odd {f : ℝ → E} (hf : ∀ t, f (-t) = -f t) (ε t : ℝ) :
    average ε f (-t) = -average ε f t := by
  rw [average_neg]
  simp only [average, hf, intervalIntegral.integral_neg, smul_neg]

lemma average_even {f : ℝ → E} (hf : ∀ t, f (-t) = f t) (ε t : ℝ) :
    average ε f (-t) = average ε f t := by
  rw [average_neg]
  simp only [average, hf]

lemma average_affine {f : ℝ → ℝ} {ε t a b : ℝ} (hε : 0 < ε)
    (hf : ∀ u ∈ Set.Icc (t - ε) (t + ε), f u = a * u + b) :
    average ε f t = a * t + b := by
  have he : (∫ u in t - ε..t + ε, f u) = ∫ u in t - ε..t + ε, a * u + b := by
    apply integral_congr
    rw [Set.uIcc_of_le (by linarith : t - ε ≤ t + ε)]
    exact hf
  rw [average, he]
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  field_simp [hε.ne']
  <;> ring

lemma average_pos {f : ℝ → ℝ} (hf : Continuous f) {ε t : ℝ} (hε : 0 < ε)
    (hpos : ∀ u ∈ Set.Icc (t - ε) (t + ε), 0 < f u) : 0 < average ε f t := by
  apply mul_pos (inv_pos.mpr (mul_pos (by norm_num) hε))
  exact integral_pos (by linarith : t - ε < t + ε) hf.continuousOn
    (fun u hu => (hpos u ⟨hu.1.le, hu.2⟩).le)
    ⟨t, ⟨by linarith, by linarith⟩, hpos t ⟨by linarith, by linarith⟩⟩

end Submission.Obl.qsec_triangle_average_isotopy
