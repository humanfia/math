import Submission.Obl.br3_projective_slice_estimate.Oscillatory
import Submission.Obl.br3_projective_slice_estimate.ProjectiveIntegral

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff Topology ENNReal

namespace Submission.Obl.br3_projective_slice_estimate

lemma stronglyMeasurable_sliceOperator (lam : ℝ) {a : E3 → ℂ} (ha : Continuous a)
    {g : E2 → ℂ} (hg : AEStronglyMeasurable g volume) :
    StronglyMeasurable (sliceOperator lam a g) := by
  have hP : Continuous (fun q : E3 × E2 => q.1 - planeEmb q.2) :=
    continuous_fst.sub (contDiff_planeEmb.continuous.comp continuous_snd)
  have hm := Submission.Lib.BR3Phase.stronglyMeasurable_oscillatoryIntegral_aeInput
    (Φ := fun q : E3 × E2 => 2 * Real.pi * ‖q.1 - planeEmb q.2‖)
    (B := fun q : E3 × E2 => a (q.1 - planeEmb q.2))
    (measurable_const.mul hP.norm.measurable) (ha.measurable.comp hP.measurable) hg lam
  have heq : sliceOperator lam a g =
      (fun z => ∫ v, Complex.exp (Complex.I * ((lam *
        (2 * Real.pi * ‖z - planeEmb v‖) : ℝ) : ℂ)) * a (z - planeEmb v) * g v) := by
    funext z
    apply integral_congr_ae
    filter_upwards [] with v
    have he : Complex.I * ((lam * (2 * Real.pi * ‖z - planeEmb v‖) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * ((lam * ‖z - planeEmb v‖ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [he]
  rw [heq]
  exact hm

lemma sliceOperator_zero_of_height {a : E3 → ℂ}
    (ha : tsupport a ⊆ {z : E3 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ (1 / 8 : ℝ) ≤ z 2})
    (lam : ℝ) (g : E2 → ℂ) {z : E3} (hz : z 2 ∉ Icc (1 / 8 : ℝ) 2) :
    sliceOperator lam a g z = 0 := by
  have hazero (v : E2) : a (z - planeEmb v) = 0 := by
    by_contra hav
    have hw := ha (subset_tsupport a hav)
    have hw2 : (z - planeEmb v) 2 = z 2 := by simp [planeEmb]
    have hcoord : |z 2| ≤ ‖z - planeEmb v‖ := by
      simpa only [Real.norm_eq_abs, hw2] using PiLp.norm_apply_le (z - planeEmb v) 2
    apply hz
    exact ⟨by simpa only [hw2] using hw.2.2,
      (le_abs_self _).trans (hcoord.trans hw.2.1)⟩
  simp only [sliceOperator, hazero, mul_zero, zero_mul, integral_zero]

lemma chartOperator_zero_of_nonpos (h : E2 → ℝ) (lam : ℝ) (a : E3 → ℂ) (g : E2 → ℂ)
    {c : ℝ} (hc : reciprocalHeight c ≤ 0) (x : E2) :
    chartOperator h lam a g (c, x) = 0 := by
  have hB (v : E2) : pulledAmplitude a (c, x, v) = 0 := by
    by_contra hB
    have hc' := (support_pulledAmplitude a hB).1
    exact (not_lt_of_ge hc) (reciprocalHeight_pos hc')
  simp only [chartOperator, hB, mul_zero, zero_mul, integral_zero]

/-- The chart and physical operators agree throughout the substitution, including
points outside the positive-height chart where both operators vanish. -/
lemma chartOperator_eq_slice_projCoords {h : E2 → ℝ}
    (hh : ∀ q : E2, ‖q‖ ≤ (200 : ℝ) → h q = Real.sqrt (1 + ‖q‖ ^ 2))
    {a : E3 → ℂ}
    (ha : tsupport a ⊆ {z : E3 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ (1 / 8 : ℝ) ≤ z 2})
    {g : E2 → ℂ} (hg : ∀ v : E2, (3 : ℝ) < ‖v‖ → g v = 0)
    (lam : ℝ) (q : Output) :
    chartOperator h lam a g q =
      sliceOperator lam a g (join (projCoords q).1 (projCoords q).2) := by
  by_cases hs : 0 < reciprocalHeight q.1
  · exact chartOperator_eq_slice_positive hh ha hg lam hs q.2
  · rw [chartOperator_zero_of_nonpos h lam a g (le_of_not_gt hs)]
    symm
    apply sliceOperator_zero_of_height ha
    have ht : (projHeight q.1 : ℝ) ≤ 0 := inv_nonpos.mpr (le_of_not_gt hs)
    have hz : (join (projCoords q).1 (projCoords q).2) 2 ≤ 0 := by
      change projHeight q.1 ≤ 0
      exact ht
    intro hmem
    linarith [hmem.1]

end Submission.Obl.br3_projective_slice_estimate
