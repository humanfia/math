import Submission.Obl.br3_continuous_normal_strip_l2.Schur
import Submission.Obl.br3_continuous_normal_strip_l2.StripRows

open MeasureTheory Set
open scoped ComplexConjugate

namespace Submission.Obl.br3_continuous_normal_strip_l2

set_option backward.isDefEq.respectTransparency false

/-- A decaying tangent Gram kernel gives the continuous slice estimate for
arbitrary square integrable inputs supported in the normal velocity strip. -/
theorem slice_l2_of_kernel_bound
    (U : Plane →ₗᵢ[ℝ] Plane) (V x0 : Plane) {s B : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (b : ℝ → ℝ) (hbm : Measurable b) (hb : ∀ t, |b t| ≤ 1)
    (hb1 : ∀ t, |t| ≤ 1 → b t = 1) (hb0 : ∀ t, 2 ≤ |t| → b t = 0)
    {D : Set Plane} (hD : MeasurableSet D) (hDf : volume D < ⊤)
    (hDs : D ⊆ normalStrip U V s)
    (q : Plane × Plane → ℂ) (hqm : StronglyMeasurable q) (hqb : ∀ p, ‖q p‖ ≤ 1)
    (hkernel : ∀ v ∈ D, ∀ w ∈ D,
      ‖∫ t : ℝ, ((b (t / s) ^ 2 : ℝ) : ℂ) *
        q (x0 + t • frameDirection U 0, v) * conj (q (x0 + t • frameDirection U 0, w))‖ ≤
        B * s * tangentDecay ((U (w - v)) 0 / s))
    (f : Plane → ℂ) (hf : MemLp f 2 (volume.restrict D)) :
    (∫ t in Icc (-s) s,
      ‖∫ v in D, q (x0 + t • frameDirection U 0, v) * f v‖ ^ 2) ≤
        B * s * (2 * s ^ 2 * ∫ t, tangentDecay t) * ∫ v in D, ‖f v‖ ^ 2 := by
  let μ := volume.restrict D
  let T : Set ℝ := Icc (-(2 * s)) (2 * s)
  let ν := volume.restrict T
  have : IsFiniteMeasure μ := (isFiniteMeasure_restrict.mpr hDf.ne)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let Q : ℝ × Plane → ℂ := fun p =>
    (b (p.1 / s) : ℂ) * q (x0 + p.1 • frameDirection U 0, p.2)
  have hQm : StronglyMeasurable Q := by
    apply Measurable.stronglyMeasurable
    apply (Complex.measurable_ofReal.comp (hbm.comp (measurable_fst.div_const s))).mul
    exact hqm.measurable.comp
      ((measurable_const.add (measurable_fst.smul_const _)).prodMk measurable_snd)
  have hQb (p : ℝ × Plane) : ‖Q p‖ ≤ 1 := by
    simp only [Q, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul (hb (p.1 / s)) (hqb _)
      (norm_nonneg _) zero_le_one
  have hGram (v w : Plane) :
      (∫ t, Q (t, v) * conj (Q (t, w)) ∂ν) =
        ∫ t : ℝ, ((b (t / s) ^ 2 : ℝ) : ℂ) *
          q (x0 + t • frameDirection U 0, v) * conj (q (x0 + t • frameDirection U 0, w)) := by
    have hzero : ∀ t ∉ T, Q (t, v) * conj (Q (t, w)) = 0 := by
      intro t ht
      have ht' : 2 ≤ |t / s| := by
        rw [abs_div, abs_of_pos hs, le_div_iff₀ hs]
        have ht'' : t < -(2 * s) ∨ 2 * s < t := by simpa only [T, mem_Icc, not_and_or, not_le] using ht
        rcases ht'' with ht'' | ht''
        · linarith [neg_abs_le t]
        · exact ht''.le.trans (le_abs_self t)
      simp [Q, hb0 _ ht']
    change (∫ t in T, Q (t, v) * conj (Q (t, w))) = _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    simp only [Q, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
    ring
  have hrow : ∀ᵐ v ∂μ,
      (∫ w, ‖∫ t, Q (t, v) * conj (Q (t, w)) ∂ν‖ ∂μ) ≤
        B * s * (2 * s ^ 2 * ∫ t, tangentDecay t) := by
    apply (ae_restrict_iff' hD).mpr
    apply Filter.Eventually.of_forall
    intro v hv
    have hKsm : StronglyMeasurable (fun w => ∫ t, Q (t, v) * conj (Q (t, w)) ∂ν) :=
      ((hQm.comp_measurable (measurable_snd.prodMk measurable_const)).mul
        (hQm.comp_measurable (measurable_snd.prodMk measurable_fst)).star).integral_prod_right'
    exact integral_kernel_on_strip_le U V v hs (mul_nonneg hB hs.le) hD hDs _
      hKsm.aestronglyMeasurable (by intro w hw; rw [hGram]; exact hkernel v hv w hw)
  have hschur := integral_norm_sq_le_of_gram_rows (μ := μ) (ν := ν) Q hQm hQb f hf hrow
  have hQi := integrable_sq_integral_of_bound (μ := μ) (ν := ν) Q hQm hQb
    (hf.integrable (by norm_num))
  have hT : Icc (-s) s ⊆ T := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsame (t : ℝ) (ht : t ∈ Icc (-s) s) :
      (∫ v, Q (t, v) * f v ∂μ) = ∫ v in D, q (x0 + t • frameDirection U 0, v) * f v := by
    have ht' : |t / s| ≤ 1 := by
      rw [abs_div, abs_of_pos hs, div_le_one hs]
      exact abs_le.mpr ht
    simp only [Q, hb1 _ ht', Complex.ofReal_one, one_mul, μ]
  calc
    _ = ∫ t in Icc (-s) s, ‖∫ v, Q (t, v) * f v ∂μ‖ ^ 2 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (hsame t ht).symm
    _ ≤ ∫ t, ‖∫ v, Q (t, v) * f v ∂μ‖ ^ 2 ∂ν :=
      integral_mono_measure (Measure.restrict_mono_set volume hT)
        (Filter.Eventually.of_forall fun t => sq_nonneg _) hQi
    _ ≤ _ := hschur

end Submission.Obl.br3_continuous_normal_strip_l2
