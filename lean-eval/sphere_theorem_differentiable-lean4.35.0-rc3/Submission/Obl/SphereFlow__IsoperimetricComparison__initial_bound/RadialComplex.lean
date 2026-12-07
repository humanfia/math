import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.RadialFlux
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.MetricEstimates

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

noncomputable def normalizedCurl (P Q : ℝ × ℝ → ℝ) (k : ℝ) (z : ℂ) : ℝ :=
  (fderiv ℝ Q (z.re, z.im) (1,0) - fderiv ℝ P (z.re, z.im) (0,1)) / k

lemma continuous_normalizedCurl {P Q : ℝ × ℝ → ℝ} {k : ℝ}
    (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q) :
    Continuous (normalizedCurl P Q k) := by
  unfold normalizedCurl
  fun_prop (disch := norm_num)

/-- The complex radial flux agrees with the period of a smooth one-form. -/
theorem lineIntegral_eq_radialFlux {P Q : ℝ × ℝ → ℝ} {c : ℝ → ℝ × ℝ} {k : ℝ}
    (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q) (hc : ContDiff ℝ 2 c)
    (hp : c (2*Real.pi) = c 0) (hk : k ≠ 0) :
    (∫ t in (0 : ℝ)..(2*Real.pi), P (c t) * (deriv c t).1 + Q (c t) * (deriv c t).2) =
      k * radialFlux (normalizedCurl P Q k) (planeComplex ∘ c) (planeComplex ∘ deriv c) := by
  have ha := contDiff_fst.comp hc
  have hb := contDiff_snd.comp hc
  have hda (t : ℝ) : deriv (fun s => (c s).1) t = (deriv c t).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hc.differentiable (by norm_num) t).hasDerivAt).deriv
  have hdb (t : ℝ) : deriv (fun s => (c s).2) t = (deriv c t).2 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hc.differentiable (by norm_num) t).hasDerivAt).deriv
  have h := integral_radial_curl hP hQ ha hb (congrArg Prod.fst hp) (congrArg Prod.snd hp)
  simp only [Function.comp_def, hda, hdb, Prod.mk.eta] at h
  rw [← h]
  unfold radialFlux
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  simp only [normalizedCurl, Function.comp_apply, planeComplex_formula,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
    zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  field_simp
  <;> ring

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
