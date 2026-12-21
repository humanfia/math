import Submission.Lib.K4ModelReduction.PolynomialTranslation

/-! Adapted from: here:o009
Original proofs developed for Theorem 2.17 of the supplied Kakeya paper. -/

/-!
Integrating the polynomial fiber bound over the other coordinates. This is
the quantitative axis-translation step in the paper's joint base flattening.
-/

namespace Submission.Lib.K4ModelReduction

open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 12800000 in
/-- The error from translating one base coordinate is bounded uniformly
over all polynomial coefficients and all other parameters. In applications
the parameter measure is volume restricted to a polynomially bounded box. -/
theorem polynomial_pattern_translation_product
    {Y ι : Type*} [MeasurableSpace Y] [Fintype ι] (μ : Measure Y)
    (p : Y → ι → Polynomial ℝ) (f : Y → ℝ → ℝ) (M : ℝ) (D : ℕ)
    (hf : Measurable (Function.uncurry f))
    (hM : 0 ≤ M) (hbound : ∀ y x, |f y x| ≤ M)
    (hdepend : ∀ y x x', (∀ i, (p y i).eval x ≤ 0 ↔ (p y i).eval x' ≤ 0) →
      f y x = f y x')
    (hdegree : ∀ y, ∑ i, (p y i).natDegree ≤ D) (h : ℝ) :
    (∫⁻ z : Y × ℝ, ENNReal.ofReal |f z.1 (z.2 + h) - f z.1 z.2| ∂μ.prod volume) ≤
      ENNReal.ofReal (4 * M * (D : ℝ) * |h|) * μ Set.univ := by
  have hshift : Measurable (fun z : Y × ℝ => (z.1, z.2 + h)) :=
    measurable_fst.prodMk (measurable_snd.add_const h)
  have hg : Measurable (fun z : Y × ℝ =>
      ENNReal.ofReal |f z.1 (z.2 + h) - f z.1 z.2|) :=
    ENNReal.measurable_ofReal.comp (((hf.comp hshift).sub hf).abs)
  calc
    _ = ∫⁻ y, ∫⁻ x : ℝ, ENNReal.ofReal |f y (x + h) - f y x| ∂volume ∂μ :=
      lintegral_prod _ hg.aemeasurable
    _ ≤ ∫⁻ _y, ENNReal.ofReal (4 * M * (D : ℝ) * |h|) ∂μ := by
      apply lintegral_mono
      intro y
      have hreal : ((∑ i, (p y i).natDegree : ℕ) : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast hdegree y
      refine (polynomial_pattern_translation_bound (p y) (f y) M hM
        (hbound y) (hdepend y) h).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hreal (by positivity)) (abs_nonneg h)
    _ = _ := lintegral_const _

end Submission.Lib.K4ModelReduction
