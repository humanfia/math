import Submission.Obl.Forrelation__gaussian_promise.GaussianBasics

namespace Submission.Obl.Forrelation__gaussian_promise

open MeasureTheory

noncomputable def gaussianKernel (k t : ℕ) (G : GaussianSpace k t) (a : Input k t) : ℝ :=
  roundingDensity (fun hj : Fin (k + 2) × Fin (4 ^ t) => gaussianBias k t G hj.1 hj.2)
    (fun hj => a (finProdFinEquiv hj))

theorem gaussianKernel_mem_Icc (k t : ℕ) (G : GaussianSpace k t) (a : Input k t) :
    gaussianKernel k t G a ∈ Set.Icc (0 : ℝ) 1 := by
  exact roundingDensity_mem_Icc
    (fun hj : Fin (k + 2) × Fin (4 ^ t) => gaussianBias k t G hj.1 hj.2)
    (fun hj => abs_gaussianBias_le_one k t G hj.1 hj.2)
    (fun hj => a (finProdFinEquiv hj))

theorem gaussianKernel_sum (k t : ℕ) (G : GaussianSpace k t) :
    (∑ a, gaussianKernel k t G a) = 1 := gaussian_density_sum k t G

theorem gaussianKernel_measurable (k t : ℕ) (a : Input k t) :
    Measurable (fun G => gaussianKernel k t G a) := gaussian_density_measurable k t a

theorem gaussianKernel_integrable (k t : ℕ) (a : Input k t) :
    Integrable (fun G => gaussianKernel k t G a) (gaussianMeasure k t) :=
  gaussian_density_integrable k t a

/-- Decompose the square error of a mixture around an arbitrary scalar center.
The factor two avoids needing a conditional-mean identity in the glue. -/
theorem mixture_second_moment_le {A Ω : Type*} [Fintype A] [MeasurableSpace Ω]
    (μ : Measure Ω) (K : Ω → A → ℝ) (X : A → ℝ) (f : Ω → ℝ) (M : ℝ)
    (hK : ∀ ω a, 0 ≤ K ω a) (hsum : ∀ ω, ∑ a, K ω a = 1)
    (hKi : ∀ a, Integrable (fun ω => K ω a) μ)
    (hround : Integrable (fun ω => ∑ a, K ω a * (X a - f ω) ^ 2) μ)
    (hcenter : Integrable (fun ω => (f ω - M) ^ 2) μ) :
    (∑ a, (∫ ω, K ω a ∂μ) * (X a - M) ^ 2) ≤
      2 * (∫ ω, (∑ a, K ω a * (X a - f ω) ^ 2) ∂μ) +
      2 * (∫ ω, (f ω - M) ^ 2 ∂μ) := by
  classical
  have hpoint (ω : Ω) : (∑ a, K ω a * (X a - M) ^ 2) ≤
      2 * (∑ a, K ω a * (X a - f ω) ^ 2) + 2 * (f ω - M) ^ 2 := by
    calc
      (∑ a, K ω a * (X a - M) ^ 2) ≤
          ∑ a, (2 * (K ω a * (X a - f ω) ^ 2) +
            K ω a * (2 * (f ω - M) ^ 2)) := by
        apply Finset.sum_le_sum
        intro a _
        have hs : (X a - M) ^ 2 ≤ 2 * (X a - f ω) ^ 2 +
            2 * (f ω - M) ^ 2 := by nlinarith [sq_nonneg (X a + M - 2 * f ω)]
        have := mul_le_mul_of_nonneg_left hs (hK ω a)
        nlinarith
      _ = 2 * (∑ a, K ω a * (X a - f ω) ^ 2) + 2 * (f ω - M) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum ω, one_mul]
  calc
    (∑ a, (∫ ω, K ω a ∂μ) * (X a - M) ^ 2) =
        ∫ ω, (∑ a, K ω a * (X a - M) ^ 2) ∂μ := by
      simp_rw [← integral_mul_const]
      exact (integral_finsetSum _ (fun a _ => (hKi a).mul_const _)).symm
    _ ≤ ∫ ω, (2 * (∑ a, K ω a * (X a - f ω) ^ 2) +
        2 * (f ω - M) ^ 2) ∂μ := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall (fun ω => Finset.sum_nonneg
          (fun a _ => mul_nonneg (hK ω a) (sq_nonneg _)))
      · exact (hround.const_mul 2).add (hcenter.const_mul 2)
      · exact Filter.Eventually.of_forall hpoint
    _ = _ := by rw [integral_add (hround.const_mul 2) (hcenter.const_mul 2),
      integral_const_mul, integral_const_mul]

/-- The bounded latent statistic makes the rounding error integrable. -/
theorem rounding_error_integrable (k t : ℕ)
    (hf : Continuous (latent k t)) (hb : ∀ G, |latent k t G| ≤ 1) :
    Integrable (fun G => ∑ a, gaussianKernel k t G a * (phi k t a - latent k t G) ^ 2)
      (gaussianMeasure k t) := by
  classical
  apply integrable_finsetSum
  intro a _
  apply Integrable.of_bound
    (((gaussianKernel_measurable k t a).mul
      ((measurable_const.sub hf.measurable).pow_const 2)).aestronglyMeasurable)
    ((|phi k t a| + 1) ^ 2)
  apply Filter.Eventually.of_forall
  intro G
  have hK := gaussianKernel_mem_Icc k t G a
  have hdist : |phi k t a - latent k t G| ≤ |phi k t a| + 1 :=
    (abs_sub _ _).trans (add_le_add (le_refl _) (hb G))
  change ‖gaussianKernel k t G a * (phi k t a - latent k t G) ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK.1, abs_sq]
  have hs : (phi k t a - latent k t G) ^ 2 ≤ (|phi k t a| + 1) ^ 2 := by
    nlinarith [sq_abs (phi k t a - latent k t G), abs_nonneg (phi k t a - latent k t G)]
  exact (mul_le_of_le_one_left (sq_nonneg _) hK.2).trans hs

/-- Centering a bounded continuous latent statistic preserves integrability. -/
theorem latent_center_integrable (k t : ℕ)
    (hf : Continuous (latent k t)) (hb : ∀ G, |latent k t G| ≤ 1) (M : ℝ) :
    Integrable (fun G => (latent k t G - M) ^ 2) (gaussianMeasure k t) := by
  apply Integrable.of_bound ((hf.measurable.sub measurable_const).pow_const 2).aestronglyMeasurable
    ((1 + |M|) ^ 2)
  apply Filter.Eventually.of_forall
  intro G
  have hdist : |latent k t G - M| ≤ 1 + |M| :=
    (abs_sub _ _).trans (add_le_add (hb G) (le_refl _))
  change ‖(latent k t G - M) ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_sq]
  nlinarith [sq_abs (latent k t G - M), abs_nonneg (latent k t G - M), abs_nonneg M]

end Submission.Obl.Forrelation__gaussian_promise
