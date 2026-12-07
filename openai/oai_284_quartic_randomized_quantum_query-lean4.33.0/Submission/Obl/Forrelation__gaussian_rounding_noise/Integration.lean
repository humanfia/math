import Submission.Obl.Forrelation__gaussian_rounding_noise.Definitions
import Submission.Lib.ForrelationSupport.GaussianBasics

set_option autoImplicit false

namespace Submission.Obl.Forrelation__gaussian_rounding_noise

theorem abs_bias_le_one (k t : ℕ) (G : GaussianSpace k t) (x : Coord k t) :
    |bias k t G x| ≤ 1 :=
  Submission.Lib.ForrelationSupport.abs_gaussianBias_le_one k t G x.1 x.2

theorem density_mem_Icc (k t : ℕ) (G : GaussianSpace k t) (a : Input k t) :
    density k t G a ∈ Set.Icc (0 : ℝ) 1 :=
  Submission.Lib.ForrelationSupport.roundingDensity_mem_Icc
    (bias k t G) (abs_bias_le_one k t G) (fun x => a (finProdFinEquiv x))

theorem density_integrable (k t : ℕ) (a : Input k t) :
    MeasureTheory.Integrable (fun G : GaussianSpace k t => density k t G a)
      (gaussianMeasure k t) :=
  Submission.Lib.ForrelationSupport.gaussian_density_integrable k t a

theorem average_integrable (k t : ℕ) (f : Input k t → ℝ) :
    MeasureTheory.Integrable (average k t f) (gaussianMeasure k t) := by
  unfold average
  exact MeasureTheory.integrable_finsetSum _
    (fun a _ => (density_integrable k t a).mul_const (f a))

theorem roundingVariance_nonneg (k t : ℕ) (G : GaussianSpace k t) :
    0 ≤ roundingVariance k t G := by
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (density_mem_Icc k t G a).1 (sq_nonneg _))

end Submission.Obl.Forrelation__gaussian_rounding_noise
