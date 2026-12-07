import Submission.Obl.Forrelation__gaussian_chain_signal.GaussianLinearLaw
import Submission.Lib.GaussianCalculus.Correlation

namespace Submission.Obl.Forrelation__gaussian_chain_signal

open MeasureTheory ProbabilityTheory

/-- The centered Gaussian CDF has a uniformly aligned correlation with every
coordinate of a unit Gaussian linear form. -/
theorem gaussian_linear_cdf_signal {I : Type*} [Fintype I] (a : I → ℝ)
    (ha : ∑ j : I, a j ^ 2 = 1) (i : I) :
    a i ^ 2 / 32 ≤ a i *
      ∫ x : I → ℝ, (cdf (gaussianReal 0 1) (x i) - 1 / 2) *
        (cdf (gaussianReal 0 1) (∑ j : I, a j * x j) - 1 / 2)
          ∂Measure.pi (fun _ : I => gaussianReal 0 1) := by
  classical
  have hle : a i ^ 2 ≤ 1 := by
    calc
      a i ^ 2 ≤ ∑ j : I, a j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
      _ = 1 := ha
  have hrho : a i ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (a i - 1), sq_nonneg (a i + 1)]
  have hg : Measurable (fun z : ℝ => cdf (gaussianReal 0 1) z - 1 / 2) :=
    (monotone_cdf (gaussianReal 0 1)).measurable.sub measurable_const
  have hf : Measurable (fun y : ℝ × ℝ =>
      (cdf (gaussianReal 0 1) y.1 - 1 / 2) *
        (cdf (gaussianReal 0 1) y.2 - 1 / 2)) :=
    (hg.comp measurable_fst).mul (hg.comp measurable_snd)
  have hmap := (gaussian_pi_coordinate_linear_law i a ha).integral_comp
    hf.aestronglyMeasurable
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable] at hmap
  have hscalar := Submission.Lib.GaussianCalculus.centered_cdf_correlation_signed_lower_bound
    (a i) hrho
  simpa only [← hmap, Function.comp_def] using hscalar

end Submission.Obl.Forrelation__gaussian_chain_signal
