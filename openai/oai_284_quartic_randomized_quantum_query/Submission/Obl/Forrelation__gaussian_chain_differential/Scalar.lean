import Mathlib
import Submission.Lib.ForrelationSupport.GaussianBasics
import Submission.Lib.GaussianStein.GaussianCDFStein

set_option autoImplicit false

namespace Submission.Obl.Forrelation__gaussian_chain_differential

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- The centered Gaussian CDF used at every link of the chain. -/
def squash (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x - 1 / 2

theorem squash_abs_le_half (x : ℝ) : |squash x| ≤ 1 / 2 :=
  Submission.Lib.ForrelationSupport.abs_gaussianCDF_le_half x

theorem squash_abs_le_one (x : ℝ) : |squash x| ≤ 1 := by
  linarith [squash_abs_le_half x]

/-- Express the Gaussian CDF as an ordinary integral of its density. -/
theorem gaussian_cdf_eq_integral (x : ℝ) :
    cdf (gaussianReal 0 1) x = ∫ y in Set.Iic x, gaussianPDFReal 0 1 y :=
  Submission.Lib.GaussianStein.standardGaussian_cdf_integral x

/-- Smoothness of the standard Gaussian density. -/
theorem gaussian_pdf_contDiff : ContDiff ℝ 1 (gaussianPDFReal 0 1) := by
  unfold gaussianPDFReal
  fun_prop

/-- The Gaussian CDF has derivative equal to the Gaussian density. -/
theorem gaussian_cdf_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y => cdf (gaussianReal 0 1) y) (gaussianPDFReal 0 1 x) x :=
  Submission.Lib.GaussianStein.hasDerivAt_standardGaussian_cdf x

theorem gaussian_cdf_contDiff : ContDiff ℝ 1 (fun x => cdf (gaussianReal 0 1) x) := by
  refine contDiff_one_iff_deriv.2 ⟨fun x => (gaussian_cdf_hasDerivAt x).differentiableAt, ?_⟩
  have hd : deriv (fun x => cdf (gaussianReal 0 1) x) = gaussianPDFReal 0 1 :=
    funext fun x => (gaussian_cdf_hasDerivAt x).deriv
  rw [hd]
  exact gaussian_pdf_contDiff.continuous

theorem squash_contDiff : ContDiff ℝ 1 squash :=
  gaussian_cdf_contDiff.sub contDiff_const

theorem squash_hasDerivAt (x : ℝ) : HasDerivAt squash (gaussianPDFReal 0 1 x) x := by
  exact (gaussian_cdf_hasDerivAt x).sub_const (1 / 2)

/-- The deliberately loose density bound needed by the energy chain rule. -/
theorem gaussian_pdf_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  have hs : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.2 (by nlinarith [Real.pi_gt_three])
  exact (Submission.Lib.GaussianStein.standardGaussianPDF_le x).trans
    (inv_le_one_of_one_le₀ hs)

theorem squash_deriv_abs_le_one (x : ℝ) : |deriv squash x| ≤ 1 := by
  rw [(squash_hasDerivAt x).deriv, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  exact gaussian_pdf_le_one x

end

end Submission.Obl.Forrelation__gaussian_chain_differential
