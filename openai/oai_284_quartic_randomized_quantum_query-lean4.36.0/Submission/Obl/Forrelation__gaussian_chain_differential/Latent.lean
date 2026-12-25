import Submission.Obl.Forrelation__gaussian_chain_differential.Polynomial
import Submission.Obl.Forrelation__gaussian_chain_differential.Scalar

set_option autoImplicit false

namespace Submission.Obl.Forrelation__gaussian_chain_differential

noncomputable section

/-- The exact block means, sharing their definition with the accepted support library. -/
def blockInput (k t : ℕ) (G : Fin (k + 1) × Fin (4 ^ t) → ℝ)
    (hj : Fin (k + 2) × Fin (4 ^ t)) : ℝ :=
  Submission.Lib.ForrelationSupport.gaussianBias k t G hj.1 hj.2

/-- The exact latent Gaussian-chain observable in the frozen obligation. -/
def latent (k t : ℕ) (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) : ℝ :=
  pathPolynomial t (k + 1) (blockInput k t G)

theorem blockInput_contDiff (k t : ℕ) : ContDiff ℝ 1 (blockInput k t) := by
  apply contDiff_pi.mpr
  intro hj
  have hg : ContDiff ℝ 1 Submission.Lib.ForrelationSupport.gaussianCDF := squash_contDiff
  unfold blockInput Submission.Lib.ForrelationSupport.gaussianBias
  apply ContDiff.mul
  · split_ifs
    · exact contDiff_const
    · apply hg.comp
      fun_prop
  · split_ifs
    · exact contDiff_const
    · apply hg.comp
      fun_prop

theorem latent_contDiff (k t : ℕ) : ContDiff ℝ 1 (latent k t) :=
  (pathPolynomial_contDiff t (k + 1)).comp (blockInput_contDiff k t)

theorem latent_abs_le_one (k t : ℕ) (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) :
    |latent k t G| ≤ 1 := by
  apply pathPolynomial_abs_le_one
  intro h i
  exact Submission.Lib.ForrelationSupport.abs_gaussianBias_le_one k t G h i

end

end Submission.Obl.Forrelation__gaussian_chain_differential
