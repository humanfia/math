-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/HessianMass.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianPath
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianSymbol
import Submission.Lib.FramedWeitzenbock.SpinReaction

/-! # Spinor mass and principal symbol in the extended Hessian -/

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates

open Submission.Lib.FramedMonopole
open Submission.Lib.FramedWeitzenbock (spinPair spinPair_value spinPair_nonneg)

noncomputable section

/-- The coupling to the background spinor squares to its physical length squared. -/
theorem hessian_spinor_mass_sq (Φ : Spinor) (v : Variation) :
    hessianPotential 0 Φ (hessianPotential 0 Φ v) = realPair Φ Φ • v := by
  apply Prod.ext
  · funext j
    fin_cases j <;> norm_num [hessianPotential, cliff_formula, realPair_formula, Fin.sum_univ_succ,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring
  · apply Prod.ext
    · apply Prod.ext <;> apply Complex.ext <;> norm_num [hessianPotential, cliff_formula, realPair_formula,
        Fin.sum_univ_succ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        smul_eq_mul] <;> ring
    · norm_num [hessianPotential, cliff_formula, realPair_formula, Fin.sum_univ_succ,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, smul_eq_mul]
      ring

/-- The first-order cross term cancels when the Hessian is squared. -/
theorem hessian_spinor_mass_anticommutes (ξ : Fin 3 → ℝ) (Φ : Spinor) (v : Variation) :
    hessianSymbol ξ (hessianPotential 0 Φ v) = -hessianPotential 0 Φ (hessianSymbol ξ v) := by
  apply Prod.ext
  · funext j
    fin_cases j <;> norm_num [hessianSymbol, hessianPotential, cliff_formula, realPair_formula, Fin.sum_univ_succ,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring
  · apply Prod.ext
    · apply Prod.ext <;> apply Complex.ext <;>
        norm_num [hessianSymbol, hessianPotential, cliff_formula, realPair_formula, Fin.sum_univ_succ,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring
    · norm_num [hessianSymbol, hessianPotential, cliff_formula, realPair_formula, Fin.sum_univ_succ,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, smul_eq_mul]
      ring

/-- Exact mass in the physical Euclidean norm on the eight real components. -/
theorem hessian_spinor_mass_pair (Φ : Spinor) (v w : Variation) :
    variationPair (hessianPotential 0 Φ v) (hessianPotential 0 Φ w) = realPair Φ Φ * variationPair v w := by
  rw [hessianPotential_symmetric, hessian_spinor_mass_sq]
  simp [variationPair, realPair_formula, Fin.sum_univ_succ, Complex.add_re, Complex.mul_re]
  ring

end

end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates
