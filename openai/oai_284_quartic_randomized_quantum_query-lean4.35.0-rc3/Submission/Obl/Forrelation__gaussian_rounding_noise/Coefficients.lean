import Submission.Obl.Forrelation__gaussian_rounding_noise.Definitions
import Submission.Obl.Forrelation__gaussian_rounding_noise.FiniteRounding
import Submission.Lib.ForrelationSupport.Forrelation

set_option autoImplicit false

namespace Submission.Obl.Forrelation__gaussian_rounding_noise

theorem pathForm_eq_coeff (k t : ℕ) (z : Coord k t → ℝ) :
    pathForm k t z = ∑ p : Fin (k + 2) → Fin (4 ^ t),
      pathCoeff k t p * ∏ h : Fin (k + 2), z (h, p h) := by
  unfold pathForm pathCoeff
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem blockPolynomial_pathCoeff (k t : ℕ) :
    blockPolynomial (pathCoeff k t) = pathForm k t := by
  funext z
  exact (pathForm_eq_coeff k t z).symm

theorem pathCoeff_sq_sum (k t : ℕ) :
    (∑ p : Fin (k + 2) → Fin (4 ^ t), pathCoeff k t p ^ 2) = 1 / (4 : ℝ) ^ t := by
  have hP : Submission.Lib.ForrelationSupport.pathPolynomial (pathCoeff k t) =
      (fun a : Input k t => pathForm k t (signs k t a)) := by
    funext a
    exact (pathForm_eq_coeff k t (signs k t a)).symm
  rw [← Submission.Lib.ForrelationSupport.cubeMean_pathPolynomial_sq, hP]
  exact Submission.Lib.ForrelationSupport.cubeMean_forrelation_sq k t

end Submission.Obl.Forrelation__gaussian_rounding_noise
