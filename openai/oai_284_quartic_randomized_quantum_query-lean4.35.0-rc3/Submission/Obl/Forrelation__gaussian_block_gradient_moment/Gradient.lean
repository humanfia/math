import Submission.Obl.Forrelation__gaussian_block_gradient_moment.Representation
import Submission.Obl.Forrelation__gaussian_block_gradient_moment.Integrability

namespace Submission.Obl.Forrelation__gaussian_block_gradient_moment

open MeasureTheory Submission.Lib.ForrelationSupport

lemma sum_gradient_sq_eq_extension (k t : ℕ)
    (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) :
    (∑ hj : Fin (k + 2) × Fin (4 ^ t),
      (fderiv ℝ (smoothForm k t) (fun x => gaussianBias k t G x.1 x.2)
        (Pi.single hj 1)) ^ 2) =
      ∑ i : Fin ((k + 2) * 4 ^ t),
        extensionDerivative (forrelation k t) (flatGaussianBias k t G) {i} ^ 2 := by
  classical
  simp_rw [fderiv_smoothForm]
  change (∑ hj : Fin (k + 2) × Fin (4 ^ t),
    extensionDerivative (forrelation k t) (flatGaussianBias k t G) {finProdFinEquiv hj} ^ 2) = _
  exact Equiv.sum_comp (finProdFinEquiv : Fin (k + 2) × Fin (4 ^ t) ≃
    Fin ((k + 2) * 4 ^ t))
    (fun i : Fin ((k + 2) * 4 ^ t) =>
      extensionDerivative (forrelation k t) (flatGaussianBias k t G) {i} ^ 2)

lemma integrable_gradient_sq (k t : ℕ) :
    Integrable (fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ =>
      ∑ hj : Fin (k + 2) × Fin (4 ^ t),
        (fderiv ℝ (smoothForm k t) (fun x => gaussianBias k t G x.1 x.2)
          (Pi.single hj 1)) ^ 2)
      (Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) =>
        ProbabilityTheory.gaussianReal 0 1)) := by
  simp_rw [sum_gradient_sq_eq_extension]
  exact integrable_sum_extensionDerivative_sq_gaussian k t (forrelation k t) (fun i => {i})

end Submission.Obl.Forrelation__gaussian_block_gradient_moment
