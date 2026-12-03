import Submission.Obl.Root.MatrixSpectralNorm
import Submission.Obl.Root.WeakJacobianLimit
import Submission.Obl.Entropy__transport_covariance_completion.Injective

open scoped NNReal Matrix.Norms.L2Operator

namespace Submission.Obl.Root

lemma fderiv_eq_coordinateJacobian {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (x) :
    fderiv ℝ F x = Matrix.toEuclideanCLM (𝕜 := ℝ) (coordinateJacobian F x) := by
  apply ContinuousLinearMap.ext
  intro v
  exact LinearMap.congr_fun
    (Submission.Obl.Entropy__transport_covariance_completion.derivative_matrix_eq F
      (coordinateJacobian F) (fun _ _ _ => rfl) x) v

/-- Positive spectral bounds on a continuous Jacobian give the common Lipschitz
constant used in transport compactness. -/
theorem lipschitz_of_jacobian_spectrum {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {a : ℝ} {b : ℝ≥0} (ha : 0 < a) (hF : Differentiable ℝ F)
    (hJ : ∀ x, (coordinateJacobian F x).IsHermitian)
    (hs : ∀ x, spectrum ℝ (coordinateJacobian F x) ⊆ Set.Icc a (b : ℝ)) :
    LipschitzWith b F := by
  apply lipschitzWith_of_nnnorm_fderiv_le hF
  intro x
  apply NNReal.coe_le_coe.1
  change ‖fderiv ℝ F x‖ ≤ (b : ℝ)
  rw [fderiv_eq_coordinateJacobian, Matrix.l2_opNorm_toEuclideanCLM]
  exact matrix_norm_le_of_positive_spectrum (hJ x) ha b.coe_nonneg (hs x)

end Submission.Obl.Root
