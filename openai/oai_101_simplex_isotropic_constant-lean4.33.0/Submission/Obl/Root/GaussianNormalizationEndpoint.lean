import Submission.Obl.Root.QuadraticGradient
import Submission.Obl.Root.SymmetricNormalization
import Submission.Obl.Root.JacobianLipschitz

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped NNReal Matrix.Norms.L2Operator

namespace Submission.Obl.Root

open Submission.Lib.GaussianTransport

theorem symmetricNormalization_gaussian_linear_law {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ≥0}
    (hφ : ContDiff ℝ 1 φ) (hcφ : ConvexOn ℝ Set.univ φ)
    (hLip : LipschitzWith K (gradient φ))
    (P : selfAdjoint (Matrix (Fin m) (Fin m) ℝ)) (hP : (P : Matrix (Fin m) (Fin m) ℝ).PosDef)
    (hmap : Measure.map (gradient φ) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
      Measure.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (P : Matrix (Fin m) (Fin m) ℝ))
        (stdGaussian (EuclideanSpace ℝ (Fin m)))) :
    symmetricNormalization φ = selfAdjointCFC inverseGaussianHazard P := by
  have hp := Matrix.isPositive_toEuclideanLin_iff.2 hP.posSemidef
  have he := gaussian_gradient_eq_linear_of_law hφ hcφ hLip
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (P : Matrix (Fin m) (Fin m) ℝ))
    hp.isSymmetric hp.inner_nonneg_left hmap
  apply symmetricNormalization_of_constant_jacobian
  intro x
  apply (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (coordinateJacobian (gradient φ) x) =
    Matrix.toEuclideanCLM (𝕜 := ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
  rw [← fderiv_eq_coordinateJacobian, he, ContinuousLinearMap.fderiv]

end Submission.Obl.Root
