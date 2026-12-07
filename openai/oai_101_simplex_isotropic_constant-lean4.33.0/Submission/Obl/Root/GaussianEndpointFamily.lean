import Submission.Obl.Root.GaussianHomotopyLaw
import Submission.Obl.Root.PositiveMatrixLinear

open MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator ContDiff NNReal

namespace Submission.Obl.Root
open Submission.Lib.GaussianTransport
open Submission.Obl.Entropy__smooth_approximation
open Submission.Obl.Entropy__affine_exponential_moments
open HomotopyPotential

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The initial value of the actual affine Gaussian normalization homotopy. -/
theorem symmetricNormalization_affine_gaussian_law (V : E → ℝ)
    (P : PositiveMatrix (Fin m)) {φ : E → ℝ} {a : ℝ} {B : ℝ≥0}
    (hφ : ContDiff ℝ ∞ φ) (hcφ : ConvexOn ℝ univ φ)
    (hpos : ∀ x, (coordinateJacobian (gradient φ) x).PosDef)
    (ha : 0 < a)
    (hs : ∀ x, spectrum ℝ (coordinateJacobian (gradient φ) x) ⊆ Icc a (B : ℝ))
    (hmap : Measure.map (gradient φ) (stdGaussian E) = volume.withDensity
      (fun x => ENNReal.ofReal
        (affineDensity (positiveMatrixEquiv P) 0 (density (normalizedPotential V 0)) x))) :
    symmetricNormalization φ = selfAdjointCFC inverseGaussianHazard P.val := by
  have hL := lipschitz_of_jacobian_spectrum ha
    (Submission.Obl.Entropy__transport_covariance_completion.contDiff_gradient hφ
      (s := 1) (by exact WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))).differentiable_one (fun x => (hpos x).isHermitian) hs
  apply symmetricNormalization_gaussian_linear_law (hφ.of_le (by norm_num)) hcφ hL P.val P.property
  have h := hmap.trans (gaussian_affine_homotopy_law V (positiveMatrixEquiv P)).symm
  rw [← positiveMatrixEquiv_clm]
  convert! h using 1

end Submission.Obl.Root
