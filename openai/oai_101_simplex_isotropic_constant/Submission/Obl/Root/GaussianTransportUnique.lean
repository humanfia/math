import Submission.Obl.Root.GaussianPotentialIntegrability
import Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.GaussianDensity

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped NNReal

namespace Submission.Obl.Root

/-- A Lipschitz convex-gradient transport of standard Gaussian measure is
determined everywhere by its target law. -/
theorem gaussian_convex_transport_unique {m : ℕ}
    {φ ψ : EuclideanSpace ℝ (Fin m) → ℝ} {K L : ℝ≥0}
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hcφ : ConvexOn ℝ Set.univ φ) (hcψ : ConvexOn ℝ Set.univ ψ)
    (hLipφ : LipschitzWith K (gradient φ)) (hLipψ : LipschitzWith L (gradient ψ))
    (hmap : Measure.map (gradient φ) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
      Measure.map (gradient ψ) (stdGaussian (EuclideanSpace ℝ (Fin m)))) :
    gradient φ = gradient ψ := by
  have hae := convex_gradient_transport_unique_ae hcφ hcψ
    (hφ.differentiable one_ne_zero) (hψ.differentiable one_ne_zero)
    hLipφ.continuous.measurable.aemeasurable hLipψ.continuous.measurable.aemeasurable
    (gaussian_integrable_potential hφ hLipφ) (gaussian_integrable_potential hψ hLipψ)
    (gaussian_integrable_correlation hLipφ) (gaussian_integrable_correlation hLipψ) hmap
  have hv := Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.volume_absolutelyContinuous_gaussian.ae_eq hae
  exact (Continuous.ae_eq_iff_eq volume hLipφ.continuous hLipψ.continuous).1 hv

end Submission.Obl.Root
