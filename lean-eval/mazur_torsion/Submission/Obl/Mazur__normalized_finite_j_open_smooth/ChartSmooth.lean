import Submission.Lib.NormalLineModel.NormalizationSmooth
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ChartFiniteness
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ChartDimension
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped Polynomial TensorProduct
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization
open Submission.Lib.PrimeChartCompactification Submission.Lib.PrimeChartFiniteJ
/-- The generic normalization is a smooth curve. Reducedness and integral
closedness on the full special fiber give smoothness over the DVR, and the
intersection with the cusp chart identifies the relative dimension. -/
theorem finiteJ_smooth_of_normal_special_fiber (p : ℕ) [Fact p.Prime]
    [IsReduced ((ResidueField BaseRing) ⊗[BaseRing] (jIntegralAlgebra p))]
    [IsIntegrallyClosed ((ResidueField BaseRing) ⊗[BaseRing] (jIntegralAlgebra p))] :
    SmoothOfRelativeDimension 1 ((finiteJ p).ι ≫ (ChartModel.curve p).hom) := by
  have := baseRing_isDiscreteValuationRing
  have := perfect_base_residue
  have := finite_over_jFractionField p jFractionField
  have := jIntegralAlgebra_finite p
  have h := Submission.Lib.NormalLineModel.normalization_smooth_of_closed_fiber
    BaseRing (jIntegralAlgebra p) jFractionField (functionField p)
  exact finiteJ_dimension_of_smooth p (RingHom.smooth_algebraMap.mpr h)
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
