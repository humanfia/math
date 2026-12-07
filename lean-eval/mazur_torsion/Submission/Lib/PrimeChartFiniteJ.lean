import Submission.Lib.PrimeChartCompactification.AffineClosure
import Submission.Lib.PrimeChartCompactification.ChartModel
namespace Submission.Lib.PrimeChartFiniteJ
open AlgebraicGeometry CategoryTheory ModularCuspChart PrimeChartCompactification
attribute [local instance] MvPolynomial.gradedAlgebra
variable (p : ℕ) [Fact p.Prime]
/-- The normalization map to the projective line, in coordinates with t = X₀/X₁. -/
noncomputable def projection : (ChartModel.curve p).left ⟶ Proj (ProjectiveLine.grading BaseRing) := by
  letI : IsAffine (chart p).left := inferInstanceAs (IsAffine (Spec (.of (chartAlgebra p))))
  letI := ProjectiveLine.proper_structureMap BaseRing
  letI := quasiSeparatedSpace_of_quasiSeparated (ProjectiveLine.structureMap BaseRing)
  exact (ChartModel.toProjectiveLine p).fromNormalization
/-- The inverse image of D₊(X₀), where j = X₁/X₀ is finite. -/
noncomputable def finiteJ : (ChartModel.curve p).left.Opens :=
  projection p ⁻¹ᵁ Proj.basicOpen (ProjectiveLine.grading BaseRing) (MvPolynomial.X 0)
end Submission.Lib.PrimeChartFiniteJ
