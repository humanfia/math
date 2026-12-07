import Mathlib
import ChallengeDeps
import Submission.Lib.PrimeChartFiniteJ
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ChartNormal
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ChartSmooth
set_option linter.unusedVariables false
theorem Submission.Mazur.normalized_finite_j_open_smooth : ∀ (p : ℕ) [Fact (Nat.Prime p)], 13 < p → AlgebraicGeometry.SmoothOfRelativeDimension 1 (CategoryTheory.CategoryStruct.comp (Submission.Lib.PrimeChartFiniteJ.finiteJ p).ι (Submission.Lib.PrimeChartCompactification.ChartModel.curve p).hom) := by
  intro p hp hp₁₃
  obtain ⟨hred, hnorm⟩ := Submission.Obl.Mazur__normalized_finite_j_open_smooth.finite_j_normal_fibers
    p (by omega) (IsLocalRing.ResidueField Submission.Lib.ModularCuspChart.BaseRing)
  exact Submission.Obl.Mazur__normalized_finite_j_open_smooth.finiteJ_smooth_of_normal_special_fiber p
