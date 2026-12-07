import Mathlib
import ChallengeDeps
import Submission.Lib.PointedAlbanese
import Submission.Lib.PrimaryHeckeDescent
import Submission.Lib.PrimeEisensteinQuotient
import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.FiniteCoordinates
set_option linter.unusedVariables false
theorem Submission.Mazur.hecke_field_factor_rational_point_height : ∀ (p : ℕ), Nat.Prime p → ∀ (M : Submission.Lib.PrimeEisensteinQuotient.Model p) (D : Submission.Lib.PrimaryHeckeDescent.FieldFactor M), ∃ H : ((CategoryTheory.yonedaGrp.obj D.A.group).obj (Opposite.op (CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id Submission.Lib.PrimeEisensteinQuotient.baseQ)))) → ℝ, Northcott H ∧ (∀ x, 0 ≤ H x) ∧ ∃ C : ℝ, ∀ x y, |H (x * y) + H (x / y) - 2 * (H x + H y)| ≤ C := by
  intro p hp M D
  exact Submission.Obl.Mazur__hecke_field_factor_rational_point_height.FiniteCoordinates.height hp M D
