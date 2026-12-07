import Mathlib
import ChallengeDeps
import Submission.Lib.PointedAlbanese
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Factor
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.FiniteAlgebra
set_option linter.unusedVariables false
theorem Submission.Mazur.abelian_hom_connected_finite_factor : ∀ (V B : Submission.Lib.PointedAlbanese.AbelianScheme (AlgebraicGeometry.Spec (CommRingCat.of ℚ))) (h : Quiver.Hom V.group B.group), h.hom.hom ≠ CategoryTheory.CategoryStruct.comp (CategoryTheory.CartesianMonoidalCategory.toUnit _) CategoryTheory.MonObj.one → ∃ (D : Submission.Lib.PointedAlbanese.AbelianScheme (AlgebraicGeometry.Spec (CommRingCat.of ℚ))) (q : Quiver.Hom V.group D.group) (m : Quiver.Hom D.group B.group) (d : ℕ), CategoryTheory.CategoryStruct.comp q m = h ∧ AlgebraicGeometry.GeometricallyConnected q.hom.hom.left ∧ AlgebraicGeometry.IsFinite m.hom.hom.left ∧ AlgebraicGeometry.SmoothOfRelativeDimension (d + 1) D.group.X.hom := by
  apply Submission.Obl.Mazur__abelian_hom_connected_finite_factor.factor_of_finite_integral_closure
  intro A C _ _ _ _ _ _ _
  exact Submission.Obl.Mazur__abelian_hom_connected_finite_factor.finite_integralClosure_of_finiteType_field ℚ A C
