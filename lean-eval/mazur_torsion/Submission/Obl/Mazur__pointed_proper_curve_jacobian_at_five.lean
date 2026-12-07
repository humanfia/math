import Mathlib
import ChallengeDeps
import Submission.Lib.ModularCuspChart
import Submission.Lib.PointedAlbanese
import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.GeneratedTarget
theorem Submission.Mazur.pointed_proper_curve_jacobian_at_five : ∀ (C : CategoryTheory.Over Submission.Lib.ModularCuspChart.base), AlgebraicGeometry.SmoothOfRelativeDimension 1 C.hom → AlgebraicGeometry.IsProper C.hom → AlgebraicGeometry.GeometricallyIntegral C.hom → ∀ (c : Submission.Lib.ModularCuspChart.Section C), ∃ (J : Submission.Lib.PointedAlbanese.AbelianScheme Submission.Lib.ModularCuspChart.base) (a : Quiver.Hom C J.group.X), Submission.Lib.PointedAlbanese.IsAlbanese c J a := by
  intro C hdim hproper hgeom c
  exact Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.BoundedRelations.exists_albanese_of_generated_targets
    c (Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.exists_generated_target c)
