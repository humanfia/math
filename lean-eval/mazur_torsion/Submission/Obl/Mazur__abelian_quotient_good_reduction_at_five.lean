import Mathlib
import ChallengeDeps
import Submission.Lib.ModularCuspChart
import Submission.Lib.PointedAlbanese
import Submission.Lib.PrimeChartNormalization
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.FiniteReturn
open AlgebraicGeometry CategoryTheory
open Submission.Lib.PointedAlbanese Submission.Lib.ModularCuspChart
open Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
theorem Submission.Mazur.abelian_quotient_good_reduction_at_five : ∀ (J : Submission.Lib.PointedAlbanese.AbelianScheme Submission.Lib.ModularCuspChart.base) (D : Submission.Lib.PointedAlbanese.AbelianScheme (AlgebraicGeometry.Spec (CommRingCat.of ℚ))) (q : Quiver.Hom ((CategoryTheory.Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Submission.Lib.ModularCuspChart.BaseRing ℚ)))).mapGrp.obj J.group) D.group), AlgebraicGeometry.Surjective q.hom.hom.left → ∃ A : Submission.Lib.PointedAlbanese.AbelianScheme Submission.Lib.ModularCuspChart.base, Nonempty (CategoryTheory.Iso ((CategoryTheory.Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Submission.Lib.ModularCuspChart.BaseRing ℚ)))).mapGrp.obj A.group) D.group) := by
  intro J D q hq
  let i := Spec.map (CommRingCat.ofHom (algebraMap BaseRing ℚ))
  have := Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
  obtain ⟨m, hm⟩ := exists_finite_return (Submission.Lib.GeometricDivisors.baseChange i J) D q
  exact good_reduction_of_finite_return J J D q m
