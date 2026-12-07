import Mathlib
import ChallengeDeps
import Submission.Lib.CuspidalTorsion
import Submission.Lib.ModularCuspChart
import Submission.Lib.PointedAlbanese
import Submission.Lib.PrimeChartGenericFiber
import Submission.Lib.AbelianQuotientPoints
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
import Submission.Obl.Mazur__finite_points_of_primary_hecke_kernel_flag
set_option linter.unusedVariables false
theorem Submission.Mazur.simple_prime_level_torsion_factor_finite : ∀ (p ℓ : ℕ), Nat.Prime p → Nat.Prime ℓ → ℓ ∣ p - 1 → ∀ (B : Submission.Lib.PointedAlbanese.AbelianScheme (AlgebraicGeometry.Spec (CommRingCat.of ℚ))) (f : Quiver.Hom ((CategoryTheory.Over.pullback Submission.Lib.PrimeChartGenericFiber.genericInclusion).obj (Submission.Lib.ModularCuspChart.chart p)) B.group.X), CategoryTheory.CategoryStruct.comp ((CategoryTheory.Over.pullback Submission.Lib.PrimeChartGenericFiber.genericInclusion).map (Submission.Lib.ModularCuspChart.infinity p)) f = CategoryTheory.CategoryStruct.comp (CategoryTheory.CartesianMonoidalCategory.toUnit _) CategoryTheory.MonObj.one → f ≠ CategoryTheory.CategoryStruct.comp (CategoryTheory.CartesianMonoidalCategory.toUnit _) CategoryTheory.MonObj.one → Submission.Lib.CuspidalTorsion.IsSimple B → Submission.Lib.CuspidalTorsion.HasPointOfOrder B ℓ → Finite (Quiver.Hom (CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id (AlgebraicGeometry.Spec (CommRingCat.of ℚ)))) B.group.X) := by
  intro p ℓ hp hℓ hdiv B f hbase hf hsimple htors
  obtain ⟨M, D, a, v, hv, hker, hflag⟩ :=
    Submission.Mazur.exists_primary_hecke_quotient_with_kernel_flag
      p ℓ hp hℓ hdiv B f hbase hf hsimple htors
  have := Submission.Mazur.finite_points_of_primary_hecke_kernel_flag p ℓ hp hℓ hdiv M D a hker hflag
  exact Submission.Lib.AbelianQuotientPoints.finite_points_of_surjective_hom D.A B v
