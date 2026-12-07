import Mathlib
import ChallengeDeps
import Submission.Lib.CuspidalTorsion
import Submission.Lib.PointedAlbanese
import Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient.Reciprocity
open Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
theorem Submission.Mazur.abelian_prime_torsion_simple_quotient : ∀ (J : Submission.Lib.PointedAlbanese.AbelianScheme (AlgebraicGeometry.Spec (CommRingCat.of ℚ))) (ℓ : ℕ), Nat.Prime ℓ → Submission.Lib.CuspidalTorsion.HasPointOfOrder J ℓ → ∃ (B : Submission.Lib.PointedAlbanese.AbelianScheme (AlgebraicGeometry.Spec (CommRingCat.of ℚ))) (h : Quiver.Hom J.group B.group), h.hom.hom ≠ CategoryTheory.CategoryStruct.comp (CategoryTheory.CartesianMonoidalCategory.toUnit _) CategoryTheory.MonObj.one ∧ Submission.Lib.CuspidalTorsion.IsSimple B ∧ Submission.Lib.CuspidalTorsion.HasPointOfOrder B ℓ := by
  exact simple_factor_of_reciprocity finite_hom_reciprocity
