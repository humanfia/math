import Mathlib
import ChallengeDeps
import Submission.Lib.PrimaryHeckeDescent
import Submission.Lib.PrimeEisensteinQuotient
import Submission.Lib.ScalarPointDescent
import Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
import Submission.Obl.Mazur__hecke_field_factor_rational_point_height
import Submission.Obl.Mazur__primary_section_index_of_isogeny_chain
theorem Submission.Mazur.finite_points_of_primary_hecke_kernel_flag : ∀ (p ℓ : ℕ), Nat.Prime p → Nat.Prime ℓ → ℓ ∣ p - 1 → ∀ (M : Submission.Lib.PrimeEisensteinQuotient.Model p) (D : Submission.Lib.PrimaryHeckeDescent.FieldFactor M) (a : Submission.Lib.PrimaryHeckeDescent.PrimaryIsogeny D ℓ), Nontrivial (Submission.Lib.PrimeEisensteinQuotient.onPoints a.h).ker → Submission.Lib.PrimaryHeckeDescent.HasKernelFlag a.h ℓ → Finite (Quiver.Hom (CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id (AlgebraicGeometry.Spec (CommRingCat.of ℚ)))) D.A.group.X) := by
  intro p ℓ hp hℓ hdvd M D a hker hflag
  have chain := Submission.Mazur.isogeny_chain_of_geometric_kernel_flag
    D.A a.h ℓ hℓ a.finite a.onto hflag
  obtain ⟨hindex, hbound⟩ := Submission.Mazur.primary_section_index_of_isogeny_chain
    p ℓ hp hℓ hdvd M D a hker
    (Submission.Mazur.hecke_field_factor_good_reduction_away_from_level p hp M D) chain
  obtain ⟨H, hNorthcott, hnonneg, C, hpar⟩ :=
    Submission.Mazur.hecke_field_factor_rational_point_height p hp M D
  exact @Submission.Lib.ScalarPointDescent.FieldFactorIndex.finite_of_primary_index_height
    p M D ℓ a hindex hbound H hNorthcott hnonneg C hpar
