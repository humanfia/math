import Mathlib
import ChallengeDeps
import Submission.Lib.CuspidalTorsion
import Submission.Lib.ModularCuspChart
import Submission.Lib.PointedAlbanese
import Submission.Lib.PrimaryHeckeDescent
import Submission.Lib.PrimeChartGenericFiber
import Submission.Lib.PrimeEisensteinQuotient
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.CofiniteHecke
set_option linter.unusedVariables false
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
theorem Submission.Mazur.exists_primary_hecke_quotient_with_kernel_flag : ∀ (p ℓ : ℕ), Nat.Prime p → Nat.Prime ℓ → ℓ ∣ p - 1 → ∀ (B : Submission.Lib.PointedAlbanese.AbelianScheme (AlgebraicGeometry.Spec (CommRingCat.of ℚ))) (f : Quiver.Hom ((CategoryTheory.Over.pullback Submission.Lib.PrimeChartGenericFiber.genericInclusion).obj (Submission.Lib.ModularCuspChart.chart p)) B.group.X), CategoryTheory.CategoryStruct.comp ((CategoryTheory.Over.pullback Submission.Lib.PrimeChartGenericFiber.genericInclusion).map (Submission.Lib.ModularCuspChart.infinity p)) f = CategoryTheory.CategoryStruct.comp (CategoryTheory.CartesianMonoidalCategory.toUnit _) CategoryTheory.MonObj.one → f ≠ CategoryTheory.CategoryStruct.comp (CategoryTheory.CartesianMonoidalCategory.toUnit _) CategoryTheory.MonObj.one → Submission.Lib.CuspidalTorsion.IsSimple B → Submission.Lib.CuspidalTorsion.HasPointOfOrder B ℓ → ∃ (M : Submission.Lib.PrimeEisensteinQuotient.Model p) (D : Submission.Lib.PrimaryHeckeDescent.FieldFactor M) (a : Submission.Lib.PrimaryHeckeDescent.PrimaryIsogeny D ℓ) (v : Quiver.Hom D.A.group B.group), AlgebraicGeometry.Surjective v.hom.hom.left ∧ Nontrivial (Submission.Lib.PrimeEisensteinQuotient.onPoints a.h).ker ∧ Submission.Lib.PrimaryHeckeDescent.HasKernelFlag a.h ℓ := by
  intro p ℓ hp hℓ _ B f hf hn hs ht
  let := Fact.mk hp
  obtain ⟨M⟩ := RationalChartCurve.nonempty_heckeModel p hp
  obtain ⟨F⟩ := GoodHeckeModel.data_of_models (GoodHeckeModel.cofinite M) hℓ
  exact ⟨M, DivisionFieldRelations.exists_flagged_factor F hℓ f hf hn hs ht⟩
