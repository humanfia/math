import Mathlib
import ChallengeDeps
import Submission.Lib.GeometricDivisors
import Submission.Lib.PointedAlbanese
import Submission.Lib.PrimaryHeckeDescent
import Submission.Lib.PrimeEisensteinQuotient
import Submission.Lib.SplitToricReduction
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ChainCharacters
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.JacobianToricDescent
open Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian in
theorem Submission.Mazur.primary_section_index_of_split_toric_jacobian : ∀ (p ℓ : ℕ) (hp : Nat.Prime p), Nat.Prime ℓ → ℓ ∣ p - 1 → ∀ (M : Submission.Lib.PrimeEisensteinQuotient.Model p), Nonempty (@Submission.Lib.SplitToricReduction.AtLevel p ⟨hp⟩ M.J) → ∀ (D : Submission.Lib.PrimaryHeckeDescent.FieldFactor M) (a : Submission.Lib.PrimaryHeckeDescent.PrimaryIsogeny D ℓ), Nontrivial (Submission.Lib.PrimeEisensteinQuotient.onPoints a.h).ker → (∀ (r : ℕ) [Fact (Nat.Prime r)], r ≠ p → ∃ J : Submission.Lib.PointedAlbanese.AbelianScheme (AlgebraicGeometry.Spec (CommRingCat.of (Rat.padicValuation r).valuationSubring)), Nonempty (CategoryTheory.Iso (Submission.Lib.GeometricDivisors.baseChange (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (Rat.padicValuation r).valuationSubring.subtype)) J).group D.A.group)) → (∃ (n : ℕ) (V : ℕ → Submission.Lib.PointedAlbanese.AbelianScheme Submission.Lib.PrimeEisensteinQuotient.baseQ) (q : ∀ i : ℕ, Quiver.Hom D.A.group (V i).group) (s : ∀ i : ℕ, Quiver.Hom (V i).group (V (i + 1)).group) (e : CategoryTheory.Iso (V n).group D.A.group), CategoryTheory.IsIso (q 0) ∧ CategoryTheory.CategoryStruct.comp (q n) e.hom = a.h ∧ (∀ i : ℕ, AlgebraicGeometry.IsFinite (s i).hom.hom.left ∧ AlgebraicGeometry.Surjective (s i).hom.hom.left) ∧ ∀ i : ℕ, i < n → CategoryTheory.CategoryStruct.comp (q i) (s i) = q (i + 1) ∧ Submission.Lib.PrimaryHeckeDescent.IsLayer ℓ ⊥ (Submission.Lib.PrimeEisensteinQuotient.onPoints (s i)).ker) → ((CategoryTheory.yonedaGrp.map a.h).app (Opposite.op (CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id Submission.Lib.PrimeEisensteinQuotient.baseQ)))).hom.range.FiniteIndex ∧ ((CategoryTheory.yonedaGrp.map a.h).app (Opposite.op (CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id Submission.Lib.PrimeEisensteinQuotient.baseQ)))).hom.range.index ≤ Nat.card ((CategoryTheory.yonedaGrp.map a.h).app (Opposite.op (CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id Submission.Lib.PrimeEisensteinQuotient.baseQ)))).hom.ker := by
  intro p ℓ hp hℓ hd M ⟨N⟩ D a _ good chain
  let : Fact p.Prime := ⟨hp⟩
  let : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨n, V, q, s, e, h₀, hn, hfs, step⟩ := chain
  obtain ⟨H⟩ := Kummer.prime_layer_chain_of_maps a.h ℓ n V q s e h₀ hn hfs step
  exact ToricReduction.primary_index_from_jacobian D a H good hd N
