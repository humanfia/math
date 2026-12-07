-- Adapted from: here:o017
import Submission.Lib.GroupSchemeSpecialization.Group
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Valuation.Discrete.Basic
namespace Submission.Lib.GroupSchemeSpecialization
open AlgebraicGeometry CategoryTheory IsLocalRing MonoidalCategory
private abbrev R₅ : Type := (@Rat.padicValuation 5 ⟨Nat.prime_five⟩).valuationSubring
private theorem padic_nontrivial (p : ℕ) [Fact p.Prime] :
    (Rat.padicValuation p).IsNontrivial := by
  refine ⟨(p : ℚ), ?_, ?_⟩
  · rw [Rat.padicValuation_self]
    simp
  · rw [Rat.padicValuation_self, ← WithZero.exp_zero, ne_eq, WithZero.exp_injective.eq_iff]
    decide
/-- For a flat group scheme locally of finite type over the localization of ℤ
at five, a finite group of integral sections injects into the special fiber. -/
theorem five_reduction_injective (G : Over (Spec (.of R₅)))
    [GrpObj G] [Flat G.hom] [LocallyOfFiniteType G.hom]
    [hs : Finite (Over.mk (𝟙 (Spec (.of R₅))) ⟶ G)] :
    Function.Injective (fun s : Over.mk (𝟙 (Spec (.of R₅))) ⟶ G =>
      Spec.map (CommRingCat.ofHom (residue R₅)) ≫ s.left) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have := padic_nontrivial 5
  let v := Rat.padicValuation 5
  have hR : maximalIdeal v.valuationSubring = Ideal.span {(5 : v.valuationSubring)} := by
    apply Valuation.IsUniformizer.is_generator
    rw [Valuation.IsUniformizer.iff,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective (Rat.surjective_padicValuation 5)]
    exact Rat.padicValuation_self 5
  have : Finite (𝟙_ (Over (Spec (.of v.valuationSubring))) ⟶ G) := hs
  exact reduction_injective_of_flat_finite_sections (R := .of v.valuationSubring) hR G
end Submission.Lib.GroupSchemeSpecialization
