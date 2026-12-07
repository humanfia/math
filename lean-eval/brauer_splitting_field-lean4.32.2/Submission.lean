import Submission.PLocalContradiction

open scoped TensorProduct

namespace Submission

theorem brauer_splitting_field (G : Type) [Group G] [Fintype G]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    ∃ (φ : CyclotomicField (Monoid.exponent G) ℚ →+* ℂ)
      (W : Type) (_ : AddCommGroup W)
      (_ : Module (CyclotomicField (Monoid.exponent G) ℚ) W)
      (σ : Representation (CyclotomicField (Monoid.exponent G) ℚ) G W),
      letI : Algebra (CyclotomicField (Monoid.exponent G) ℚ) ℂ := φ.toAlgebra
      ∃ (f : (ℂ ⊗[CyclotomicField (Monoid.exponent G) ℚ] W) ≃ₗ[ℂ] V),
        ∀ (g : G) (x : ℂ ⊗[CyclotomicField (Monoid.exponent G) ℚ] W),
          f ((σ g).baseChange ℂ x) = ρ g (f x) := by
  refine ⟨Helpers.cyclotomicEmbedding G, ?_⟩
  change Helpers.Descends (Helpers.cyclotomicEmbedding G) ρ
  apply Helpers.descends_of_irreducible_descends
  intro U instAddU instModuleU instFiniteU τ hτ
  letI : AddCommGroup U := instAddU
  letI : Module ℂ U := instModuleU
  letI : FiniteDimensional ℂ U := instFiniteU
  letI : Representation.IsIrreducible τ := hτ
  exact Helpers.irreducible_descends_to_cyclotomic τ

end Submission
