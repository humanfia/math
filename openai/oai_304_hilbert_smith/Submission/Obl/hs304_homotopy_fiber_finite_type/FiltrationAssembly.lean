import Submission.Obl.hs304_homotopy_fiber_finite_type.FiniteAlgebra

namespace Submission.Obl.hs304_homotopy_fiber_finite_type

open CategoryTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- A finite filtration whose graded pieces are subquotients of finitely generated
modules is itself finitely generated. This is the final Serre-filtration argument. -/
theorem finite_of_subquotient_filtration {R : Type} [Ring R] [IsNoetherianRing R]
    (M : ModuleCat.{0} R) (F : ℕ → Submodule R M) (hF : Monotone F) (N : ℕ)
    (hbot : F 0 = ⊥) (htop : F N = ⊤)
    (A : ℕ → ModuleCat.{0} R) (hA : ∀ i < N, Module.Finite R (A i))
    (hpieces : ∀ i < N, ∃ S : Submodule R (A i),
      ∃ g : S →ₗ[R] (F (i + 1) ⧸ (F i).comap (F (i + 1)).subtype),
        Function.Surjective g) : Module.Finite R M := by
  apply finite_of_finite_filtration F hF N hbot htop
  intro i hi
  obtain ⟨S, g, hg⟩ := hpieces i hi
  have := hA i hi
  have : Module.Finite R S := Module.Finite.of_injective S.subtype S.injective_subtype
  exact Module.Finite.of_surjective g hg

end Submission.Obl.hs304_homotopy_fiber_finite_type
