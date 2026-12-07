import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Noetherian.Basic

open Function

namespace Submission.ProjectiveSpace

theorem finite_of_exact_neighbors
    {R A B C : Type*} [CommRing R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    [IsNoetherianRing R] [Module.Finite R A] [Module.Finite R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : Exact f g) :
    Module.Finite R B := by
  letI : IsNoetherian R C := inferInstance
  letI : IsNoetherian R g.range := inferInstance
  letI : Module.Finite R g.range := inferInstance
  exact Module.Finite.of_exact h.linearMap_rangeRestrict
    g.surjective_rangeRestrict

end Submission.ProjectiveSpace
