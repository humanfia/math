import Submission.IndBaseChange
import Submission.IsotypicDescent

namespace Submission.Helpers

section InducedMultiplicityOne

variable {G H V A U : Type}
variable [Group G] [Fintype G] [Group H]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [AddCommGroup A] [Module ℂ A]
variable [AddCommGroup U] [Module ℂ U]

/-- An irreducible representation descends if it occurs with multiplicity one
in an induced one-dimensional representation whose remaining summand has no
copy of that irreducible. -/
theorem irreducible_descends_of_ind_oneDimensional_prod
    (inclusion : H →* G) (hinclusion : Function.Injective inclusion)
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (eta : Representation ℂ H A) (basis : ℂ ≃ₗ[ℂ] A)
    (tau' : Representation ℂ G U)
    (e : (Representation.ind inclusion eta).Equiv (rho.prod tau'))
    (hzero : complexCharacterOperator rho tau' = 0) :
    Descends (cyclotomicEmbedding G) rho := by
  rcases oneDimensional_ind_descends_cyclotomic
      G H inclusion hinclusion A eta basis with
    ⟨W, instAdd, instModule, sigma, f, hf⟩
  letI : AddCommGroup W := instAdd
  letI : Module (CyclotomicField (Monoid.exponent G) ℚ) W := instModule
  letI : Algebra (CyclotomicField (Monoid.exponent G) ℚ) ℂ :=
    (cyclotomicEmbedding G).toAlgebra
  let ebase :
      (baseChangeRepresentation
        (K := CyclotomicField (Monoid.exponent G) ℚ) (L := ℂ) sigma).Equiv
          (Representation.ind inclusion eta) :=
    Representation.Equiv.mk f fun g ↦ by
      ext x
      exact hf g x
  exact irreducible_descends_of_equiv_prod rho sigma tau' (ebase.trans e) hzero

end InducedMultiplicityOne

end Submission.Helpers
