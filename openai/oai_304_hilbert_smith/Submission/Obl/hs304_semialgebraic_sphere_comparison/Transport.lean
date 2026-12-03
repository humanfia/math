import Submission.Lib.HS304FiniteAlgebra

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_sphere_comparison

/-- An exponent bound is preserved by a commuting pair of additive
equivalences on the source and target. -/
theorem bound_of_addEquiv
    {A B C D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D]
    (f : A →+ B) (g : C →+ D) (a : A ≃+ C) (b : B ≃+ D)
    (comm : ∀ x, g (a x) = b (f x)) (q : ℕ)
    (h : Submission.Lib.HS304FiniteAlgebra.HasExponentBound f q) :
    Submission.Lib.HS304FiniteAlgebra.HasExponentBound g q := by
  constructor
  · intro x hx
    have hf : f (a.symm x) = 0 := by
      apply b.injective
      rw [← comm]
      simpa using hx
    have hz := congrArg a (h.1 _ hf)
    simpa using hz
  · intro y
    obtain ⟨x, hx⟩ := h.2 (b.symm y)
    refine ⟨a x, ?_⟩
    rw [comm, hx, map_nsmul, b.apply_symm_apply]

end Submission.Obl.hs304_semialgebraic_sphere_comparison
