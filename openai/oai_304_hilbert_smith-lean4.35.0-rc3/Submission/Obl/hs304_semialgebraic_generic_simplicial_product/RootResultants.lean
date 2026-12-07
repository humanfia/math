import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.OrderedRootSheets
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set Filter Topology

noncomputable section

/-- A family separable after an injective extension of its coefficient ring has
a nonzero derivative resultant in the original coefficient ring. -/
theorem polynomial_derivative_resultant_ne_zero_of_map_separable
    {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    (P : Polynomial R) (φ : R →+* K) (hφ : Function.Injective φ)
    (hP : (P.map φ).Separable) : P.resultant P.derivative ≠ 0 := by
  intro h
  have hcop : IsCoprime (P.map φ) (P.derivative.map φ) := by
    simpa only [Polynomial.derivative_map] using (Polynomial.separable_def _).mp hP
  apply Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hφ,
    Polynomial.natDegree_map_eq_of_injective hφ, Polynomial.resultant_map_map, h,
    map_zero]

/-- Nonvanishing of the leading coefficient and derivative resultant forces
every root of a specialization to be simple. -/
theorem polynomial_specialization_simple_of_resultant
    {R K : Type*} [CommRing R] [Field K] (P : Polynomial R) (φ : R →+* K)
    (hlead : φ P.leadingCoeff ≠ 0) (hres : φ (P.resultant P.derivative) ≠ 0)
    (t : K) (ht : Polynomial.eval₂ φ t P = 0) :
    Polynomial.eval₂ φ t P.derivative ≠ 0 := by
  by_cases hd : P.natDegree = 0
  · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hd
    subst P
    exact (hlead (by simpa using ht)).elim
  · obtain ⟨B, C, _, _, hBC⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
      P P.derivative le_rfl le_rfl (Or.inl hd)
    intro hder
    have h := congrArg (Polynomial.eval₂ φ t) hBC
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      ht, hder, zero_mul, zero_add] at h
    exact hres h.symm

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
