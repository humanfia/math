import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.FiniteProjectionTests

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

noncomputable section

/-- The finite projection tests work after every continuous pullback from a
preconnected parameter space. No separation or countability premise on that
space is required, since root charts are constructed in the coordinate image. -/
theorem exists_finite_polynomial_family_root_tests_pullback
    {ι I : Type} [Fintype ι] [Fintype I]
    (P : I → Polynomial (MvPolynomial ι ℝ)) :
    ∃ H : Finset (MvPolynomial ι ℝ),
      ∀ {B : Type} [TopologicalSpace B] [PreconnectedSpace B]
        (u : B → (ι → ℝ)), Continuous u →
        (∀ p ∈ H, (∀ b, MvPolynomial.eval (u b) p = 0) ∨
          (∀ b, MvPolynomial.eval (u b) p ≠ 0)) →
        ∃ (n : ℕ) (r : Fin n → C(B, ℝ)) (J : I → Set (Fin n)),
          (∀ b, StrictMono (fun j => r j b)) ∧
          ∀ i : I,
            (∀ b (t : ℝ), Polynomial.eval₂ (MvPolynomial.eval (u b)) t (P i) = 0) ∨
            (∀ b (t : ℝ), Polynomial.eval₂ (MvPolynomial.eval (u b)) t (P i) = 0 ↔
              ∃ j ∈ J i, t = r j b) := by
  obtain ⟨H, hH⟩ := exists_finite_polynomial_family_root_tests P
  refine ⟨H, ?_⟩
  intro B _ _ u hu hstatus
  have hconn : IsPreconnected (Set.range u) := isPreconnected_range hu
  have hstatus' (p : MvPolynomial ι ℝ) (hp : p ∈ H) :
      (∀ x ∈ Set.range u, MvPolynomial.eval x p = 0) ∨
      (∀ x ∈ Set.range u, MvPolynomial.eval x p ≠ 0) := by
    rcases hstatus p hp with hz | hn
    · exact Or.inl (by rintro x ⟨b, rfl⟩; exact hz b)
    · exact Or.inr (by rintro x ⟨b, rfl⟩; exact hn b)
  obtain ⟨n, r, J, hr, hzero⟩ := hH (Set.range u) hconn hstatus'
  let A : C(B, Set.range u) := ⟨Set.rangeFactorization u, hu.subtype_mk _⟩
  refine ⟨n, fun j => (r j).comp A, J, fun b => hr (A b), ?_⟩
  intro i
  rcases hzero i with hi | hi
  · exact Or.inl (fun b t => hi (A b) t)
  · exact Or.inr (fun b t => hi (A b) t)

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
