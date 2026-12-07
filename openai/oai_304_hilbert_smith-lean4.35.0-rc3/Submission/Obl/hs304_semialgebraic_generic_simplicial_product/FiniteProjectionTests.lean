import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.NoetherianRootTests
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RootIncidence

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

noncomputable section

open scoped BigOperators

/-- Finitely many projection-polynomial zero tests delineate a whole finite
family. On every preconnected test stratum, its nonzero members use fixed
subsets of one ordered continuous root list. Products of all subfamilies allow
identically zero members to be omitted without any additional shrinking. -/
theorem exists_finite_polynomial_family_root_tests
    {ι I : Type} [Fintype ι] [Fintype I]
    (P : I → Polynomial (MvPolynomial ι ℝ)) :
    ∃ H : Finset (MvPolynomial ι ℝ),
      ∀ T : Set (ι → ℝ), IsPreconnected T →
        (∀ p ∈ H, (∀ x ∈ T, MvPolynomial.eval x p = 0) ∨
          (∀ x ∈ T, MvPolynomial.eval x p ≠ 0)) →
        ∃ (n : ℕ) (r : Fin n → C(T, ℝ)) (J : I → Set (Fin n)),
          (∀ x : T, StrictMono (fun j => r j x)) ∧
          ∀ i : I,
            (∀ (x : T) (t : ℝ), Polynomial.eval₂ (MvPolynomial.eval x.val) t (P i) = 0) ∨
            (∀ (x : T) (t : ℝ), Polynomial.eval₂ (MvPolynomial.eval x.val) t (P i) = 0 ↔
              ∃ j ∈ J i, t = r j x) := by
  classical
  have htests (s : Finset I) :=
    exists_finite_polynomial_root_tests (∏ i ∈ s, P i)
  choose H hH using htests
  refine ⟨Finset.univ.biUnion H, ?_⟩
  intro T hT hstatus
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp hT
  have hstatusS (s : Finset I) (p : MvPolynomial ι ℝ) (hp : p ∈ H s) :=
    hstatus p (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hp⟩)
  have hsingle (i : I) : PolynomialDelineableOn (P i) T := by
    simpa only [Finset.prod_singleton] using hH {i} T hT (hstatusS {i})
  let Z (i : I) : Prop :=
    ∀ (x : T) (t : ℝ), Polynomial.eval₂ (MvPolynomial.eval x.val) t (P i) = 0
  let s : Finset I := Finset.univ.filter (fun i => ¬ Z i)
  have hactive (i : I) (hi : i ∈ s) :
      ∃ (m : ℕ) (g : Fin m → C(T, ℝ)),
        (∀ x : T, StrictMono (fun j => g j x)) ∧
        ∀ (x : T) (t : ℝ), Polynomial.eval₂ (MvPolynomial.eval x.val) t (P i) = 0 ↔
          ∃ j, g j x = t :=
    (hsingle i).resolve_left (Finset.mem_filter.mp hi).2
  have hinactive (i : I) (hi : i ∉ s) : Z i := by
    by_contra hz
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
  by_cases hne : T.Nonempty
  · obtain ⟨a, ha⟩ := hne
    let a₀ : T := ⟨a, ha⟩
    have hprodne (x : T) :
        (Polynomial.map (MvPolynomial.eval x.val) (∏ i ∈ s, P i)) ≠ 0 := by
      rw [Polynomial.map_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi hzero
      obtain ⟨m, g, _, hg⟩ := hactive i hi
      obtain ⟨t, ht⟩ := (Set.finite_range (fun j => g j x)).exists_notMem
      apply ht
      apply (hg x t).mp
      rw [← Polynomial.eval_map, hzero, Polynomial.eval_zero]
    have hproduct : PolynomialDelineableOn (∏ i ∈ s, P i) T := hH s T hT (hstatusS s)
    rcases hproduct with hzero | ⟨n, r, hr, hroot⟩
    · apply False.elim
      apply hprodne a₀
      apply Polynomial.funext
      intro t
      simpa only [Polynomial.eval_map, Polynomial.eval_zero] using hzero a₀ t
    · have hJ (i : I) : ∃ J : Set (Fin n),
          Z i ∨ ∀ (x : T) (t : ℝ), Polynomial.eval₂ (MvPolynomial.eval x.val) t (P i) = 0 ↔
            ∃ j ∈ J, t = r j x := by
        by_cases hi : i ∈ s
        · obtain ⟨m, g, _, hg⟩ := hactive i hi
          have hsub (x : T) (t : ℝ)
              (ht : Polynomial.eval₂ (MvPolynomial.eval x.val) t (P i) = 0) :
              ∃ j, r j x = t := by
            apply (hroot x t).mp
            change (Polynomial.eval₂RingHom (MvPolynomial.eval x.val) t)
              (∏ j ∈ s, P j) = 0
            rw [map_prod]
            exact Finset.prod_eq_zero hi ht
          have hlocal (x : T) : ∃ U : TopologicalSpace.Opens T, x ∈ U ∧
              ∃ (k : ℕ) (g' : Fin k → C(U, ℝ)),
                ∀ (u : U) (t : ℝ), Polynomial.eval₂ (MvPolynomial.eval u.val.val) t (P i) = 0 ↔
                  ∃ j, g' j u = t := by
            refine ⟨⊤, trivial, m, fun j =>
              ⟨fun u => g j u.val, (g j).continuous.comp continuous_subtype_val⟩, ?_⟩
            intro u t
            exact hg u.val t
          obtain ⟨J, hJ⟩ := exists_constant_root_incidence n r
            (fun x => (hr x).injective)
            (fun x : T => {t : ℝ | Polynomial.eval₂ (MvPolynomial.eval x.val) t (P i) = 0})
            hsub hlocal a₀
          exact ⟨J, Or.inr hJ⟩
        · exact ⟨∅, Or.inl (hinactive i hi)⟩
      choose J hJ using hJ
      exact ⟨n, r, J, hr, hJ⟩
  · refine ⟨0, Fin.elim0, fun _ => ∅, ?_, ?_⟩
    · intro x
      exact (hne ⟨x.val, x.property⟩).elim
    · intro i
      exact Or.inl (fun x _ => (hne ⟨x.val, x.property⟩).elim)

end
end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
