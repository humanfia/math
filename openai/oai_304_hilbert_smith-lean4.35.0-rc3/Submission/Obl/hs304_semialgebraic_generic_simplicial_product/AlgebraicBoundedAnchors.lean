import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.BoundedPolynomialAnchors
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.DerivativePersistence

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set

noncomputable section

namespace BoundedPolynomialAnchors

/-- A single equation for all derivative-root anchors and both sentinels. -/
def annihilator {R : Type*} [CommRing R] (P : Polynomial R) (d : ℕ) (l u : R) :
    Polynomial R :=
  (Polynomial.X - Polynomial.C l) * (Polynomial.X - Polynomial.C u) *
    ∏ j ∈ Finset.range d, Polynomial.derivative^[j] P

theorem annihilator_ne_zero {R : Type*} [CommRing R] [IsDomain R] [IsAddTorsionFree R]
    (P : Polynomial R) (d : ℕ) (hd : P.natDegree = d) (l u : R) :
    annihilator P d l u ≠ 0 := by
  apply mul_ne_zero
  · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero l) (Polynomial.X_sub_C_ne_zero u)
  · apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact iterate_derivative_ne_zero_of_lt P j (by simpa only [hd] using Finset.mem_range.mp hj)

theorem annihilator_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : Polynomial R) (d : ℕ) (l u : R) :
    (annihilator P d l u).map f = annihilator (P.map f) d (f l) (f u) := by
  simp only [annihilator, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_prod, Polynomial.iterate_derivative_map]

theorem eval_annihilator_of_admissible {p : Polynomial ℝ} {d : ℕ} {l u t : ℝ}
    (h : Admissible p d l u t) : (annihilator p d l u).eval t = 0 := by
  simp only [annihilator, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_prod]
  rcases h with hl | hu | ⟨j, hj, hz⟩
  · rw [hl, sub_self, zero_mul, zero_mul]
  · rw [hu, sub_self, mul_zero, zero_mul]
  · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hj) hz, mul_zero]

theorem annihilator_specialization_ne_zero {R S : Type*} [CommRing R]
    [CommRing S] [IsDomain S] [IsAddTorsionFree S]
    (f : R →+* S) (P : Polynomial R) (d : ℕ) (hd : (P.map f).natDegree = d) (l u : R) :
    (annihilator P d l u).map f ≠ 0 := by
  rw [annihilator_map]
  exact annihilator_ne_zero (P.map f) d hd (f l) (f u)

/-- Fixed-degree symbolic polynomial families have globally continuous weak
anchors on a bounded interval, and one explicit nonzero symbolic polynomial
annihilates every anchor. No library triangulation or root-choice premise is
assumed. -/
theorem exists_algebraic_bounded_anchors_nonzero {ι B : Type}
    [TopologicalSpace B] (P : Polynomial (MvPolynomial ι ℝ))
    (A : B → (ι → ℝ)) (hA : Continuous A)
    (hne : ∀ b, P.map (MvPolynomial.eval (A b)) ≠ 0)
    (hd : ∀ b, (P.map (MvPolynomial.eval (A b))).natDegree = P.natDegree)
    (l u : ℝ) (hlu : l ≤ u) :
    ∃ (m : ℕ) (r : Fin (m + 2) → C(B, ℝ)) (Q : Polynomial (MvPolynomial ι ℝ)),
      Q ≠ 0 ∧
      (∀ b, Q.map (MvPolynomial.eval (A b)) ≠ 0) ∧
      (∀ b, Monotone (fun i => r i b)) ∧
      (∀ b, r 0 b = l) ∧ (∀ b, r (Fin.last (m + 1)) b = u) ∧
      (∀ b t, l ≤ t → t ≤ u → Polynomial.eval₂ (MvPolynomial.eval (A b)) t P = 0 →
        ∃ i, r i b = t) ∧
      ∀ b i, Polynomial.eval₂ (MvPolynomial.eval (A b)) (r i b) Q = 0 := by
  let p : B → Polynomial ℝ := fun b => P.map (MvPolynomial.eval (A b))
  have hc (j : ℕ) : Continuous (fun b => (p b).coeff j) := by
    simp only [p, Polynomial.coeff_map]
    exact (P.coeff j).continuous_eval.comp hA
  obtain ⟨a⟩ := exists_data P.natDegree p hne hd hc
    (ContinuousMap.const B l) (ContinuousMap.const B u) (fun _ => hlu)
  let Q := annihilator P P.natDegree (MvPolynomial.C l) (MvPolynomial.C u)
  refine ⟨a.gaps, a.sections, Q, annihilator_ne_zero P P.natDegree rfl _ _,
    ?_, a.monotone, a.first, a.last, ?_, ?_⟩
  · intro b
    exact annihilator_specialization_ne_zero (MvPolynomial.eval (A b)) P P.natDegree
      (hd b) (MvPolynomial.C l) (MvPolynomial.C u)
  · intro b t hlt htu ht
    exact a.covers b t hlt htu (by simpa only [p, Polynomial.eval_map] using ht)
  · intro b i
    have heq : Q.map (MvPolynomial.eval (A b)) = annihilator (p b) P.natDegree l u := by
      simpa only [Q, p, MvPolynomial.eval_C] using
        annihilator_map (MvPolynomial.eval (A b)) P P.natDegree (MvPolynomial.C l) (MvPolynomial.C u)
    have hz : (Q.map (MvPolynomial.eval (A b))).eval (a.sections i b) = 0 := by
      rw [heq]
      exact eval_annihilator_of_admissible (a.admissible b i)
    simpa only [Polynomial.eval_map] using hz

/-- The basic bounded-anchor interface, with nonzero symbolic annihilator. -/
theorem exists_algebraic_bounded_anchors {ι B : Type}
    [TopologicalSpace B] (P : Polynomial (MvPolynomial ι ℝ))
    (A : B → (ι → ℝ)) (hA : Continuous A)
    (hne : ∀ b, P.map (MvPolynomial.eval (A b)) ≠ 0)
    (hd : ∀ b, (P.map (MvPolynomial.eval (A b))).natDegree = P.natDegree)
    (l u : ℝ) (hlu : l ≤ u) :
    ∃ (m : ℕ) (r : Fin (m + 2) → C(B, ℝ)) (Q : Polynomial (MvPolynomial ι ℝ)),
      Q ≠ 0 ∧
      (∀ b, Monotone (fun i => r i b)) ∧
      (∀ b, r 0 b = l) ∧ (∀ b, r (Fin.last (m + 1)) b = u) ∧
      (∀ b t, l ≤ t → t ≤ u → Polynomial.eval₂ (MvPolynomial.eval (A b)) t P = 0 →
        ∃ i, r i b = t) ∧
      ∀ b i, Polynomial.eval₂ (MvPolynomial.eval (A b)) (r i b) Q = 0 := by
  obtain ⟨m, r, Q, hQ, _, hm, hl, hu, hcover, hann⟩ :=
    exists_algebraic_bounded_anchors_nonzero P A hA hne hd l u hlu
  exact ⟨m, r, Q, hQ, hm, hl, hu, hcover, hann⟩

end BoundedPolynomialAnchors

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
