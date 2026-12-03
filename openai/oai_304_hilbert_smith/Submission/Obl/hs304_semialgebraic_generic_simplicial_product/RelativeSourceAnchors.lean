import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RelativeVerticalPolynomials
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.AlgebraicBoundedAnchors
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RelativeFamilyNormalization

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

noncomputable section

/-- A normalized sign test with literal lower-source and parameter variables. -/
def normalizedVerticalSourceTest {κ : Type} {n : ℕ}
    (q : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ))
    (p : MvPolynomial (Fin (n + 1) ⊕ κ) ℝ) :
    Polynomial (MvPolynomial (Fin n ⊕ κ) ℝ) :=
  verticalPolynomialOfSource (normalizedSourceTest q p)

theorem normalizedVerticalSourceTest_eval {κ : Type} {n : ℕ}
    (q : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ))
    (p : MvPolynomial (Fin (n + 1) ⊕ κ) ℝ)
    (x : Fin n → ℝ) (v : κ → ℝ) (t : ℝ) :
    Polynomial.eval₂ (MvPolynomial.eval (Sum.elim x v)) t (normalizedVerticalSourceTest q p) =
      MvPolynomial.eval (Sum.elim (sourceNormalizationHomeomorph q (Fin.cons t x)) v) p :=
  (verticalPolynomialOfSource_eval _ x v t).trans (normalizedSourceTest_eval q p v _)

/-- Relative source normalization yields one globally continuous weak root
stack over all lower source coordinates, with fixed outer cuts and one
symbolic annihilator nonzero at every relative parameter point. -/
theorem exists_relative_normalized_source_anchors
    {B κ : Type} [TopologicalSpace B] {n : ℕ}
    (q : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ))
    (a : MvPolynomial κ ℝ) (u : B → (κ → ℝ)) (hu : Continuous u)
    (hlead : (MvPolynomial.finSuccEquiv (MvPolynomial κ ℝ) n
      (NoetherShears.equivalence q q)).leadingCoeff = MvPolynomial.C a)
    (ha : ∀ b, MvPolynomial.eval (u b) a ≠ 0)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ (k : ℕ) (r : Fin (k + 2) → C(B × (Fin n → ℝ), ℝ))
      (Q : Polynomial (MvPolynomial (Fin n ⊕ κ) ℝ)),
      Q ≠ 0 ∧
      (∀ z : B × (Fin n → ℝ), Q.map (MvPolynomial.eval (Sum.elim z.2 (u z.1))) ≠ 0) ∧
      (∀ z, Monotone (fun i => r i z)) ∧
      (∀ z, r 0 z = -M) ∧ (∀ z, r (Fin.last (k + 1)) z = M) ∧
      (∀ (z : B × (Fin n → ℝ)) t, -M ≤ t → t ≤ M →
        MvPolynomial.eval₂ (MvPolynomial.eval (u z.1)) (Fin.cons t z.2)
          (NoetherShears.equivalence q q) = 0 → ∃ i, r i z = t) ∧
      ∀ (z : B × (Fin n → ℝ)) i,
        Polynomial.eval₂ (MvPolynomial.eval (Sum.elim z.2 (u z.1))) (r i z) Q = 0 := by
  let A : B × (Fin n → ℝ) → ((Fin n ⊕ κ) → ℝ) := fun z => Sum.elim z.2 (u z.1)
  have hA : Continuous A := continuous_source_parameter_coordinates u hu
  have hspec (z : B × (Fin n → ℝ)) :
      ((normalizedVerticalPolynomial q).map (MvPolynomial.eval (A z))).natDegree =
        (normalizedVerticalPolynomial q).natDegree ∧
      (normalizedVerticalPolynomial q).map (MvPolynomial.eval (A z)) ≠ 0 :=
    normalizedVerticalPolynomial_fixed_degree q a u hlead ha z.1 z.2
  obtain ⟨k, r, Q, hQ, hQspec, hr, hfirst, hlast, hcover, hann⟩ :=
    BoundedPolynomialAnchors.exists_algebraic_bounded_anchors_nonzero
      (normalizedVerticalPolynomial q) A hA (fun z => (hspec z).2)
      (fun z => (hspec z).1) (-M) M (by linarith)
  refine ⟨k, r, Q, hQ, hQspec, hr, hfirst, hlast, ?_, hann⟩
  intro z t hlt htu ht
  apply hcover z t hlt htu
  change Polynomial.eval₂ (MvPolynomial.eval (Sum.elim z.2 (u z.1))) t
    (normalizedVerticalPolynomial q) = 0
  rw [normalizedVerticalPolynomial, verticalPolynomialOfSource_eval]
  exact ht

/-- The common normalized product controls every active sign test. -/
theorem anchor_cover_of_normalized_product
    {B κ I A : Type} [TopologicalSpace B] {n : ℕ}
    (q : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ))
    (u : B → (κ → ℝ))
    (P : I → MvPolynomial (Fin (n + 1) ⊕ κ) ℝ) (s : Finset I)
    (hprod : ∀ (b : B) (x : Fin (n + 1) → ℝ),
      MvPolynomial.eval₂ (MvPolynomial.eval (u b)) x (NoetherShears.equivalence q q) =
        ∏ i ∈ s, MvPolynomial.eval₂ (MvPolynomial.eval (u b)) x (normalizedSourceTest q (P i)))
    (r : A → (B × (Fin n → ℝ)) → ℝ) (M : ℝ)
    (hcover : ∀ (z : B × (Fin n → ℝ)) t, -M ≤ t → t ≤ M →
      MvPolynomial.eval₂ (MvPolynomial.eval (u z.1)) (Fin.cons t z.2)
        (NoetherShears.equivalence q q) = 0 → ∃ a, r a z = t) :
    ∀ i ∈ s, ∀ (z : B × (Fin n → ℝ)) t, -M ≤ t → t ≤ M →
      Polynomial.eval₂ (MvPolynomial.eval (Sum.elim z.2 (u z.1))) t
        (normalizedVerticalSourceTest q (P i)) = 0 → ∃ a, r a z = t := by
  intro i hi z t hlt htu ht
  apply hcover z t hlt htu
  rw [hprod]
  apply Finset.prod_eq_zero hi
  simpa only [normalizedVerticalSourceTest, verticalPolynomialOfSource_eval] using ht

/-- Every normalized sign test is identically zero, or all its zeros between
the two sentinel cuts occur in the common anchor stack. -/
theorem normalized_tests_bounded_zero_incidence
    {B κ I : Type} [TopologicalSpace B] {n k : ℕ}
    (q : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ))
    (u : B → (κ → ℝ))
    (P : I → MvPolynomial (Fin (n + 1) ⊕ κ) ℝ) (s : Finset I)
    (hinactive : ∀ i, i ∉ s → ∀ (b : B) (x : Fin (n + 1) → ℝ),
      MvPolynomial.eval₂ (MvPolynomial.eval (u b)) x (normalizedSourceTest q (P i)) = 0)
    (hprod : ∀ (b : B) (x : Fin (n + 1) → ℝ),
      MvPolynomial.eval₂ (MvPolynomial.eval (u b)) x (NoetherShears.equivalence q q) =
        ∏ i ∈ s, MvPolynomial.eval₂ (MvPolynomial.eval (u b)) x (normalizedSourceTest q (P i)))
    (r : Fin (k + 2) → C(B × (Fin n → ℝ), ℝ)) (M : ℝ)
    (hfirst : ∀ z, r 0 z = -M) (hlast : ∀ z, r (Fin.last (k + 1)) z = M)
    (hcover : ∀ (z : B × (Fin n → ℝ)) t, -M ≤ t → t ≤ M →
      MvPolynomial.eval₂ (MvPolynomial.eval (u z.1)) (Fin.cons t z.2)
        (NoetherShears.equivalence q q) = 0 → ∃ a, r a z = t) :
    ∀ (z : B × (Fin n → ℝ)) i,
      (∀ t, Polynomial.eval₂ (MvPolynomial.eval (Sum.elim z.2 (u z.1))) t
        (normalizedVerticalSourceTest q (P i)) = 0) ∨
      (∀ t, r 0 z ≤ t → t ≤ r (Fin.last (k + 1)) z →
        Polynomial.eval₂ (MvPolynomial.eval (Sum.elim z.2 (u z.1))) t
          (normalizedVerticalSourceTest q (P i)) = 0 → ∃ j, t = r j z) := by
  classical
  intro z i
  by_cases hi : i ∈ s
  · right
    intro t hlt htu ht
    obtain ⟨j, hj⟩ := anchor_cover_of_normalized_product q u P s hprod
      (fun j z => r j z) M hcover i hi z t
      (by rwa [← hfirst z]) (by rwa [← hlast z]) ht
    exact ⟨j, hj.symm⟩
  · left
    intro t
    rw [normalizedVerticalSourceTest, verticalPolynomialOfSource_eval]
    exact hinactive i hi z.1 (Fin.cons t z.2)

end
end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
