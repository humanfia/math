import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RelativeSourceSupport
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.NoetherShears

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

noncomputable section

/-- A source polynomial over any continuously parameterized base is either
identically zero, or admits a triangular normalization with a leading scalar
nonzero throughout a smaller nonempty open. Trimming coefficients which
vanish on that open retains the literal specialized source polynomial. -/
theorem exists_open_relative_source_normalization
    {B : Type*} {κ : Type} [TopologicalSpace B] (n : ℕ)
    (p : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ))
    (u : B → (κ → ℝ)) (hu : Continuous u)
    (V : TopologicalSpace.Opens B) (hV : (V : Set B).Nonempty) :
    ∃ W : TopologicalSpace.Opens B, W ≤ V ∧ (W : Set B).Nonempty ∧
      ((∀ w : W, MvPolynomial.map (MvPolynomial.eval (u w.val)) p = 0) ∨
      ∃ (q : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ)) (a : MvPolynomial κ ℝ),
        q ≠ 0 ∧
        (∀ w : W, MvPolynomial.map (MvPolynomial.eval (u w.val)) q =
          MvPolynomial.map (MvPolynomial.eval (u w.val)) p) ∧
        (∀ w : W, MvPolynomial.eval (u w.val) a ≠ 0) ∧
        (MvPolynomial.finSuccEquiv (MvPolynomial κ ℝ) n
          (NoetherShears.equivalence q q)).leadingCoeff = MvPolynomial.C a ∧
        ∀ (w : W) (x : Fin (n + 1) → ℝ),
          MvPolynomial.eval₂ (MvPolynomial.eval (u w.val)) x (NoetherShears.equivalence q q) =
            MvPolynomial.eval₂ (MvPolynomial.eval (u w.val))
              (fun i => if i = 0 then x 0 else
                x i + x 0 ^ ((2 + q.totalDegree) ^ i.val)) p) := by
  obtain ⟨W, hWV, hW, q, hqp, hcoeff⟩ :=
    exists_open_source_support_nonvanishing p u hu V hV
  refine ⟨W, hWV, hW, ?_⟩
  by_cases hq : q = 0
  · left
    intro w
    rw [← hqp w, hq, map_zero]
  · right
    obtain ⟨v, hv, hlead⟩ := NoetherShears.exists_coefficient_leadingCoeff q hq
    refine ⟨q, q.coeff v, hq, hqp, (fun w => hcoeff w v hv), hlead, ?_⟩
    intro w x
    rw [NoetherShears.eval₂_equivalence]
    rw [MvPolynomial.eval₂_eq_eval_map, MvPolynomial.eval₂_eq_eval_map, hqp w]

/-- The normalized source polynomial is nonzero of one fixed vertical
degree for all parameters and every remaining source coordinate. -/
theorem relative_source_specialization_fixed_degree
    {B : Type*} {κ : Type} [TopologicalSpace B] (n : ℕ)
    (q : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ))
    (a : MvPolynomial κ ℝ) (u : B → (κ → ℝ))
    (hlead : (MvPolynomial.finSuccEquiv (MvPolynomial κ ℝ) n
      (NoetherShears.equivalence q q)).leadingCoeff = MvPolynomial.C a)
    (ha : ∀ b : B, MvPolynomial.eval (u b) a ≠ 0) :
    ∀ (b : B) (x : Fin n → ℝ),
      let Q := MvPolynomial.finSuccEquiv (MvPolynomial κ ℝ) n
        (NoetherShears.equivalence q q)
      (Q.map (MvPolynomial.eval₂Hom (MvPolynomial.eval (u b)) x)).natDegree = Q.natDegree ∧
        Q.map (MvPolynomial.eval₂Hom (MvPolynomial.eval (u b)) x) ≠ 0 := by
  intro b x
  dsimp only
  have hl : (MvPolynomial.eval₂Hom (MvPolynomial.eval (u b)) x)
      (MvPolynomial.finSuccEquiv (MvPolynomial κ ℝ) n
        (NoetherShears.equivalence q q)).leadingCoeff ≠ 0 := by
    simpa only [hlead, MvPolynomial.eval₂Hom_C] using ha b
  refine ⟨Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hl, ?_⟩
  intro hz
  have hc := congrArg (fun P : Polynomial ℝ => P.coeff
    (MvPolynomial.finSuccEquiv (MvPolynomial κ ℝ) n
      (NoetherShears.equivalence q q)).natDegree) hz
  exact hl (by simpa only [Polynomial.coeff_map, Polynomial.coeff_natDegree,
    Polynomial.coeff_zero] using hc)

end
end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
