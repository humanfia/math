import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.FractionRootReplacement
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.GlobalOrderedSheets

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

noncomputable section

/-- One nonzero exceptional polynomial suffices for global ordered root
sections on every preconnected subset of its complement. Repeated roots in
the original family are allowed. -/
theorem exists_root_exceptional_polynomial
    {ι : Type} [Fintype ι] (P : Polynomial (MvPolynomial ι ℝ)) (hP : P ≠ 0) :
    ∃ E : MvPolynomial ι ℝ, E ≠ 0 ∧
      ∀ S : Set (ι → ℝ), IsPreconnected S →
        (∀ x ∈ S, MvPolynomial.eval x E ≠ 0) →
        ∃ (n : ℕ) (g : Fin n → C(S, ℝ)),
          (∀ x : S, StrictMono (fun i => g i x)) ∧
          ∀ (x : S) (t : ℝ), Polynomial.eval₂ (MvPolynomial.eval x.val) t P = 0 ↔
            ∃ i, g i x = t := by
  let : CharZero (MvPolynomial ι ℝ) :=
    (MvPolynomial.eval (fun _ : ι => (0 : ℝ))).charZero
  obtain ⟨Q, E, hE, _, hspec⟩ := exists_simple_root_replacement_off_polynomial
    (K := FractionRing (MvPolynomial ι ℝ)) (S := ℝ) P hP
  refine ⟨E, hE, ?_⟩
  intro S hS hSE
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have hlead (x : S) : MvPolynomial.eval x.val Q.leadingCoeff ≠ 0 :=
    (hspec (MvPolynomial.eval x.val) (hSE x.val x.property)).1
  obtain ⟨n, g, hg, hroot⟩ := exists_global_ordered_sheets_of_local
    (fun x : S => {t : ℝ | Polynomial.eval₂ (MvPolynomial.eval x.val) t Q = 0})
    (fun x => exists_ordered_polynomial_root_sheets Q
      (Subtype.val : S → (ι → ℝ)) continuous_subtype_val hlead x
      (hspec (MvPolynomial.eval x.val) (hSE x.val x.property)).2.2)
  refine ⟨n, g, hg, ?_⟩
  intro x t
  exact ((hspec (MvPolynomial.eval x.val) (hSE x.val x.property)).2.1 t).trans
    (hroot x t)

end
end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
