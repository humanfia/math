import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.PolynomialDelineability
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Noetherian.Defs

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

noncomputable section

open Polynomial

/-- On a nonempty set with prime vanishing ideal, either the original family
is identically zero, or one polynomial which does not vanish on the whole set
cuts out a locus with a simple-root replacement. All constructions take place
in the fraction field of the coordinate-domain quotient, then lift back. -/
theorem polynomial_replacement_on_prime_vanishing
    {ι : Type} [Fintype ι] (P : Polynomial (MvPolynomial ι ℝ))
    (S : Set (ι → ℝ)) (hS : S.Nonempty)
    (hprime : (MvPolynomial.vanishingIdeal ℝ S).IsPrime) :
    (∀ (x : S) (t : ℝ), Polynomial.eval₂ (MvPolynomial.eval x.val) t P = 0) ∨
    ∃ (Q : Polynomial (MvPolynomial ι ℝ)) (E : MvPolynomial ι ℝ),
      E ∉ MvPolynomial.vanishingIdeal ℝ S ∧
      ∀ x : S, MvPolynomial.eval x.val E ≠ 0 →
        MvPolynomial.eval x.val Q.leadingCoeff ≠ 0 ∧
        (∀ t : ℝ, Polynomial.eval₂ (MvPolynomial.eval x.val) t P = 0 ↔
          Polynomial.eval₂ (MvPolynomial.eval x.val) t Q = 0) ∧
        (∀ t : ℝ, Polynomial.eval₂ (MvPolynomial.eval x.val) t Q = 0 →
          Polynomial.eval₂ (MvPolynomial.eval x.val) t Q.derivative ≠ 0) := by
  classical
  let I := MvPolynomial.vanishingIdeal ℝ S
  let : I.IsPrime := hprime
  let π := Ideal.Quotient.mk I
  let ψ (x : S) : (MvPolynomial ι ℝ ⧸ I) →+* ℝ :=
    Ideal.Quotient.lift I (MvPolynomial.eval x.val) (fun p hp => hp x.val x.property)
  obtain ⟨a, ha⟩ := hS
  let : CharZero (MvPolynomial ι ℝ ⧸ I) := (ψ ⟨a, ha⟩).charZero
  have heval (F : Polynomial (MvPolynomial ι ℝ)) (x : S) (t : ℝ) :
      Polynomial.eval₂ (MvPolynomial.eval x.val) t F =
        Polynomial.eval₂ (ψ x) t (F.map π) := by
    rw [Polynomial.eval₂_map]
    rfl
  by_cases hP : P.map π = 0
  · left
    intro x t
    rw [heval, hP, Polynomial.eval₂_zero]
  · right
    obtain ⟨Qbar, Ebar, hEbar, hsep, hspec⟩ :=
      exists_simple_root_replacement_off_polynomial
        (K := FractionRing (MvPolynomial ι ℝ ⧸ I)) (S := ℝ) (P.map π) hP
    obtain ⟨Q, hQ, hnQ⟩ := Polynomial.exists_natDegree_eq_of_mem_lifts
      (show Qbar ∈ Polynomial.lifts π from Polynomial.map_surjective
        (f := π) Ideal.Quotient.mk_surjective Qbar)
    obtain ⟨E, hE⟩ := Ideal.Quotient.mk_surjective Ebar
    refine ⟨Q, E, ?_, ?_⟩
    · intro hmem
      apply hEbar
      rw [← hE]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    · intro x hx
      have hEx : ψ x Ebar ≠ 0 := by
        rw [← hE]
        exact hx
      obtain ⟨hl, hroot, hs⟩ := hspec (ψ x) hEx
      have hlmap : π Q.leadingCoeff = Qbar.leadingCoeff := by
        calc
          π Q.leadingCoeff = (Q.map π).coeff Q.natDegree :=
            (Polynomial.coeff_map _ _).symm
          _ = Qbar.coeff Qbar.natDegree := by rw [hQ, hnQ]
          _ = Qbar.leadingCoeff := Polynomial.coeff_natDegree
      have hlx : ψ x (π Q.leadingCoeff) ≠ 0 := by rwa [hlmap]
      refine ⟨hlx, ?_, ?_⟩
      · intro t
        rw [heval P, heval Q, hQ]
        exact hroot t
      · intro t ht
        have htbar : Polynomial.eval₂ (ψ x) t Qbar = 0 := by
          rwa [heval Q, hQ] at ht
        have hdmap : Q.derivative.map π = Qbar.derivative := by
          rw [← Polynomial.derivative_map, hQ]
        rw [heval Q.derivative, hdmap]
        exact hs t htbar

end
end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
