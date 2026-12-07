import Submission.PolynomialRepresentation

namespace Submission.Helpers

open Polynomial

lemma mv_eval_polynomial_eval
    {σ : Type*} (v : σ → ℚ)
    (p : Polynomial (MvPolynomial σ ℚ))
    (q : MvPolynomial σ ℚ) :
    MvPolynomial.eval v (p.eval q) =
      (p.map (MvPolynomial.eval v)).eval (MvPolynomial.eval v q) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [eval_add, MvPolynomial.eval_add, Polynomial.map_add, hp, hq]
  | monomial n a =>
      simp only [eval_monomial, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
        map_monomial]

/-- Sum a polynomial in its distinguished `none` variable over an oriented
integer interval whose endpoints are themselves polynomials in the remaining
variables. -/
noncomputable def mvExtendedSum
    {σ : Type*} (p : MvPolynomial (Option σ) ℚ)
    (a b : MvPolynomial σ ℚ) : MvPolynomial σ ℚ :=
  let F := discreteAntiderivativeAlg (MvPolynomial σ ℚ)
    (MvPolynomial.optionEquivLeft ℚ σ p)
  F.eval (b + 1) - F.eval a

lemma mvExtendedSum_eval
    {σ : Type*} (p : MvPolynomial (Option σ) ℚ)
    (a b : MvPolynomial σ ℚ) (v : σ → ℚ)
    (ai bi : ℤ) (f : ℤ → ℤ)
    (ha : MvPolynomial.eval v a = (ai : ℚ))
    (hb : MvPolynomial.eval v b = (bi : ℚ))
    (hp : ∀ x : ℤ,
      MvPolynomial.eval (fun o => Option.elim o (x : ℚ) v) p = (f x : ℚ)) :
    MvPolynomial.eval v (mvExtendedSum p a b) =
      (extendedSum ai bi f : ℚ) := by
  let P := MvPolynomial.optionEquivLeft ℚ σ p
  let F := discreteAntiderivativeAlg (MvPolynomial σ ℚ) P
  let G : ℤ → ℚ := fun x =>
    (F.map (MvPolynomial.eval v)).eval (x : ℚ)
  have hstep (x : ℤ) : G (x + 1) - G x = (f x : ℚ) := by
    have hdiff :=
      discreteAntiderivativeAlg_eval_add_one_sub
        (MvPolynomial σ ℚ) P (MvPolynomial.C (x : ℚ))
    have heval := congrArg (MvPolynomial.eval v) hdiff
    simp only [MvPolynomial.eval_sub] at heval
    rw [mv_eval_polynomial_eval, mv_eval_polynomial_eval,
      mv_eval_polynomial_eval] at heval
    simp only [MvPolynomial.eval_C, map_add, map_one] at heval
    have hp' := MvPolynomial.optionEquivLeft_elim_eval ℚ σ v (x : ℚ) p
    change
      MvPolynomial.eval (fun o => Option.elim o (x : ℚ) v) p =
        (P.map (MvPolynomial.eval v)).eval (x : ℚ) at hp'
    rw [← hp', hp x] at heval
    change
      (F.map (MvPolynomial.eval v)).eval ((x : ℚ) + 1) -
          (F.map (MvPolynomial.eval v)).eval (x : ℚ) =
        (f x : ℚ) at heval
    simpa only [G, Int.cast_add, Int.cast_one] using heval
  have hsum := extendedSum_eq_of_forward_difference G f hstep ai bi
  rw [hsum]
  simp only [mvExtendedSum, F, P, MvPolynomial.eval_sub,
    mv_eval_polynomial_eval, MvPolynomial.eval_add, map_one, ha, hb, G,
    Int.cast_add, Int.cast_one]

end Submission.Helpers
