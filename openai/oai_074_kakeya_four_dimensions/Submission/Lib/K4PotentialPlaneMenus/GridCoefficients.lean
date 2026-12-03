/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/GridCoefficients.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.SeparatedInterpolation

namespace Submission.Lib.K4PotentialPlaneMenus.GridCoefficients

open MvPolynomial
open scoped BigOperators

noncomputable section

def liftPolynomial (k : Fin 2) (p : Polynomial ℝ) : MvPolynomial (Fin 2) ℝ :=
  Polynomial.eval₂ MvPolynomial.C (X k) p

lemma eval_liftPolynomial (k : Fin 2) (p : Polynomial ℝ) (z : Fin 2 → ℝ) :
    eval z (liftPolynomial k p) = p.eval (z k) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simpa only [liftPolynomial, Polynomial.eval₂_add, map_add,
      Polynomial.eval_add] using congrArg₂ (· + ·) hp hr
  | monomial n a => simp [liftPolynomial, Polynomial.eval₂_monomial]

def gridBasis (q : ℕ) (v : Fin (q + 1) → ℝ) (i j : Fin (q + 1)) :
    MvPolynomial (Fin 2) ℝ :=
  liftPolynomial 0 (Lagrange.basis Finset.univ v i) *
    liftPolynomial 1 (Lagrange.basis Finset.univ v j)

lemma eval_gridBasis (q : ℕ) (v : Fin (q + 1) → ℝ) (i j : Fin (q + 1))
    (z : Fin 2 → ℝ) :
    eval z (gridBasis q v i j) =
      (Lagrange.basis Finset.univ v i).eval (z 0) *
        (Lagrange.basis Finset.univ v j).eval (z 1) := by
  simp only [gridBasis, map_mul, eval_liftPolynomial]

private lemma polynomial_interpolation (q : ℕ) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ q) (v : Fin (q + 1) → ℝ) (hv : Function.Injective v) (x : ℝ) :
    p.eval x = ∑ i, p.eval (v i) * (Lagrange.basis Finset.univ v i).eval x := by
  have hdegree : p.degree < ((Finset.univ : Finset (Fin (q + 1))).card : WithBot ℕ) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    apply Polynomial.degree_le_natDegree.trans_lt
    exact_mod_cast (show p.natDegree < q + 1 by omega)
  have hh := congrArg (fun r : Polynomial ℝ => r.eval x)
    (Lagrange.eq_interpolate hv.injOn hdegree)
  simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C] using hh

private lemma vertical_eval (P : MvPolynomial (Fin 2) ℝ) (s y : ℝ) :
    (lineRestrR P ![s, 0] ![0, 1]).eval y = eval ![s, y] P := by
  rw [eval_lineRestrR]
  apply congrArg (fun x : Fin 2 → ℝ => eval x P)
  funext i
  fin_cases i <;> simp

private lemma horizontal_eval (P : MvPolynomial (Fin 2) ℝ) (s y : ℝ) :
    (lineRestrR P ![0, y] ![1, 0]).eval s = eval ![s, y] P := by
  rw [eval_lineRestrR]
  apply congrArg (fun x : Fin 2 → ℝ => eval x P)
  funext i
  fin_cases i <;> simp

/-- The tensor grid reconstructs every bounded-degree plane polynomial.
All basis coefficients are fixed by the degree and the grid, independently
of the polynomial or any source geometry. -/
theorem bivariate_interpolation (q : ℕ) (P : MvPolynomial (Fin 2) ℝ)
    (hP : P.totalDegree ≤ q) (v : Fin (q + 1) → ℝ) (hv : Function.Injective v) :
    P = ∑ i, ∑ j, C (eval ![v i, v j] P) * gridBasis q v i j := by
  have hformula (x y : ℝ) : eval ![x, y] P =
      ∑ i, ∑ j, eval ![v i, v j] P *
        ((Lagrange.basis Finset.univ v i).eval x *
          (Lagrange.basis Finset.univ v j).eval y) := by
    have hY := polynomial_interpolation q (lineRestrR P ![x, 0] ![0, 1])
      ((natDegree_lineRestrR_le _ _ _).trans hP) v hv y
    simp only [vertical_eval] at hY
    have hX (j : Fin (q + 1)) : eval ![x, v j] P =
        ∑ i, eval ![v i, v j] P * (Lagrange.basis Finset.univ v i).eval x := by
      simpa only [horizontal_eval] using polynomial_interpolation q
        (lineRestrR P ![0, v j] ![1, 0]) ((natDegree_lineRestrR_le _ _ _).trans hP) v hv x
    rw [hY]
    simp_rw [hX, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  apply MvPolynomial.funext
  intro z
  have hz : z = ![z 0, z 1] := by funext i; fin_cases i <;> simp
  rw [hz]
  simpa only [map_sum, map_mul, eval_C, eval_gridBasis,
    Matrix.cons_val_zero, Matrix.cons_val_one] using hformula (z 0) (z 1)

/-- Each plane coefficient is a fixed linear combination of grid values.
This makes coefficient-based trajectory predicates actual finite polynomial
sign conditions, without quantifying over polynomial coefficients. -/
theorem coefficient_from_grid (q : ℕ) (P : MvPolynomial (Fin 2) ℝ)
    (hP : P.totalDegree ≤ q) (v : Fin (q + 1) → ℝ) (hv : Function.Injective v)
    (m : Fin 2 →₀ ℕ) :
    P.coeff m = ∑ i, ∑ j, eval ![v i, v j] P * (gridBasis q v i j).coeff m := by
  have hh := congrArg (fun Q : MvPolynomial (Fin 2) ℝ => Q.coeff m)
    (bivariate_interpolation q P hP v hv)
  simpa only [coeff_sum, coeff_C_mul] using hh

end

end Submission.Lib.K4PotentialPlaneMenus.GridCoefficients
