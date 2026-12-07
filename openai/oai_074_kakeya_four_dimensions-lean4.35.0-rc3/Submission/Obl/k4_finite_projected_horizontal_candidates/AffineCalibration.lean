import Submission.Lib.K4ChartLifting.Normalize

namespace Submission.Obl.k4_finite_projected_horizontal_candidates

open MvPolynomial
open Submission.Lib.K4ChartLifting

noncomputable section

/-- Substitute a base predictor for the hidden coordinate. -/
def calibrationSubst (L : MvPolynomial (Fin 4) ℝ) :
    Fin 4 → MvPolynomial (Fin 4) ℝ := ![X 0, X 1, X 2, L]

/-- The correction is evaluated on the predictor, rather than using its coefficients
as a bound for the new test. -/
def baseCorrection (F L : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 4) ℝ :=
  bind₁ (calibrationSubst L) F

/-- Calibrate an original true test to a finer affine prediction. -/
def calibratedTest (F L : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 4) ℝ :=
  F - baseCorrection F L

theorem baseCorrection_degree (F L : MvPolynomial (Fin 4) ℝ)
    (hL : L.totalDegree ≤ 1) : (baseCorrection F L).totalDegree ≤ F.totalDegree := by
  apply totalDegree_bind₁_le_of_le_one
  intro j
  fin_cases j <;> simp only [calibrationSubst, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.reduceFinMk]
  · exact deg1_X _
  · exact deg1_X _
  · exact deg1_X _
  · exact hL

theorem calibratedTest_degree (F L : MvPolynomial (Fin 4) ℝ)
    (hL : L.totalDegree ≤ 1) : (calibratedTest F L).totalDegree ≤ F.totalDegree :=
  (totalDegree_sub _ _).trans (max_le le_rfl (baseCorrection_degree F L hL))

theorem pderiv_baseCorrection (F L : MvPolynomial (Fin 4) ℝ)
    (hL : pderiv (3 : Fin 4) L = 0) :
    pderiv (3 : Fin 4) (baseCorrection F L) = 0 := by
  rw [baseCorrection, pderiv_bind₁]
  apply Finset.sum_eq_zero
  intro j _
  have hj : pderiv (3 : Fin 4) (calibrationSubst L j) = 0 := by
    fin_cases j <;> simp [calibrationSubst, pderiv_X, hL]
  rw [hj, mul_zero]

theorem pderiv_calibratedTest (F L : MvPolynomial (Fin 4) ℝ)
    (hL : pderiv (3 : Fin 4) L = 0) :
    pderiv (3 : Fin 4) (calibratedTest F L) = pderiv (3 : Fin 4) F := by
  simp only [calibratedTest, map_sub, pderiv_baseCorrection F L hL, sub_zero]

theorem pderiv_pderiv_calibratedTest (F L : MvPolynomial (Fin 4) ℝ)
    (hL : pderiv (3 : Fin 4) L = 0) :
    pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (calibratedTest F L)) =
      pderiv (3 : Fin 4) (pderiv (3 : Fin 4) F) := by
  rw [pderiv_calibratedTest F L hL]

theorem eval_baseCorrection (F L : MvPolynomial (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    eval x (baseCorrection F L) = eval (Function.update x 3 (eval x L)) F := by
  rw [baseCorrection, eval_bind₁']
  have hx : (fun i => eval x (calibrationSubst L i)) =
      Function.update x 3 (eval x L) := by
    funext j
    fin_cases j <;> simp [calibrationSubst]
  rw [hx]

theorem eval_calibratedTest (F L : MvPolynomial (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    eval x (calibratedTest F L) = eval x F - eval (Function.update x 3 (eval x L)) F := by
  simp only [calibratedTest, map_sub, eval_baseCorrection]

/-- Only the correction's coefficient bound is needed; no bound on L appears. -/
theorem coeff_calibratedTest_le (F L : MvPolynomial (Fin 4) ℝ) (M : ℝ)
    (hM : ∀ e, |(baseCorrection F L).coeff e| ≤ M) (e : Fin 4 →₀ ℕ) :
    |(calibratedTest F L).coeff e| ≤ coeffL1 F + M := by
  change |(F - baseCorrection F L).coeff e| ≤ _
  rw [coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (abs_coeff_le_coeffL1 F e) (hM e))

end
end Submission.Obl.k4_finite_projected_horizontal_candidates
