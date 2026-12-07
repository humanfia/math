import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.Level
import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.Basis
import Submission.Lib.K4CubicTests.PolynomialTaylor
import Submission.Lib.K4HiddenQuadratic

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open MvPolynomial Matrix
open Submission.Lib.K4CubicTests
noncomputable section

/-- The actual homogeneous matrix of a four-variable quadratic, in the
native coordinate order. The final coordinate is the homogenizing one. -/
def homogeneousMatrix (P : MvPolynomial (Fin 4) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => Fin.lastCases
    (Fin.lastCases (eval (fun _ => 0) P)
      (fun j => eval (fun _ => 0) (pderiv j P) / 2) j)
    (fun i => Fin.lastCases (eval (fun _ => 0) (pderiv i P) / 2)
      (fun j => eval (fun _ => 0) (pderiv i (pderiv j P)) / 2) j) i

private theorem mixed_second_comm (P : MvPolynomial (Fin 4) ℝ) (i j : Fin 4) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  ext m
  by_cases hi : i=j
  · subst j; rfl
  · simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply,
      if_neg hi, if_neg (Ne.symm hi), add_zero]
    have he : m + Finsupp.single i 1 + Finsupp.single j 1 =
        m + Finsupp.single j 1 + Finsupp.single i 1 := by abel
    rw [he]
    ring

theorem homogeneousMatrix_symm (P : MvPolynomial (Fin 4) ℝ) :
    (homogeneousMatrix P).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j <;> rfl
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rfl
    · simp only [homogeneousMatrix, Fin.lastCases_castSucc]
      rw [mixed_second_comm]

private theorem mixed_third_zero (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (i j k : Fin 4) : pderiv i (pderiv j (pderiv k P)) = 0 := by
  have h1 := Submission.Lib.K4HiddenQuadratic.totalDegree_pderiv_le_pred P k
  have h2 := Submission.Lib.K4HiddenQuadratic.totalDegree_pderiv_le_pred (pderiv k P) j
  have h0 : (pderiv j (pderiv k P)).totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0, pderiv_C]

/-- Exact degree-two Taylor expansion, obtained from the accepted general
polynomial Taylor bound with its actual vanishing third derivatives. -/
theorem quadratic_eval_expansion (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (x : Fin 4 → ℝ) :
    eval x P = eval (fun _ => 0) P +
      (∑ i, eval (fun _ => 0) (pderiv i P) * x i) +
      (1/2:ℝ) * ∑ i, ∑ j, eval (fun _ => 0) (pderiv i (pderiv j P)) * x i * x j := by
  have h := polynomial_quadratic_taylor_error_le P (fun _ => 0) x 0 le_rfl (by
    intro t _
    rw [eval_polynomialDirectionalDerivative_cube]
    simp [mixed_third_zero P hP])
  have heq := sub_eq_zero.mp (abs_nonpos_iff.mp h)
  simpa only [zero_add, polynomialQuadraticTaylor, map_add, map_sum, map_mul,
    eval_C, eval_X] using heq

@[simp] theorem affinePoint_castSucc (x : Fin 4 → ℝ) (i : Fin 4) :
    affinePoint x i.castSucc = x i := by fin_cases i <;> rfl

@[simp] theorem affinePoint_last (x : Fin 4 → ℝ) : affinePoint x (Fin.last 4) = 1 := rfl

/-- Evaluation of the native polynomial is exactly evaluation of its
homogeneous matrix on the actual affine point. -/
theorem homogeneousMatrix_eval (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (x : Fin 4 → ℝ) :
    (homogeneousMatrix P).toBilin' (affinePoint x) (affinePoint x) = eval x P := by
  rw [quadratic_eval_expansion P hP x, Matrix.toBilin'_apply]
  simp only [Fin.sum_univ_castSucc, affinePoint_castSucc, affinePoint_last,
    homogeneousMatrix, Fin.lastCases_castSucc, Fin.lastCases_last, one_mul, mul_one,
    Finset.sum_add_distrib]
  ring

/-- At each original intercept the SAME quadratic residual has this
homogeneous level matrix. -/
theorem homogeneousMatrix_level_eval (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (c : ℝ) (x : Fin 4 → ℝ) :
    (levelMatrix (homogeneousMatrix P) c).toBilin' (affinePoint x) (affinePoint x) =
      eval x P - c := by
  rw [bilinear_levelMatrix, homogeneousMatrix_eval P hP]
  change eval x P - c*1*1 = eval x P - c
  ring

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
