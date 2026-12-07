/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/TopDegreeJets.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.AllOrderCoefficientRecovery

namespace Submission.Lib.K4PotentialPlaneMenus.TopDegreeJets

open MvPolynomial Set
open Submission.Lib.K4ChartLifting
open Submission.Lib.K4CubicTests
open scoped BigOperators

noncomputable section

theorem pderiv_degree_drop {n d : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hP : P.totalDegree ≤ d + 1) (i : Fin n) : (pderiv i P).totalDegree ≤ d := by
  classical
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro m hm
  have hc : P.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro hz
    have hne := mem_support_iff.mp hm
    rw [coeff_pderiv, hz, zero_mul] at hne
    exact hne rfl
  have hd := (le_totalDegree (mem_support_iff.mpr hc)).trans hP
  have he : (m + Finsupp.single i 1).degree = m.degree + 1 := by simp
  change (m + Finsupp.single i 1).degree ≤ d + 1 at hd
  rw [he] at hd
  change m.degree ≤ d
  omega

theorem directional_degree_drop {n d : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hP : P.totalDegree ≤ d + 1) (v : Fin n → ℝ) :
    (polynomialDirectionalDerivative v P).totalDegree ≤ d := by
  unfold polynomialDirectionalDerivative
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by
    simpa only [totalDegree_C, zero_add] using pderiv_degree_drop P hP i)

theorem iterated_directional_degree {n : ℕ} (v : Fin n → ℝ) (k d : ℕ)
    (P : MvPolynomial (Fin n) ℝ) (hP : P.totalDegree ≤ k + d) :
    (((polynomialDirectionalDerivative v)^[k]) P).totalDegree ≤ d := by
  induction k generalizing P with
  | zero => simpa using hP
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    apply directional_degree_drop P
    omega

private theorem derivative_eval_zero (p : Polynomial ℝ) (k : ℕ) :
    ((Polynomial.derivative^[k]) p).eval 0 = p.coeff k * (k.factorial : ℝ) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  ring

/-- The top row coefficient is independent of the base point. This is
the actual coefficient of the affine row, not an assumed tensor identity. -/
theorem row_top_coefficient {n k : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hP : P.totalDegree ≤ k) (x y v : Fin n → ℝ) :
    (lineRestrR P x v).coeff k = (lineRestrR P y v).coeff k := by
  let Q := ((polynomialDirectionalDerivative v)^[k]) P
  have hdeg : Q.totalDegree = 0 := Nat.eq_zero_of_le_zero
    (iterated_directional_degree v k 0 P (by simpa using hP))
  have hQ := totalDegree_eq_zero_iff_eq_C.mp hdeg
  have he (z : Fin n → ℝ) :
      (lineRestrR P z v).coeff k * (k.factorial : ℝ) = eval z Q := by
    have hh := PotentialThirdJets.iteratedDeriv_eval_affine P z v k 0
    have hfun : (fun s => eval (fun i => z i + s * v i) P) =
        (fun s => (lineRestrR P z v).eval s) := by
      funext s
      exact (eval_lineRestrR P z v s).symm
    rw [hfun, Submission.Lib.K4PotentialPlaneMenus.iteratedDeriv_polynomial_eval] at hh
    dsimp only at hh
    rw [derivative_eval_zero] at hh
    simpa only [zero_mul, add_zero] using hh
  have hh : (lineRestrR P x v).coeff k * (k.factorial : ℝ) =
      (lineRestrR P y v).coeff k * (k.factorial : ℝ) := by
    rw [he x, he y, hQ, eval_C, eval_C]
  exact mul_right_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k) hh

/-- The highest allowed homogeneous jet is the SAME global polynomial
on every base point. This will provide a global finite plane decoder. -/
theorem top_jet_eq {n k : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hP : P.totalDegree ≤ k) (x : Fin n → ℝ) :
    AllOrderJets.jet P x k = homogeneousComponent k P := by
  apply MvPolynomial.funext
  intro v
  rw [AllOrderJets.eval_jet, ← PencilQuadraticNorming.radial_row_coefficient]
  exact row_top_coefficient P hP x 0 v

end

end Submission.Lib.K4PotentialPlaneMenus.TopDegreeJets
