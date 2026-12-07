import Mathlib

open scoped BigOperators

namespace Submission.Helpers

open Polynomial

/-- A discrete antiderivative over `ℚ`, normalized term by term in the
Bernoulli basis. -/
noncomputable def discreteAntiderivative (p : ℚ[X]) : ℚ[X] :=
  p.sum fun n a => C (a / (n + 1 : ℚ)) * Polynomial.bernoulli (n + 1)

@[simp]
lemma discreteAntiderivative_zero :
    discreteAntiderivative 0 = 0 := by
  simp [discreteAntiderivative]

lemma discreteAntiderivative_add (p q : ℚ[X]) :
    discreteAntiderivative (p + q) =
      discreteAntiderivative p + discreteAntiderivative q := by
  simp only [discreteAntiderivative]
  apply Polynomial.sum_add_index
  · intro n
    simp only [zero_div, map_zero, zero_mul]
  · intro n a b
    simp only [add_div, map_add, add_mul]

lemma discreteAntiderivative_monomial (n : ℕ) (a : ℚ) :
    discreteAntiderivative (Polynomial.monomial n a) =
      C (a / (n + 1 : ℚ)) * Polynomial.bernoulli (n + 1) := by
  simp [discreteAntiderivative]

lemma discreteAntiderivative_eval_add_one_sub
    (p : ℚ[X]) (x : ℚ) :
    (discreteAntiderivative p).eval (x + 1) -
        (discreteAntiderivative p).eval x =
      p.eval x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [discreteAntiderivative_add]
      simp only [eval_add]
      linear_combination hp + hq
  | monomial n a =>
      rw [discreteAntiderivative_monomial]
      simp only [eval_mul, eval_C]
      rw [show x + 1 = 1 + x by ring,
        Polynomial.bernoulli_eval_one_add]
      push_cast
      simp only [eval_monomial]
      field_simp
      ring

lemma discreteAntiderivative_eval_int_succ_sub
    (p : ℚ[X]) (x : ℤ) :
    (discreteAntiderivative p).eval ((x + 1 : ℤ) : ℚ) -
        (discreteAntiderivative p).eval (x : ℚ) =
      p.eval (x : ℚ) := by
  simpa only [Int.cast_add, Int.cast_one] using
    discreteAntiderivative_eval_add_one_sub p (x : ℚ)

lemma bernoulli_natDegree_le (n : ℕ) :
    (Polynomial.bernoulli n).natDegree ≤ n := by
  rw [Polynomial.bernoulli]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.sub_le n i)

lemma discreteAntiderivative_natDegree_le (p : ℚ[X]) :
    (discreteAntiderivative p).natDegree ≤ p.natDegree + 1 := by
  rw [discreteAntiderivative, Polynomial.sum_def]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro n hn
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (bernoulli_natDegree_le (n + 1)).trans
    (Nat.add_le_add_right (Polynomial.le_natDegree_of_mem_supp n hn) 1)

/-- The coefficient-parametric version of `discreteAntiderivative`.  This is
the form needed when all variables but one of a multivariate polynomial are
regarded as coefficients. -/
noncomputable def discreteAntiderivativeAlg
    (R : Type*) [CommRing R] [Algebra ℚ R] (p : R[X]) : R[X] :=
  p.sum fun n a =>
    C (((n + 1 : ℚ)⁻¹) • a) *
      (Polynomial.bernoulli (n + 1)).map (algebraMap ℚ R)

@[simp]
lemma discreteAntiderivativeAlg_zero
    (R : Type*) [CommRing R] [Algebra ℚ R] :
    discreteAntiderivativeAlg R 0 = 0 := by
  simp [discreteAntiderivativeAlg]

lemma discreteAntiderivativeAlg_add
    (R : Type*) [CommRing R] [Algebra ℚ R] (p q : R[X]) :
    discreteAntiderivativeAlg R (p + q) =
      discreteAntiderivativeAlg R p + discreteAntiderivativeAlg R q := by
  simp only [discreteAntiderivativeAlg]
  apply Polynomial.sum_add_index
  · intro n
    simp
  · intro n a b
    simp only [smul_add, map_add, add_mul]

lemma discreteAntiderivativeAlg_monomial
    (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) (a : R) :
    discreteAntiderivativeAlg R (Polynomial.monomial n a) =
      C (((n + 1 : ℚ)⁻¹) • a) *
        (Polynomial.bernoulli (n + 1)).map (algebraMap ℚ R) := by
  simp [discreteAntiderivativeAlg]

lemma map_bernoulli_eval_add_one_sub
    (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    ((Polynomial.bernoulli n).map (algebraMap ℚ R)).eval (x + 1) -
        ((Polynomial.bernoulli n).map (algebraMap ℚ R)).eval x =
      (n : ℚ) • x ^ (n - 1) := by
  have h := congrArg (Polynomial.map (algebraMap ℚ R))
    (Polynomial.bernoulli_comp_one_add_X n)
  have heval := congrArg (Polynomial.eval x) h
  have heval' :
      ((Polynomial.bernoulli n).map (algebraMap ℚ R)).eval (1 + x) =
        ((Polynomial.bernoulli n).map (algebraMap ℚ R)).eval x +
          (n : R) * x ^ (n - 1) := by
    simpa [Polynomial.map_comp, nsmul_eq_mul] using heval
  rw [show x + 1 = 1 + x by ac_rfl]
  rw [Algebra.smul_def]
  norm_num only [map_natCast]
  linear_combination heval'

lemma discreteAntiderivativeAlg_eval_add_one_sub
    (R : Type*) [CommRing R] [Algebra ℚ R] (p : R[X]) (x : R) :
    (discreteAntiderivativeAlg R p).eval (x + 1) -
        (discreteAntiderivativeAlg R p).eval x =
      p.eval x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [discreteAntiderivativeAlg_add]
      simp only [eval_add]
      linear_combination hp + hq
  | monomial n a =>
      rw [discreteAntiderivativeAlg_monomial]
      simp only [eval_mul, eval_C, eval_monomial]
      rw [← mul_sub, map_bernoulli_eval_add_one_sub]
      rw [smul_mul_smul_comm]
      have hn : (n + 1 : ℚ) ≠ 0 := by positivity
      norm_num only [Nat.cast_add, Nat.cast_one]
      rw [inv_mul_cancel₀ hn, one_smul]
      rw [show n + 1 - 1 = n by omega]

lemma map_bernoulli_natDegree_le
    (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    ((Polynomial.bernoulli n).map (algebraMap ℚ R)).natDegree ≤ n :=
  Polynomial.natDegree_map_le.trans (bernoulli_natDegree_le n)

lemma discreteAntiderivativeAlg_natDegree_le
    (R : Type*) [CommRing R] [Algebra ℚ R] (p : R[X]) :
    (discreteAntiderivativeAlg R p).natDegree ≤ p.natDegree + 1 := by
  rw [discreteAntiderivativeAlg, Polynomial.sum_def]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro n hn
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (map_bernoulli_natDegree_le R (n + 1)).trans
    (Nat.add_le_add_right (Polynomial.le_natDegree_of_mem_supp n hn) 1)

end Submission.Helpers
