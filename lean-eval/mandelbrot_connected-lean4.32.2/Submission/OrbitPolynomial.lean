import Submission.Approximation

open Polynomial

namespace Submission.OrbitPolynomial

open Helpers

/-- The polynomial in the parameter whose value is the `n`th critical
iterate. -/
noncomputable def orbitPolynomial : ℕ → Polynomial ℂ
  | 0 => 0
  | n + 1 => orbitPolynomial n ^ 2 + X

@[simp]
theorem orbitPolynomial_zero : orbitPolynomial 0 = 0 := rfl

@[simp]
theorem orbitPolynomial_succ (n : ℕ) :
    orbitPolynomial (n + 1) = orbitPolynomial n ^ 2 + X := rfl

theorem derivative_orbitPolynomial_succ (n : ℕ) :
    (orbitPolynomial (n + 1)).derivative =
      C 2 * orbitPolynomial n * (orbitPolynomial n).derivative + 1 := by
  rw [orbitPolynomial_succ, derivative_add, derivative_sq, derivative_X]

@[simp]
theorem eval_orbitPolynomial (c : ℂ) : ∀ n : ℕ,
    (orbitPolynomial n).eval c = orbit c n
  | 0 => by simp [orbitPolynomial]
  | n + 1 => by
      simp [orbitPolynomial, eval_orbitPolynomial c n, orbit_succ]

theorem monic_and_natDegree_orbitPolynomial : ∀ n : ℕ,
    (orbitPolynomial (n + 1)).Monic ∧
      (orbitPolynomial (n + 1)).natDegree = 2 ^ n
  | 0 => by simp [orbitPolynomial]
  | n + 1 => by
      rcases monic_and_natDegree_orbitPolynomial n with ⟨hmonic, hdegree⟩
      have hpow_monic : (orbitPolynomial (n + 1) ^ 2).Monic :=
        hmonic.pow 2
      have hpow_degree :
          (orbitPolynomial (n + 1) ^ 2).natDegree = 2 ^ (n + 1) := by
        rw [hmonic.natDegree_pow, hdegree]
        simp [pow_succ, Nat.mul_comm]
      have hdegree_lt :
          (X : Polynomial ℂ).natDegree <
            (orbitPolynomial (n + 1) ^ 2).natDegree := by
        rw [hpow_degree]
        simp
      constructor
      · simpa only [orbitPolynomial_succ] using
          hpow_monic.add_of_left (degree_lt_degree hdegree_lt)
      · rw [orbitPolynomial_succ,
          natDegree_add_eq_left_of_natDegree_lt hdegree_lt, hpow_degree]

theorem monic_orbitPolynomial_succ (n : ℕ) :
    (orbitPolynomial (n + 1)).Monic :=
  (monic_and_natDegree_orbitPolynomial n).1

theorem natDegree_orbitPolynomial_succ (n : ℕ) :
    (orbitPolynomial (n + 1)).natDegree = 2 ^ n :=
  (monic_and_natDegree_orbitPolynomial n).2

theorem mem_mandelbrot_of_eval_orbitPolynomial_succ_eq_zero
    {c : ℂ} {n : ℕ} (hzero : (orbitPolynomial (n + 1)).eval c = 0) :
    c ∈ LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  have hperiod : Function.IsPeriodicPt
      (LeanEval.ComplexAnalysis.MandelbrotProblem.Tc c) (n + 1) 0 := by
    change orbit c (n + 1) = 0
    simpa using hzero
  change ∃ M : ℝ, ∀ m : ℕ, ‖orbit c m‖ ≤ M
  refine ⟨∑ k ∈ Finset.range (n + 1), ‖orbit c k‖, fun m ↦ ?_⟩
  have hnpos : 0 < n + 1 := by omega
  have hmod : m % (n + 1) ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (Nat.mod_lt m hnpos)
  calc
    ‖orbit c m‖ = ‖orbit c (m % (n + 1))‖ := by
      exact congrArg norm (hperiod.iterate_mod_apply m).symm
    _ ≤ ∑ k ∈ Finset.range (n + 1), ‖orbit c k‖ := by
      exact Finset.single_le_sum
        (fun k _ ↦ norm_nonneg (orbit c k)) hmod

theorem escapeSet_eq_polynomial_lemniscate (n : ℕ) :
    Helpers.escapeSet n =
      {c : ℂ | ‖(orbitPolynomial n).eval c‖ ≤ 2} := by
  ext c
  simp [Helpers.escapeSet]

end Submission.OrbitPolynomial
