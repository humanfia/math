import Mathlib

open Polynomial

abbrev putnam_1968_a5_solution : ℝ := 8
-- 8

private noncomputable abbrev putnam_1968_a5_extremal : ℝ[X] :=
  Polynomial.C (8 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (-8 : ℝ) * Polynomial.X + Polynomial.C 1

private lemma putnam_1968_a5_derivative_identity (P : ℝ[X]) (hdeg : P.degree = 2) :
    (derivative P).eval 0 = -3 * P.eval 0 + 4 * P.eval (1 / 2 : ℝ) - P.eval 1 := by
  have hn_eq : P.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hn : P.natDegree < 3 := by omega
  have hder : (derivative P).eval 0 = P.coeff 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero (derivative P), Polynomial.coeff_derivative]
    norm_num
  rw [hder, Polynomial.eval_eq_sum_range' hn (0 : ℝ),
    Polynomial.eval_eq_sum_range' hn (1 / 2 : ℝ), Polynomial.eval_eq_sum_range' hn (1 : ℝ)]
  norm_num [Finset.sum_range_succ]
  ring

private lemma putnam_1968_a5_upper_bound (P : ℝ[X]) (hdeg : P.degree = 2)
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.eval x| ≤ 1) :
    |(derivative P).eval 0| ≤ 8 := by
  have h0 : |P.eval 0| ≤ 1 := hbound 0 (by norm_num [Set.mem_Icc])
  have hhalf : |P.eval (1 / 2 : ℝ)| ≤ 1 :=
    hbound (1 / 2 : ℝ) (by norm_num [Set.mem_Icc])
  have h1 : |P.eval 1| ≤ 1 := hbound 1 (by norm_num [Set.mem_Icc])
  calc
    |(derivative P).eval 0|
        = |(-3 * P.eval 0) + 4 * P.eval (1 / 2 : ℝ) + (-P.eval 1)| := by
          rw [putnam_1968_a5_derivative_identity P hdeg]
          ring_nf
    _ ≤ |-3 * P.eval 0| + |4 * P.eval (1 / 2 : ℝ)| + |-P.eval 1| := by
      exact abs_add_three (-3 * P.eval 0) (4 * P.eval (1 / 2 : ℝ)) (-P.eval 1)
    _ = 3 * |P.eval 0| + 4 * |P.eval (1 / 2 : ℝ)| + |P.eval 1| := by
      simp [abs_mul]
    _ ≤ 8 := by
      nlinarith [h0, hhalf, h1, abs_nonneg (P.eval 0), abs_nonneg (P.eval (1 / 2 : ℝ)),
        abs_nonneg (P.eval 1)]

private lemma putnam_1968_a5_extremal_degree : putnam_1968_a5_extremal.degree = 2 := by
  unfold putnam_1968_a5_extremal
  simpa using Polynomial.degree_quadratic (a := (8 : ℝ)) (b := (-8 : ℝ)) (c := (1 : ℝ))
    (by norm_num)

private lemma putnam_1968_a5_extremal_eval (x : ℝ) :
    putnam_1968_a5_extremal.eval x = 8 * x ^ 2 - 8 * x + 1 := by
  unfold putnam_1968_a5_extremal
  simp
  ring

private lemma putnam_1968_a5_extremal_bound (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |putnam_1968_a5_extremal.eval x| ≤ 1 := by
  rw [putnam_1968_a5_extremal_eval]
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (2 * x - 1)]
  · nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

private lemma putnam_1968_a5_extremal_derivative :
    |(derivative putnam_1968_a5_extremal).eval 0| = 8 := by
  unfold putnam_1968_a5_extremal
  norm_num [Polynomial.derivative_add, Polynomial.derivative_C_mul_X_sq,
    Polynomial.derivative_C_mul_X, Polynomial.derivative_C]

/--
Let $V$ be the set of all quadratic polynomials with real coefficients such that $|P(x)| \le 1$ for all $x \in [0, 1]$. Find the supremum of $|P'(0)|$ across all $P \in V$.
-/
theorem putnam_1968_a5
(V : Set ℝ[X])
(V_def : V = {P : ℝ[X] | P.degree = 2 ∧ ∀ x ∈ Set.Icc 0 1, |P.eval x| ≤ 1})
: sSup {|(derivative P).eval 0| | P ∈ V} = putnam_1968_a5_solution :=
by
  rw [putnam_1968_a5_solution]
  refine IsGreatest.csSup_eq ?_
  constructor
  · refine ⟨putnam_1968_a5_extremal, ?_, putnam_1968_a5_extremal_derivative⟩
    rw [V_def]
    exact ⟨putnam_1968_a5_extremal_degree, putnam_1968_a5_extremal_bound⟩
  · intro y hy
    rcases hy with ⟨P, hP, rfl⟩
    rw [V_def] at hP
    exact putnam_1968_a5_upper_bound P hP.1 hP.2
