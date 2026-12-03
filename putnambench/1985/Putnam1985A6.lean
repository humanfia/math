import Mathlib

open Set Filter Topology Real Polynomial

private noncomputable abbrev putnam_1985_a6_F : Polynomial ℝ := 3 * X ^ 2 + 7 * X + 2

noncomputable abbrev putnam_1985_a6_solution : Polynomial ℝ := 6 * X ^ 2 + 5 * X + 1
-- 6 * X ^ 2 + 5 * X + 1

private lemma putnam_1985_a6_gamma_eq_coeff_mul_mirror (p : Polynomial ℝ) :
    (∑ k ∈ Finset.range (p.natDegree + 1), coeff p k ^ 2) =
      (p * p.mirror).coeff (p.natDegree + p.natTrailingDegree) := by
  rw [Polynomial.coeff_mul_mirror]
  rw [p.sum_eq_of_subset (fun _ a => a ^ 2) (fun _ => by norm_num)
    (by
      intro n hn
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp n hn)))]

private lemma putnam_1985_a6_mirror_pow_real (p : Polynomial ℝ) (n : ℕ) :
    (p ^ n).mirror = p.mirror ^ n := by
  induction n with
  | zero =>
      simpa using (Polynomial.mirror_C (R := ℝ) (1 : ℝ))
  | succ n ih =>
      rw [pow_succ, Polynomial.mirror_mul_of_domain, ih, pow_succ]

private lemma putnam_1985_a6_f_ne_zero : putnam_1985_a6_F ≠ 0 := by
  intro h
  have hc : putnam_1985_a6_F.coeff 0 = 2 := by
    norm_num [putnam_1985_a6_F]
  rw [h] at hc
  norm_num at hc

private lemma putnam_1985_a6_g_ne_zero : putnam_1985_a6_solution ≠ 0 := by
  intro h
  have hc : putnam_1985_a6_solution.coeff 0 = 1 := by
    norm_num [putnam_1985_a6_solution]
  rw [h] at hc
  norm_num at hc

private lemma putnam_1985_a6_f_natDegree :
    putnam_1985_a6_F.natDegree = 2 := by
  dsimp [putnam_1985_a6_F]
  compute_degree!

private lemma putnam_1985_a6_g_natDegree :
    putnam_1985_a6_solution.natDegree = 2 := by
  dsimp [putnam_1985_a6_solution]
  compute_degree!

private lemma putnam_1985_a6_f_natTrailing :
    putnam_1985_a6_F.natTrailingDegree = 0 := by
  rw [Polynomial.natTrailingDegree_eq_zero]
  right
  norm_num [putnam_1985_a6_F]

private lemma putnam_1985_a6_g_natTrailing :
    putnam_1985_a6_solution.natTrailingDegree = 0 := by
  rw [Polynomial.natTrailingDegree_eq_zero]
  right
  norm_num [putnam_1985_a6_solution]

private lemma putnam_1985_a6_pow_midDegree
    (p : Polynomial ℝ) (hp : p ≠ 0) (hdeg : p.natDegree = 2)
    (htrail : p.natTrailingDegree = 0) (n : ℕ) :
    (p ^ n).natDegree + (p ^ n).natTrailingDegree = 2 * n := by
  rw [Polynomial.natDegree_pow, hdeg]
  have ht : (p ^ n).natTrailingDegree = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, Polynomial.natTrailingDegree_mul]
        · rw [ih, htrail]
        · exact pow_ne_zero _ hp
        · exact hp
  rw [ht]
  ring

private lemma putnam_1985_a6_f_mirror :
    putnam_1985_a6_F.mirror =
      (2 * X ^ 2 + 7 * X + 3 : Polynomial ℝ) := by
  rw [Polynomial.ext_iff_natDegree_le (n := 2)]
  · intro k hk
    interval_cases k <;>
      norm_num [Polynomial.coeff_mirror, putnam_1985_a6_f_natDegree,
        putnam_1985_a6_f_natTrailing, revAt, putnam_1985_a6_F, Polynomial.coeff_X]
  · rw [Polynomial.mirror_natDegree, putnam_1985_a6_f_natDegree]
  · compute_degree!

private lemma putnam_1985_a6_g_mirror :
    putnam_1985_a6_solution.mirror =
      (X ^ 2 + 5 * X + 6 : Polynomial ℝ) := by
  rw [Polynomial.ext_iff_natDegree_le (n := 2)]
  · intro k hk
    interval_cases k <;>
      norm_num [Polynomial.coeff_mirror, putnam_1985_a6_g_natDegree,
        putnam_1985_a6_g_natTrailing, revAt, putnam_1985_a6_solution,
        Polynomial.coeff_X, Polynomial.coeff_one]
  · rw [Polynomial.mirror_natDegree, putnam_1985_a6_g_natDegree]
  · compute_degree!

private lemma putnam_1985_a6_autocorr_base :
    putnam_1985_a6_F * putnam_1985_a6_F.mirror =
      putnam_1985_a6_solution * putnam_1985_a6_solution.mirror := by
  rw [putnam_1985_a6_f_mirror, putnam_1985_a6_g_mirror]
  dsimp [putnam_1985_a6_F, putnam_1985_a6_solution]
  ring

private lemma putnam_1985_a6_autocorr_pow (n : ℕ) :
    putnam_1985_a6_F ^ n * (putnam_1985_a6_F ^ n).mirror =
      putnam_1985_a6_solution ^ n * (putnam_1985_a6_solution ^ n).mirror := by
  rw [putnam_1985_a6_mirror_pow_real, putnam_1985_a6_mirror_pow_real]
  calc
    putnam_1985_a6_F ^ n * putnam_1985_a6_F.mirror ^ n =
        (putnam_1985_a6_F * putnam_1985_a6_F.mirror) ^ n := by
          rw [mul_pow]
    _ = (putnam_1985_a6_solution * putnam_1985_a6_solution.mirror) ^ n := by
          rw [putnam_1985_a6_autocorr_base]
    _ = putnam_1985_a6_solution ^ n * putnam_1985_a6_solution.mirror ^ n := by
          rw [mul_pow]
/--
If $p(x)= a_0 + a_1 x + \cdots + a_m x^m$ is a polynomial with real coefficients $a_i$, then set
\[
\Gamma(p(x)) = a_0^2 + a_1^2 + \cdots + a_m^2.
\]
Let $F(x) = 3x^2+7x+2$. Find, with proof, a polynomial $g(x)$ with real coefficients such that
\begin{enumerate}
\item[(i)] $g(0)=1$, and
\item[(ii)] $\Gamma(f(x)^n) = \Gamma(g(x)^n)$
\end{enumerate}
for every integer $n \geq 1$.
-/
theorem putnam_1985_a6
  (Γ : Polynomial ℝ → ℝ)
  (f : Polynomial ℝ)
  (hΓ : Γ = fun p ↦ ∑ k ∈ Finset.range (p.natDegree + 1), coeff p k ^ 2)
  (hf : f = 3 * X ^ 2 + 7 * X + 2) :
  let g := putnam_1985_a6_solution;
  g.eval 0 = 1 ∧ ∀ n : ℕ, n ≥ 1 → Γ (f ^ n) = Γ (g ^ n) :=
by
  subst Γ
  subst f
  dsimp [putnam_1985_a6_solution]
  constructor
  · norm_num
  · intro n _hn
    rw [putnam_1985_a6_gamma_eq_coeff_mul_mirror,
      putnam_1985_a6_gamma_eq_coeff_mul_mirror]
    rw [putnam_1985_a6_pow_midDegree putnam_1985_a6_F putnam_1985_a6_f_ne_zero
        putnam_1985_a6_f_natDegree putnam_1985_a6_f_natTrailing n,
      putnam_1985_a6_pow_midDegree putnam_1985_a6_solution putnam_1985_a6_g_ne_zero
        putnam_1985_a6_g_natDegree putnam_1985_a6_g_natTrailing n]
    exact congrArg (fun p : Polynomial ℝ => p.coeff (2 * n))
      (putnam_1985_a6_autocorr_pow n)
