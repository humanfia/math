import Mathlib

open Set

abbrev putnam_2013_b2_solution : ℝ := 3
-- 3

private lemma putnam_2013_b2_cos_two_pi_div_three :
    Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma putnam_2013_b2_cos_four_pi_div_three :
    Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  have h : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_three]

private lemma putnam_2013_b2_cos_three_sum_not_dvd (n : ℕ) (hn : ¬ 3 ∣ n) :
    1 + Real.cos (2 * Real.pi * (n : ℝ) * (1 / 3 : ℝ)) +
      Real.cos (2 * Real.pi * (n : ℝ) * (2 / 3 : ℝ)) = 0 := by
  have hmod_ne : n % 3 ≠ 0 := by
    intro h0
    exact hn ((Nat.dvd_iff_mod_eq_zero).2 h0)
  have hmod_lt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  have hmod_cases : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod_cases with hmod | hmod
  · let q := n / 3
    have hnq : n = 3 * q + 1 := by omega
    have hnqR : (n : ℝ) = 3 * (q : ℝ) + 1 := by exact_mod_cast hnq
    have h1 :
        2 * Real.pi * (n : ℝ) * (1 / 3 : ℝ) =
          2 * Real.pi / 3 + q * (2 * Real.pi) := by
      rw [hnqR]
      ring
    have h2 :
        2 * Real.pi * (n : ℝ) * (2 / 3 : ℝ) =
          4 * Real.pi / 3 + ((2 * q : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hnqR]
      norm_num
      ring
    rw [h1, h2, Real.cos_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi,
      putnam_2013_b2_cos_two_pi_div_three, putnam_2013_b2_cos_four_pi_div_three]
    ring
  · let q := n / 3
    have hnq : n = 3 * q + 2 := by omega
    have hnqR : (n : ℝ) = 3 * (q : ℝ) + 2 := by exact_mod_cast hnq
    have h1 :
        2 * Real.pi * (n : ℝ) * (1 / 3 : ℝ) =
          4 * Real.pi / 3 + q * (2 * Real.pi) := by
      rw [hnqR]
      ring
    have h2 :
        2 * Real.pi * (n : ℝ) * (2 / 3 : ℝ) =
          2 * Real.pi / 3 + ((2 * q + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hnqR]
      norm_num
      ring
    rw [h1, h2, Real.cos_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi,
      putnam_2013_b2_cos_two_pi_div_three, putnam_2013_b2_cos_four_pi_div_three]
    ring

private lemma putnam_2013_b2_average_eq_three (N : ℕ) (a : List ℝ)
    (ha_zero : ∀ n : Fin (N + 1), 3 ∣ (n : ℕ) → a[n]! = 0) :
    (1 + ∑ n ∈ Finset.Icc 1 N, a[n]! * Real.cos (2 * Real.pi * (n : ℝ) * (0 : ℝ))) +
      (1 + ∑ n ∈ Finset.Icc 1 N,
        a[n]! * Real.cos (2 * Real.pi * (n : ℝ) * (1 / 3 : ℝ))) +
      (1 + ∑ n ∈ Finset.Icc 1 N,
        a[n]! * Real.cos (2 * Real.pi * (n : ℝ) * (2 / 3 : ℝ))) = 3 := by
  have hsum_terms :
      ∑ n ∈ Finset.Icc 1 N,
        (a[n]! * Real.cos (2 * Real.pi * (n : ℝ) * (0 : ℝ)) +
          a[n]! * Real.cos (2 * Real.pi * (n : ℝ) * (1 / 3 : ℝ)) +
          a[n]! * Real.cos (2 * Real.pi * (n : ℝ) * (2 / 3 : ℝ))) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro n hnmem
    by_cases hdvd : 3 ∣ n
    · have hnle : n ≤ N := (Finset.mem_Icc.mp hnmem).2
      have hnlt : n < N + 1 := Nat.lt_succ_of_le hnle
      have hcoef : a[n]! = 0 := ha_zero ⟨n, hnlt⟩ hdvd
      rw [hcoef]
      ring
    · have hcos := putnam_2013_b2_cos_three_sum_not_dvd n hdvd
      have hcos0 : Real.cos (2 * Real.pi * (n : ℝ) * (0 : ℝ)) = 1 := by simp
      calc
        a[n]! * Real.cos (2 * Real.pi * (n : ℝ) * (0 : ℝ)) +
            a[n]! * Real.cos (2 * Real.pi * (n : ℝ) * (1 / 3 : ℝ)) +
            a[n]! * Real.cos (2 * Real.pi * (n : ℝ) * (2 / 3 : ℝ))
            = a[n]! * (1 + Real.cos (2 * Real.pi * (n : ℝ) * (1 / 3 : ℝ)) +
                Real.cos (2 * Real.pi * (n : ℝ) * (2 / 3 : ℝ))) := by
                rw [hcos0]
                ring
        _ = 0 := by rw [hcos]; ring
  have hsplit :
      (∑ n ∈ Finset.Icc 1 N, a[n]! * Real.cos (2 * Real.pi * (n : ℝ) * (0 : ℝ))) +
        (∑ n ∈ Finset.Icc 1 N,
          a[n]! * Real.cos (2 * Real.pi * (n : ℝ) * (1 / 3 : ℝ))) +
        (∑ n ∈ Finset.Icc 1 N,
          a[n]! * Real.cos (2 * Real.pi * (n : ℝ) * (2 / 3 : ℝ))) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact hsum_terms
  linarith

/--
Let $C = \bigcup_{N=1}^\infty C_N$, where $C_N$ denotes the set of those `cosine polynomials' of the form
\[
f(x) = 1 + \sum_{n=1}^N a_n \cos(2 \pi n x)
\]
for which:
\begin{enumerate}
\item[(i)]
$f(x) \geq 0$ for all real $x$, and
\item[(ii)]
$a_n = 0$ whenever $n$ is a multiple of $3$.
\end{enumerate}
Determine the maximum value of $f(0)$ as $f$ ranges through $C$, and
prove that this maximum is attained.
-/
theorem putnam_2013_b2
  (CN : ℕ → Set (ℝ → ℝ))
  (hCN : ∀ N : ℕ, CN N =
    {f : ℝ → ℝ |
      (∀ x : ℝ, f x ≥ 0) ∧
      ∃ a : List ℝ, a.length = N + 1 ∧ (∀ n : Fin (N + 1), 3 ∣ (n : ℕ) → a[n]! = 0) ∧
      ∀ x : ℝ, f x = 1 + ∑ n ∈ Finset.Icc 1 N, a[(n : ℕ)]! * Real.cos (2*Real.pi*n*x)}) :
  IsGreatest {f 0 | f ∈ ⋃ N ∈ Ici 1, CN N} putnam_2013_b2_solution :=
by
  constructor
  · let f : ℝ → ℝ := fun x =>
      1 + (4 / 3 : ℝ) * Real.cos (2 * Real.pi * (1 : ℝ) * x) +
        (2 / 3 : ℝ) * Real.cos (2 * Real.pi * (2 : ℝ) * x)
    have hfCN : f ∈ CN 2 := by
      rw [hCN 2]
      refine ⟨?_, ?_⟩
      · intro x
        have hsq : f x = (1 + 2 * Real.cos (2 * Real.pi * x)) ^ 2 / 3 := by
          dsimp [f]
          have harg2 : 2 * Real.pi * (2 : ℝ) * x = 2 * (2 * Real.pi * x) := by ring
          rw [harg2, Real.cos_two_mul]
          ring_nf
        rw [hsq]
        exact div_nonneg (sq_nonneg _) (by norm_num)
      · refine ⟨[0, (4 / 3 : ℝ), (2 / 3 : ℝ)], by norm_num, ?_, ?_⟩
        · intro n hdiv
          fin_cases n <;> simp_all
        · intro x
          dsimp [f]
          norm_num [Finset.sum_Icc_succ_top]
          ring
    have hfunion : f ∈ ⋃ N ∈ Ici 1, CN N := by
      simp only [Set.mem_iUnion, Set.mem_Ici]
      exact ⟨2, by norm_num, hfCN⟩
    exact ⟨f, hfunion, by dsimp [f, putnam_2013_b2_solution]; norm_num⟩
  · intro y hy
    rcases hy with ⟨f, hfUnion, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_Ici] at hfUnion
    rcases hfUnion with ⟨N, _hNge, hfCN⟩
    rw [hCN N] at hfCN
    rcases hfCN with ⟨hf_nonneg, a, _ha_len, ha_zero, hf_eq⟩
    have h0 := hf_eq 0
    have h1 := hf_eq (1 / 3 : ℝ)
    have h2 := hf_eq (2 / 3 : ℝ)
    have havg := putnam_2013_b2_average_eq_three N a ha_zero
    rw [← h0, ← h1, ← h2] at havg
    have hnonneg1 : 0 ≤ f (1 / 3 : ℝ) := hf_nonneg _
    have hnonneg2 : 0 ≤ f (2 / 3 : ℝ) := hf_nonneg _
    dsimp [putnam_2013_b2_solution]
    linarith
