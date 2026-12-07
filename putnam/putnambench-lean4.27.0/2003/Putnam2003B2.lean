import Mathlib

open MvPolynomial Set

private def putnam_2003_b2_avg (k j : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℚ) * (1 / (j + i : ℚ))) / (2 : ℚ)^k

private lemma putnam_2003_b2_avg_zero (j : ℕ) :
    putnam_2003_b2_avg 0 j = 1 / (j : ℚ) := by
  simp [putnam_2003_b2_avg]

private lemma putnam_2003_b2_avg_rec (k j : ℕ) :
    putnam_2003_b2_avg (k + 1) j =
      (putnam_2003_b2_avg k j + putnam_2003_b2_avg k (j + 1)) / 2 := by
  unfold putnam_2003_b2_avg
  have hsum := Finset.sum_choose_succ_mul (R := ℚ)
    (f := fun i _ => (1 / (j + i : ℚ))) k
  rw [hsum]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [pow_succ]
  field_simp
  ring_nf

private lemma putnam_2003_b2_sum_choose_inv_succ (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℚ) * (1 / (i + 1 : ℚ))) =
      (((2 : ℚ) ^ (m + 1) - 1) / (m + 1 : ℚ)) := by
  have hterm : ∀ i,
      (Nat.choose m i : ℚ) * (1 / (i + 1 : ℚ)) =
        (Nat.choose (m + 1) (i + 1) : ℚ) / (m + 1 : ℚ) := by
    intro i
    have hnat := Nat.add_one_mul_choose_eq m i
    have hc :
        (((m + 1) * Nat.choose m i : ℕ) : ℚ) =
          ((Nat.choose (m + 1) (i + 1) * (i + 1) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul] at hc
    norm_num [Nat.cast_add, Nat.cast_one] at hc
    have hm : (m + 1 : ℚ) ≠ 0 := by positivity
    have hi : (i + 1 : ℚ) ≠ 0 := by positivity
    field_simp [hm, hi]
    nlinarith [hc]
  simp_rw [hterm]
  rw [← Finset.sum_div]
  have hshift :
      (∑ i ∈ Finset.range (m + 1), (Nat.choose (m + 1) (i + 1) : ℚ)) =
        (∑ i ∈ Finset.range (m + 2), (Nat.choose (m + 1) i : ℚ)) - 1 := by
    have hfull := Finset.sum_range_add
      (f := fun i => (Nat.choose (m + 1) i : ℚ)) 1 (m + 1)
    simp at hfull
    rw [show m + 2 = 1 + (m + 1) by omega]
    rw [hfull]
    abel_nf
  rw [hshift]
  have hchoose_nat := Nat.sum_range_choose (m + 1)
  have hchoose :
      (∑ i ∈ Finset.range (m + 2), (Nat.choose (m + 1) i : ℚ)) = (2 : ℚ) ^ (m + 1) := by
    simpa [show m + 2 = (m + 1) + 1 by omega] using congrArg (fun x : ℕ => (x : ℚ)) hchoose_nat
  rw [hchoose]

private lemma putnam_2003_b2_avg_final_lt (n : ℕ) (hn : n > 0) :
    putnam_2003_b2_avg (n - 1) 1 < 2 / (n : ℚ) := by
  have hsum := putnam_2003_b2_sum_choose_inv_succ (n - 1)
  have hn1 : n - 1 + 1 = n := by omega
  have hncast : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
    have hcast : (((n - 1) + 1 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast hn1
    norm_num at hcast
    exact hcast
  have hnum :
      (∑ i ∈ Finset.range (n - 1 + 1),
        (Nat.choose (n - 1) i : ℚ) * (1 / ((1 : ℚ) + i))) =
        (((2 : ℚ) ^ n - 1) / (n : ℚ)) := by
    simpa [hn1, hncast, Nat.cast_add, Nat.cast_one, add_comm] using hsum
  have havg :
      putnam_2003_b2_avg (n - 1) 1 =
        (((2 : ℚ) ^ n - 1) / (n : ℚ)) / (2 : ℚ) ^ (n - 1) := by
    unfold putnam_2003_b2_avg
    norm_num
    simpa [one_div] using hnum
  rw [havg]
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hpowpos : (0 : ℚ) < (2 : ℚ) ^ (n - 1) := by positivity
  have hpow_succ : (2 : ℚ) ^ n = (2 : ℚ) ^ (n - 1) * 2 := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]
  have hnne : (n : ℚ) ≠ 0 := ne_of_gt hnq
  have hpne : (2 : ℚ) ^ (n - 1) ≠ 0 := ne_of_gt hpowpos
  field_simp [hnne, hpne]
  rw [hpow_succ]
  linarith

-- uses (ℕ → ℕ → ℚ) instead of (Fin n → Icc 1 n → ℚ)
/--
Let $n$ be a positive integer. Starting with the sequence $$1, \frac{1}{2}, \frac{1}{3}, \dots, \frac{1}{n},$$ form a new sequence of $n-1$ entries $$\frac{3}{4}, \frac{5}{12}, \dots, \frac{2n-1}{2n(n-1)}$$ by taking the averages of two consecutive entries in the first sequence. Repeat the averaging of neighbors on the second sequence to obtain a third sequence of $n-2$ entries, and continue until the final sequence produced consists of a single number $x_n$. Show that $x_n < 2/n$.
-/
theorem putnam_2003_b2
  (n : ℕ)
  (hn : n > 0)
  (seq : ℕ → ℕ → ℚ)
  (hinit : ∀ j ∈ Icc 1 n, seq 0 j = 1 / j)
  (havg : ∀ᵉ (k ∈ Icc 1 (n - 1)) (j ∈ Icc 1 (n - k)),
    seq k j = (seq (k - 1) j + seq (k - 1) (j + 1)) / 2) :
  (seq (n - 1) 1 < 2 / n) :=
by
  have hseq : ∀ k, k ≤ n - 1 → ∀ j ∈ Icc 1 (n - k),
      seq k j = putnam_2003_b2_avg k j := by
    intro k
    induction k with
    | zero =>
        intro _ j hj
        have hjinit : j ∈ Icc 1 n := by
          simpa using hj
        rw [hinit j hjinit]
        exact (putnam_2003_b2_avg_zero j).symm
    | succ k ih =>
        intro hk j hj
        have hkI : k + 1 ∈ Icc 1 (n - 1) := by
          simp only [mem_Icc]
          omega
        have hjk : j ∈ Icc 1 (n - k) := by
          simp only [mem_Icc] at hj ⊢
          omega
        have hjk1 : j + 1 ∈ Icc 1 (n - k) := by
          simp only [mem_Icc] at hj ⊢
          omega
        have hkprev : k ≤ n - 1 := by omega
        have hrec := havg (k + 1) hkI j hj
        rw [hrec]
        rw [show k + 1 - 1 = k by omega]
        rw [ih hkprev j hjk, ih hkprev (j + 1) hjk1]
        exact (putnam_2003_b2_avg_rec k j).symm
  have hfinal_mem : 1 ∈ Icc 1 (n - (n - 1)) := by
    simp only [mem_Icc]
    omega
  have hfinal := hseq (n - 1) (le_refl _) 1 hfinal_mem
  rw [hfinal]
  exact putnam_2003_b2_avg_final_lt n hn
