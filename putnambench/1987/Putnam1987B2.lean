import Mathlib

open MvPolynomial Real Nat

private def putnam_1987_b2_sum (r s t : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (s + 1), (choose s i : ℚ) / (choose t (r + i))

private lemma putnam_1987_b2_sum_succ (r s t : ℕ) :
    putnam_1987_b2_sum r (s + 1) t =
      putnam_1987_b2_sum r s t + putnam_1987_b2_sum (r + 1) s t := by
  unfold putnam_1987_b2_sum
  rw [Finset.sum_range_succ']
  simp_rw [Nat.choose_succ_succ, Nat.cast_add, add_div]
  rw [Finset.sum_add_distrib]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_div]
  have hshift :
      (∑ x ∈ Finset.range (s + 1),
          (s.choose x.succ : ℚ) / (t.choose (r + (x + 1)) : ℚ)) +
        (t.choose (r + 0) : ℚ)⁻¹ =
      ∑ i ∈ Finset.range (s + 1), (s.choose i : ℚ) / (t.choose (r + i) : ℚ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp [one_div, add_comm]
  have hden :
      (∑ x ∈ Finset.range (s + 1),
          (s.choose x : ℚ) / (t.choose (r + (x + 1)) : ℚ)) =
        ∑ i ∈ Finset.range (s + 1),
          (s.choose i : ℚ) / (t.choose (r + 1 + i) : ℚ) := by
    apply Finset.sum_congr rfl
    intro i _hi
    simp [Nat.add_comm, Nat.add_left_comm]
  rw [hden]
  rw [← hshift]
  abel

private lemma putnam_1987_b2_recip_step (A r n : ℕ) (h : r + 1 ≤ n) :
    (A : ℚ) / ((n : ℚ) * (Nat.choose (n - 1) r : ℚ)) =
      (A : ℚ) / (((n + 1 : ℕ) : ℚ) * (Nat.choose n r : ℚ)) +
        (A : ℚ) / (((n + 1 : ℕ) : ℚ) * (Nat.choose n (r + 1) : ℚ)) := by
  have hn_pos : 0 < n := by omega
  have hr_prev : r ≤ n - 1 := by omega
  have hr_n : r ≤ n := by omega
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn_pos)
  have hn1q : ((n + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have hcp : (Nat.choose (n - 1) r : ℚ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hr_prev
  have hcr : (Nat.choose n r : ℚ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hr_n
  have hcr1 : (Nat.choose n (r + 1) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero h
  have hmul_r_nat : Nat.choose (n - 1) r * n = Nat.choose n r * (n - r) := by
    have h0 : n - 1 + 1 = n := by omega
    simpa [h0] using Nat.choose_mul_succ_eq (n - 1) r
  have hsucc_nat : Nat.choose n (r + 1) * (r + 1) = Nat.choose n r * (n - r) := by
    simpa using Nat.choose_succ_right_eq n r
  have hmul_r :
      (Nat.choose (n - 1) r : ℚ) * (n : ℚ) =
        (Nat.choose n r : ℚ) * ((n - r : ℕ) : ℚ) := by
    exact_mod_cast hmul_r_nat
  have hsucc :
      (Nat.choose n (r + 1) : ℚ) * ((r + 1 : ℕ) : ℚ) =
        (Nat.choose n r : ℚ) * ((n - r : ℕ) : ℚ) := by
    exact_mod_cast hsucc_nat
  have hnr : ((n - r : ℕ) : ℚ) + ((r + 1 : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : (n - r) + (r + 1) = n + 1)
  field_simp [hnq, hn1q, hcp, hcr, hcr1]
  calc
    (A : ℚ) * (((n + 1 : ℕ) : ℚ)) * (Nat.choose n r : ℚ) *
          (Nat.choose n (r + 1) : ℚ)
        = (A : ℚ) * (Nat.choose n r : ℚ) * (Nat.choose n (r + 1) : ℚ) *
            (((n - r : ℕ) : ℚ) + ((r + 1 : ℕ) : ℚ)) := by
          rw [hnr]
          ring
    _ = (A : ℚ) * (Nat.choose n r : ℚ) *
            ((Nat.choose n (r + 1) : ℚ) * ((n - r : ℕ) : ℚ) +
              (Nat.choose n (r + 1) : ℚ) * ((r + 1 : ℕ) : ℚ)) := by
          ring
    _ = (A : ℚ) * (Nat.choose n r : ℚ) *
            ((Nat.choose n (r + 1) : ℚ) * ((n - r : ℕ) : ℚ) +
              (Nat.choose n r : ℚ) * ((n - r : ℕ) : ℚ)) := by
          rw [hsucc]
    _ = (A : ℚ) * (Nat.choose n r : ℚ) *
            (((n - r : ℕ) : ℚ) *
              ((Nat.choose n (r + 1) : ℚ) + (Nat.choose n r : ℚ))) := by
          ring
    _ = (A : ℚ) * ((Nat.choose (n - 1) r : ℚ) * (n : ℚ)) *
            ((Nat.choose n (r + 1) : ℚ) + (Nat.choose n r : ℚ)) := by
          rw [hmul_r]
          ring
    _ = (A : ℚ) * (n : ℚ) * (Nat.choose (n - 1) r : ℚ) *
            ((Nat.choose n (r + 1) : ℚ) + (Nat.choose n r : ℚ)) := by
          ring

private lemma putnam_1987_b2_sum_eval
    (r s t : ℕ) (hsum : r + s ≤ t) :
    putnam_1987_b2_sum r s t =
      ((t + 1) : ℚ) / ((t + 1 - s) * choose (t - s) r) := by
  induction s generalizing r with
  | zero =>
      have hr_t : r ≤ t := by omega
      have hC : (choose t r : ℚ) ≠ 0 := by
        exact_mod_cast Nat.choose_ne_zero hr_t
      have ht1 : ((t + 1 : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.succ_ne_zero t)
      unfold putnam_1987_b2_sum
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, choose_zero_right,
        Nat.cast_one, one_div, tsub_zero, Nat.add_zero]
      field_simp [hC, ht1]
      norm_num
  | succ s ih =>
      have h1 : r + s ≤ t := by omega
      have h2 : (r + 1) + s ≤ t := by omega
      rw [putnam_1987_b2_sum_succ, ih r h1, ih (r + 1) h2]
      symm
      have hstep := putnam_1987_b2_recip_step (t + 1) r (t - s)
        (by omega : r + 1 ≤ t - s)
      have hts1q : (t : ℚ) + 1 - ((s + 1 : ℕ) : ℚ) = ((t - s : ℕ) : ℚ) := by
        have hts : t + 1 - (s + 1) = t - s := by omega
        rw [← hts]
        rw [Nat.cast_sub (by omega : s + 1 ≤ t + 1)]
        norm_num
      have hts2 : t - (s + 1) = t - s - 1 := by omega
      have hts3q : (t : ℚ) + 1 - (s : ℚ) = ((t - s + 1 : ℕ) : ℚ) := by
        have hts : t + 1 - s = t - s + 1 := by omega
        rw [← hts]
        rw [Nat.cast_sub (by omega : s ≤ t + 1)]
        norm_num
      rw [hts1q, hts2, hts3q]
      simpa using hstep

/--
Let $r, s$ and $t$ be integers with $0 \leq r$, $0 \leq s$ and $r+s \leq t$. Prove that
\[
\frac{\binom s0}{\binom tr}
+ \frac{\binom s1}{\binom{t}{r+1}} + \cdots
+ \frac{\binom ss}{\binom{t}{r+s}}
= \frac{t+1}{(t+1-s)\binom{t-s}{r}}.
\]
-/
theorem putnam_1987_b2
(r s t : ℕ)
(hsum : r + s ≤ t)
: (∑ i : Finset.range (s + 1), (choose s i : ℚ) / (choose t (r + i)) = ((t + 1) : ℚ) / ((t + 1 - s) * choose (t - s) r)) :=
by
  change
    (∑ i ∈ (Finset.range (s + 1)).attach,
        (choose s (i : ℕ) : ℚ) / (choose t (r + (i : ℕ)))) =
      ((t + 1) : ℚ) / ((t + 1 - s) * choose (t - s) r)
  rw [Finset.sum_attach (Finset.range (s + 1))
    (fun i => (choose s i : ℚ) / (choose t (r + i)))]
  exact putnam_1987_b2_sum_eval r s t hsum
