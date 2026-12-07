import Mathlib

private def putnam_1967_b5_term (n i : ℕ) : ℚ :=
  (Nat.choose (n + i - 1) i : ℚ) * (2 : ℚ)^(-(n : ℤ) - i)

private def putnam_1967_b5_boundary (n i : ℕ) : ℚ :=
  (-(i : ℚ) / (n : ℚ)) * putnam_1967_b5_term n i

private lemma putnam_1967_b5_step_term (n i : ℕ) (hn : 0 < n) :
    putnam_1967_b5_term (n + 1) i =
      putnam_1967_b5_term n i +
        (putnam_1967_b5_boundary n (i + 1) - putnam_1967_b5_boundary n i) := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hiq : ((i + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero i)
  have hni1 : n + i - 1 + 1 = n + i := by omega
  have hni2 : n + i - 1 + 1 - i = n := by omega
  have hchoose_next_nat :
      Nat.choose (n + i - 1) i * (n + i) = Nat.choose (n + i) i * n := by
    have h := Nat.choose_mul_succ_eq (n + i - 1) i
    simpa [hni1, hni2] using h
  have hchoose_next :
      (Nat.choose (n + i) i : ℚ) =
        (Nat.choose (n + i - 1) i : ℚ) * ((n + i : ℚ) / (n : ℚ)) := by
    have hq : (Nat.choose (n + i - 1) i : ℚ) * (n + i : ℚ) =
        (Nat.choose (n + i) i : ℚ) * (n : ℚ) := by
      exact_mod_cast hchoose_next_nat
    field_simp [hnq]
    nlinarith
  have hchoose_succ_nat :
      (n + i) * Nat.choose (n + i - 1) i =
        Nat.choose (n + i) (i + 1) * (i + 1) := by
    have h := Nat.add_one_mul_choose_eq (n + i - 1) i
    simpa [hni1] using h
  have hchoose_succ :
      (Nat.choose (n + i) (i + 1) : ℚ) =
        (Nat.choose (n + i - 1) i : ℚ) * ((n + i : ℚ) / (i + 1 : ℚ)) := by
    have hq : (n + i : ℚ) * (Nat.choose (n + i - 1) i : ℚ) =
        (Nat.choose (n + i) (i + 1) : ℚ) * (i + 1 : ℚ) := by
      exact_mod_cast hchoose_succ_nat
    field_simp [hiq]
    nlinarith
  have hz_next : (2 : ℚ)^(-((n + 1 : ℕ) : ℤ) - (i : ℤ)) =
      (2 : ℚ)^(-(n : ℤ) - (i : ℤ)) / 2 := by
    rw [show (-((n + 1 : ℕ) : ℤ) - (i : ℤ)) =
      (-(n : ℤ) - (i : ℤ)) - 1 by omega]
    rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
    norm_num
  have hz_succ : (2 : ℚ)^(-(n : ℤ) - ((i + 1 : ℕ) : ℤ)) =
      (2 : ℚ)^(-(n : ℤ) - (i : ℤ)) / 2 := by
    rw [show (-(n : ℤ) - ((i + 1 : ℕ) : ℤ)) =
      (-(n : ℤ) - (i : ℤ)) - 1 by omega]
    rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
    norm_num
  unfold putnam_1967_b5_boundary putnam_1967_b5_term
  rw [show n + 1 + i - 1 = n + i by omega]
  rw [show n + (i + 1) - 1 = n + i by omega]
  rw [hchoose_next, hchoose_succ, hz_next, hz_succ]
  field_simp [hnq, hiq]
  norm_num [Nat.cast_add, Nat.cast_one]
  ring

private lemma putnam_1967_b5_last_term (n : ℕ) (hn : 0 < n) :
    putnam_1967_b5_term (n + 1) n = putnam_1967_b5_term n n := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hchoose_nat :
      Nat.choose (n + n - 1) n * (n + n) = Nat.choose (n + n) n * n := by
    have h := Nat.choose_mul_succ_eq (n + n - 1) n
    have h1 : n + n - 1 + 1 = n + n := by omega
    have h2 : n + n - 1 + 1 - n = n := by omega
    simpa [h1, h2] using h
  have hchoose :
      (Nat.choose (n + n) n : ℚ) = 2 * (Nat.choose (n + n - 1) n : ℚ) := by
    have hq : (Nat.choose (n + n - 1) n : ℚ) * (n + n : ℚ) =
        (Nat.choose (n + n) n : ℚ) * (n : ℚ) := by
      exact_mod_cast hchoose_nat
    field_simp [hnq]
    ring_nf at hq ⊢
    have hnposq : (0 : ℚ) < n := by exact_mod_cast hn
    nlinarith
  have hz : (2 : ℚ)^(-((n + 1 : ℕ) : ℤ) - (n : ℤ)) =
      (2 : ℚ)^(-(n : ℤ) - (n : ℤ)) / 2 := by
    rw [show (-((n + 1 : ℕ) : ℤ) - (n : ℤ)) =
      (-(n : ℤ) - (n : ℤ)) - 1 by omega]
    rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
    norm_num
  unfold putnam_1967_b5_term
  rw [show n + 1 + n - 1 = n + n by omega]
  rw [hchoose, hz]
  ring

private lemma putnam_1967_b5_boundary_zero (n : ℕ) :
    putnam_1967_b5_boundary n 0 = 0 := by
  simp [putnam_1967_b5_boundary]

private lemma putnam_1967_b5_boundary_self (n : ℕ) (hn : 0 < n) :
    putnam_1967_b5_boundary n n = -putnam_1967_b5_term n n := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  unfold putnam_1967_b5_boundary
  field_simp [hnq]

private lemma putnam_1967_b5_sum_step (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range (n + 1), putnam_1967_b5_term (n + 1) i) =
      ∑ i ∈ Finset.range n, putnam_1967_b5_term n i := by
  calc
    (∑ i ∈ Finset.range (n + 1), putnam_1967_b5_term (n + 1) i)
        = (∑ i ∈ Finset.range n, putnam_1967_b5_term (n + 1) i) +
            putnam_1967_b5_term (n + 1) n := by
            rw [Finset.sum_range_succ]
    _ = (∑ i ∈ Finset.range n, (putnam_1967_b5_term n i +
          (putnam_1967_b5_boundary n (i + 1) - putnam_1967_b5_boundary n i))) +
            putnam_1967_b5_term (n + 1) n := by
            congr 1
            refine Finset.sum_congr rfl ?_
            intro i hi
            exact putnam_1967_b5_step_term n i hn
    _ = (∑ i ∈ Finset.range n, putnam_1967_b5_term n i) +
          (∑ i ∈ Finset.range n,
            (putnam_1967_b5_boundary n (i + 1) - putnam_1967_b5_boundary n i)) +
            putnam_1967_b5_term (n + 1) n := by
            rw [Finset.sum_add_distrib]
    _ = (∑ i ∈ Finset.range n, putnam_1967_b5_term n i) +
          (putnam_1967_b5_boundary n n - putnam_1967_b5_boundary n 0) +
            putnam_1967_b5_term (n + 1) n := by
            rw [Finset.sum_range_sub]
    _ = ∑ i ∈ Finset.range n, putnam_1967_b5_term n i := by
            rw [putnam_1967_b5_boundary_zero, putnam_1967_b5_boundary_self n hn,
              putnam_1967_b5_last_term n hn]
            ring

private lemma putnam_1967_b5_sum_eq_half (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range n, putnam_1967_b5_term n i) = (1 : ℚ) / 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero => simp [putnam_1967_b5_term]
      | succ n =>
          have hstep := putnam_1967_b5_sum_step (n + 1) (by omega)
          rw [hstep]
          exact ih (by omega)

/--
For any positive integer $n$, prove that the sum of the first $n$ terms of the bimonial expansion of $(2 - 1)^{-n}$ (starting with the maximal exponent of $2$) is $\frac{1}{2}.$
-/
theorem putnam_1967_b5
(n : ℕ)
(hn : n > 0)
: (1 : ℚ)/2 = ∑ i ∈ Finset.range n, (Nat.choose (n + i - 1) i) * (2 : ℚ)^(-(n : ℤ) - i) :=
by
  simpa [putnam_1967_b5_term] using (putnam_1967_b5_sum_eq_half n hn).symm
