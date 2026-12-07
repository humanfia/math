import Mathlib

private lemma putnam_1966_a1_half_term_eq (m : ℤ) :
    (if Even m then m / 2 else (m - 1) / 2) = m / 2 := by
  by_cases hm : Even m
  · simp [hm]
  · simp [hm]
    have hmod : m % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one m with hzero | hone
      · exact (hm (Int.even_iff.mpr hzero)).elim
      · exact hone
    omega

private lemma putnam_1966_a1_two_mul_sq_ediv_four (z : ℤ) :
    ((2 * z) ^ 2) / 4 = z ^ 2 := by
  exact Int.ediv_eq_of_eq_mul_left (by norm_num : (4 : ℤ) ≠ 0) (by ring)

private lemma putnam_1966_a1_two_mul_add_one_ediv_two (z : ℤ) :
    (2 * z + 1) / 2 = z := by
  omega

private lemma putnam_1966_a1_two_mul_add_one_sq_ediv_four (z : ℤ) :
    ((2 * z + 1) ^ 2) / 4 = z ^ 2 + z := by
  have h : (2 * z + 1) ^ 2 = 4 * (z ^ 2 + z) + 1 := by ring
  omega

private lemma putnam_1966_a1_two_mul_add_two_ediv_two (z : ℤ) :
    (2 * z + 2) / 2 = z + 1 := by
  exact Int.ediv_eq_of_eq_mul_left (by norm_num : (2 : ℤ) ≠ 0) (by ring)

private lemma putnam_1966_a1_square_succ_div_four (n : ℕ) :
    ((n : ℤ) ^ 2 / 4 + ((n : ℤ) + 1) / 2 = (((n : ℤ) + 1) ^ 2) / 4) := by
  rcases Nat.even_or_odd n with hn | hn
  · rcases hn with ⟨k, rfl⟩
    rw [show ((k + k : ℕ) : ℤ) = 2 * (k : ℤ) by simp [Nat.cast_add, two_mul]]
    rw [putnam_1966_a1_two_mul_sq_ediv_four]
    rw [putnam_1966_a1_two_mul_add_one_ediv_two]
    rw [putnam_1966_a1_two_mul_add_one_sq_ediv_four]
  · rcases hn with ⟨k, rfl⟩
    rw [show (((2 * k + 1 : ℕ) : ℤ)) = 2 * (k : ℤ) + 1 by
      simp [Nat.cast_add, Nat.cast_mul]]
    rw [putnam_1966_a1_two_mul_add_one_sq_ediv_four]
    rw [show (2 * (k : ℤ) + 1 + 1) = 2 * (k : ℤ) + 2 by ring]
    rw [putnam_1966_a1_two_mul_add_two_ediv_two]
    rw [show (2 * (k : ℤ) + 2) = 2 * ((k : ℤ) + 1) by ring]
    rw [putnam_1966_a1_two_mul_sq_ediv_four]
    ring

private lemma putnam_1966_a1_sum_nat_half (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ((k : ℤ) / 2)) = ((n : ℤ) ^ 2 / 4) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ]
      rw [ih]
      exact putnam_1966_a1_square_succ_div_four n

private lemma putnam_1966_a1_int_Icc_zero_eq_map_range (n : ℕ) :
    Finset.Icc (0 : ℤ) (n : ℤ) =
      (Finset.range (n + 1)).map (Nat.castEmbedding : ℕ ↪ ℤ) := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_Icc.mp hz with ⟨h0, hle⟩
    refine Finset.mem_map.mpr ⟨z.toNat, ?_, ?_⟩
    · rw [Finset.mem_range]
      exact Nat.lt_succ_iff.mpr (Int.toNat_le.mpr hle)
    · simpa using (Int.toNat_of_nonneg h0).symm
  · intro hz
    rcases Finset.mem_map.mp hz with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc]
    constructor
    · exact Int.natCast_nonneg k
    · rw [Finset.mem_range] at hk
      have hkn : (k : ℤ) ≤ (n : ℤ) := by
        exact_mod_cast Nat.lt_succ_iff.mp hk
      simpa using hkn

private lemma putnam_1966_a1_sum_int_half_nonneg (n : ℤ) (hn : 0 ≤ n) :
    (∑ m ∈ Finset.Icc (0 : ℤ) n, m / 2) = n ^ 2 / 4 := by
  have hncast : ((n.toNat : ℤ) = n) := Int.toNat_of_nonneg hn
  calc
    (∑ m ∈ Finset.Icc (0 : ℤ) n, m / 2)
        = ∑ m ∈ Finset.Icc (0 : ℤ) (n.toNat : ℤ), m / 2 := by rw [hncast]
    _ = ∑ m ∈ (Finset.range (n.toNat + 1)).map (Nat.castEmbedding : ℕ ↪ ℤ),
          m / 2 := by
      rw [putnam_1966_a1_int_Icc_zero_eq_map_range]
    _ = ∑ k ∈ Finset.range (n.toNat + 1), ((k : ℤ) / 2) := by
      rw [Finset.sum_map]
      rfl
    _ = ((n.toNat : ℤ) ^ 2 / 4) := putnam_1966_a1_sum_nat_half n.toNat
    _ = n ^ 2 / 4 := by rw [hncast]

private lemma putnam_1966_a1_sequence_sum_closed (n : ℤ) (hn : 0 ≤ n) :
    (∑ m ∈ Finset.Icc (0 : ℤ) n,
      (if Even m then m / 2 else (m - 1) / 2)) = n ^ 2 / 4 := by
  calc
    (∑ m ∈ Finset.Icc (0 : ℤ) n,
      (if Even m then m / 2 else (m - 1) / 2))
        = ∑ m ∈ Finset.Icc (0 : ℤ) n, m / 2 := by
      refine Finset.sum_congr rfl ?_
      intro m _
      exact putnam_1966_a1_half_term_eq m
    _ = n ^ 2 / 4 := putnam_1966_a1_sum_int_half_nonneg n hn

private lemma putnam_1966_a1_square_add_sub_div_four (x y : ℤ) :
    ((x + y) ^ 2) / 4 - ((x - y) ^ 2) / 4 = x * y := by
  rcases Int.even_or_odd (x + y) with hpar | hpar
  · rcases hpar with ⟨k, hk⟩
    have hk2 : x + y = 2 * k := by omega
    have hdiff_even : Even (x - y) := by
      refine ⟨k - y, ?_⟩
      omega
    rcases hdiff_even with ⟨l, hl⟩
    have hl2 : x - y = 2 * l := by omega
    have hx : x = k + l := by omega
    have hy : y = k - l := by omega
    calc
      ((x + y) ^ 2) / 4 - ((x - y) ^ 2) / 4
          = ((2 * k) ^ 2) / 4 - ((2 * l) ^ 2) / 4 := by rw [hk2, hl2]
      _ = k ^ 2 - l ^ 2 := by
        rw [putnam_1966_a1_two_mul_sq_ediv_four,
          putnam_1966_a1_two_mul_sq_ediv_four]
      _ = x * y := by rw [hx, hy]; ring
  · rcases hpar with ⟨k, hk⟩
    have hk2 : x + y = 2 * k + 1 := by omega
    have hdiff_odd : Odd (x - y) := by
      refine ⟨k - y, ?_⟩
      omega
    rcases hdiff_odd with ⟨l, hl⟩
    have hl2 : x - y = 2 * l + 1 := by omega
    have hx : x = k + l + 1 := by omega
    have hy : y = k - l := by omega
    calc
      ((x + y) ^ 2) / 4 - ((x - y) ^ 2) / 4
          = ((2 * k + 1) ^ 2) / 4 - ((2 * l + 1) ^ 2) / 4 := by rw [hk2, hl2]
      _ = (k ^ 2 + k) - (l ^ 2 + l) := by
        rw [putnam_1966_a1_two_mul_add_one_sq_ediv_four,
          putnam_1966_a1_two_mul_add_one_sq_ediv_four]
      _ = x * y := by rw [hx, hy]; ring

/--
Let $a_n$ denote the sequence $0, 1, 1, 2, 2, 3, \dots$, where $a_n = \frac{n}{2}$ if $n$ is even and $\frac{n - 1}{2}$ if n is odd. Furthermore, let $f(n)$ denote the sum of the first $n$ terms of $a_n$. Prove that all positive integers $x$ and $y$ with $x > y$ satisfy $xy = f(x + y) - f(x - y)$.
-/
theorem putnam_1966_a1
(f : ℤ → ℤ)
(hf : f = fun n : ℤ => ∑ m ∈ Finset.Icc 0 n, (if Even m then m / 2 else (m - 1)/2))
: ∀ x y : ℤ, x > 0 ∧ y > 0 ∧ x > y → x * y = f (x + y) - f (x - y) :=
by
  intro x y hxy
  rcases hxy with ⟨hxpos, hypos, hgt⟩
  rw [hf]
  change x * y =
    (∑ m ∈ Finset.Icc (0 : ℤ) (x + y),
      (if Even m then m / 2 else (m - 1) / 2)) -
    (∑ m ∈ Finset.Icc (0 : ℤ) (x - y),
      (if Even m then m / 2 else (m - 1) / 2))
  have hsum_nonneg : 0 ≤ x + y := by linarith
  have hdiff_nonneg : 0 ≤ x - y := by linarith
  rw [putnam_1966_a1_sequence_sum_closed (x + y) hsum_nonneg]
  rw [putnam_1966_a1_sequence_sum_closed (x - y) hdiff_nonneg]
  exact (putnam_1966_a1_square_add_sub_div_four x y).symm
