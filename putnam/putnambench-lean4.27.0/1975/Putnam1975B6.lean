import Mathlib

open Polynomial Real Complex Matrix Filter Topology Multiset

lemma putnam_1975_b6_prod_add (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, (1 + 1 / (i : ℝ))) = (n : ℝ) + 1 := by
  induction n with
  | zero =>
      norm_num
  | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
      have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hpos, Nat.cast_add, Nat.cast_one]
      norm_num [Nat.cast_add, Nat.cast_one, add_comm]

lemma putnam_1975_b6_prod_sub {n : ℕ} (hn : 1 ≤ n) :
    (∏ i ∈ Finset.Icc 2 n, (1 - 1 / (i : ℝ))) = 1 / (n : ℝ) := by
  induction n with
  | zero =>
      omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        norm_num
      · have hn1 : 1 ≤ n := by omega
        rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ n + 1), ih hn1]
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        have hsucc_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hn_ne, hsucc_ne, Nat.cast_add, Nat.cast_one]
        norm_num [Nat.cast_add, Nat.cast_one]

/--
Show that if $s_n = 1 + \frac{1}{2} + \frac{1}{3} + \dots + 1/n, then $n(n+1)^{1/n} < n + s_n$ whenever $n > 1$ and $(n-1)n^{-1/(n-1)} < n - s_n$ whenever $n > 2$.
-/
theorem putnam_1975_b6
(s : ℕ → ℝ)
(hs : s = fun (n : ℕ) => ∑ i ∈ Finset.Icc 1 n, 1/(i : ℝ))
: (∀ n : ℕ, n > 1 → n * (n+1 : ℝ)^(1/(n : ℝ)) < n + s n) ∧ (∀ n : ℕ, n > 2 → ((n : ℝ) - 1)*((n : ℝ)^(-1/(n-1 : ℝ))) < n - s n) :=
by
  subst s
  constructor
  · intro n hn
    have hnpos : 0 < (n : ℝ) := by positivity
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have hweights : (∑ _i ∈ Finset.Icc 1 n, (1 / (n : ℝ))) = 1 := by
      rw [Finset.sum_const, Nat.card_Icc]
      have hcard : n + 1 - 1 = n := by omega
      rw [hcard]
      simp [nsmul_eq_mul, hnne]
    have hnonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ (1 + 1 / (i : ℝ)) := by
      intro i hi
      have hi_one : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hi_pos : (0 : ℝ) < i := by
        exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hi_one)
      positivity
    have hamgm :
        (∏ i ∈ Finset.Icc 1 n, (1 + 1 / (i : ℝ)) ^ (1 / (n : ℝ))) <
          ∑ i ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * (1 + 1 / (i : ℝ)) := by
      refine (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos
        (Finset.Icc 1 n) (fun _ => 1 / (n : ℝ))
        (fun i => 1 + 1 / (i : ℝ)) ?_ hweights hnonneg).mpr ?_
      · intro i hi
        exact one_div_pos.mpr hnpos
      · refine ⟨1, ?_, 2, ?_, ?_⟩
        · simp [Finset.mem_Icc]
          omega
        · simp [Finset.mem_Icc]
          omega
        · norm_num
    have hleft :
        (∏ i ∈ Finset.Icc 1 n, (1 + 1 / (i : ℝ)) ^ (1 / (n : ℝ))) =
          (n + 1 : ℝ) ^ (1 / (n : ℝ)) := by
      rw [Real.finset_prod_rpow (Finset.Icc 1 n)
        (fun i => 1 + 1 / (i : ℝ)) hnonneg (1 / (n : ℝ)),
        putnam_1975_b6_prod_add]
    have hright :
        (∑ i ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * (1 + 1 / (i : ℝ))) =
          ((n : ℝ) + ∑ i ∈ Finset.Icc 1 n, 1 / (i : ℝ)) / (n : ℝ) := by
      calc
        (∑ i ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * (1 + 1 / (i : ℝ)))
            = ∑ i ∈ Finset.Icc 1 n,
                ((1 / (n : ℝ)) + (1 / (n : ℝ)) * (1 / (i : ℝ))) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                ring
        _ = (∑ _i ∈ Finset.Icc 1 n, (1 / (n : ℝ))) +
              ∑ i ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * (1 / (i : ℝ)) := by
                rw [Finset.sum_add_distrib]
        _ = 1 + (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n, 1 / (i : ℝ) := by
                rw [hweights, ← Finset.mul_sum]
        _ = ((n : ℝ) + ∑ i ∈ Finset.Icc 1 n, 1 / (i : ℝ)) / (n : ℝ) := by
                field_simp [hnne]
    have hmean :
        (n + 1 : ℝ) ^ (1 / (n : ℝ)) <
          ((n : ℝ) + ∑ i ∈ Finset.Icc 1 n, 1 / (i : ℝ)) / (n : ℝ) := by
      have h := hamgm
      rw [hleft, hright] at h
      exact h
    have hscaled := mul_lt_mul_of_pos_left hmean hnpos
    rw [mul_div_cancel₀ _ hnne] at hscaled
    simpa [mul_comm, mul_left_comm, mul_assoc] using hscaled
  · intro n hn
    have hdenpos : 0 < (n : ℝ) - 1 := by
      norm_num
      exact_mod_cast (by omega : 1 < n)
    have hdenne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hdenpos
    have hweights : (∑ _i ∈ Finset.Icc 2 n, (1 / ((n : ℝ) - 1))) = 1 := by
      rw [Finset.sum_const, Nat.card_Icc]
      have hcard : n + 1 - 2 = n - 1 := by omega
      rw [hcard]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        exact Nat.cast_pred (by omega : 0 < n)
      simp [nsmul_eq_mul, hcast, hdenne]
    have hnonneg : ∀ i ∈ Finset.Icc 2 n, 0 ≤ (1 - 1 / (i : ℝ)) := by
      intro i hi
      have hi_two : (2 : ℝ) ≤ i := by
        exact_mod_cast (Finset.mem_Icc.mp hi).1
      have hi_pos : (0 : ℝ) < i := by linarith
      have hi_one : (1 : ℝ) ≤ i := by linarith
      have hinv_le_one : 1 / (i : ℝ) ≤ 1 := by
        simpa [one_div] using inv_le_one_of_one_le₀ hi_one
      linarith
    have hamgm :
        (∏ i ∈ Finset.Icc 2 n, (1 - 1 / (i : ℝ)) ^ (1 / ((n : ℝ) - 1))) <
          ∑ i ∈ Finset.Icc 2 n, (1 / ((n : ℝ) - 1)) * (1 - 1 / (i : ℝ)) := by
      refine (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos
        (Finset.Icc 2 n) (fun _ => 1 / ((n : ℝ) - 1))
        (fun i => 1 - 1 / (i : ℝ)) ?_ hweights hnonneg).mpr ?_
      · intro i hi
        exact one_div_pos.mpr hdenpos
      · refine ⟨2, ?_, 3, ?_, ?_⟩
        · simp [Finset.mem_Icc]
          omega
        · simp [Finset.mem_Icc]
          omega
        · norm_num
    have hleft :
        (∏ i ∈ Finset.Icc 2 n, (1 - 1 / (i : ℝ)) ^ (1 / ((n : ℝ) - 1))) =
          (n : ℝ) ^ (-1 / ((n : ℝ) - 1)) := by
      have hprod := putnam_1975_b6_prod_sub (by omega : 1 ≤ n)
      rw [Real.finset_prod_rpow (Finset.Icc 2 n)
        (fun i => 1 - 1 / (i : ℝ)) hnonneg (1 / ((n : ℝ) - 1)), hprod]
      rw [one_div, ← Real.rpow_neg_eq_inv_rpow]
      ring_nf
    have hharm_split :
        (∑ i ∈ Finset.Icc 1 n, 1 / (i : ℝ)) =
          1 + ∑ i ∈ Finset.Icc 2 n, 1 / (i : ℝ) := by
      have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext i
        simp [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert]
      · norm_num
      · simp [Finset.mem_Icc]
    have hsumdiff :
        (∑ i ∈ Finset.Icc 2 n, (1 - 1 / (i : ℝ))) =
          ((n : ℝ) - 1) - ∑ i ∈ Finset.Icc 2 n, 1 / (i : ℝ) := by
      rw [Finset.sum_sub_distrib]
      rw [Finset.sum_const, Nat.card_Icc]
      have hcard : n + 1 - 2 = n - 1 := by omega
      rw [hcard]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        exact Nat.cast_pred (by omega : 0 < n)
      simp [nsmul_eq_mul, hcast]
    have hright :
        (∑ i ∈ Finset.Icc 2 n, (1 / ((n : ℝ) - 1)) * (1 - 1 / (i : ℝ))) =
          ((n : ℝ) - ∑ i ∈ Finset.Icc 1 n, 1 / (i : ℝ)) / ((n : ℝ) - 1) := by
      calc
        (∑ i ∈ Finset.Icc 2 n, (1 / ((n : ℝ) - 1)) * (1 - 1 / (i : ℝ)))
            = (1 / ((n : ℝ) - 1)) *
                ∑ i ∈ Finset.Icc 2 n, (1 - 1 / (i : ℝ)) := by
                rw [Finset.mul_sum]
        _ = (1 / ((n : ℝ) - 1)) *
              (((n : ℝ) - 1) - ∑ i ∈ Finset.Icc 2 n, 1 / (i : ℝ)) := by
                rw [hsumdiff]
        _ = ((n : ℝ) - ∑ i ∈ Finset.Icc 1 n, 1 / (i : ℝ)) / ((n : ℝ) - 1) := by
                rw [hharm_split]
                field_simp [hdenne]
                ring
    have hmean :
        (n : ℝ) ^ (-1 / ((n : ℝ) - 1)) <
          ((n : ℝ) - ∑ i ∈ Finset.Icc 1 n, 1 / (i : ℝ)) / ((n : ℝ) - 1) := by
      have h := hamgm
      rw [hleft, hright] at h
      exact h
    have hscaled := mul_lt_mul_of_pos_left hmean hdenpos
    rw [mul_div_cancel₀ _ hdenne] at hscaled
    simpa [mul_comm, mul_left_comm, mul_assoc] using hscaled
