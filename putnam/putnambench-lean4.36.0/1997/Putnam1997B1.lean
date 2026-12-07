import Mathlib

open Filter Topology

abbrev putnam_1997_b1_solution : ℕ → ℝ := fun n => n

noncomputable def dist_to_int : ℝ → ℝ := fun r => |r - round r|

private noncomputable def putnam_1997_b1_term (n m : ℕ) : ℝ :=
  min (dist_to_int ((m : ℝ) / (6 * n))) (dist_to_int ((m : ℝ) / (3 * n)))

private lemma putnam_1997_b1_dist_to_int_nat_div (m q : ℕ) :
    dist_to_int ((m : ℝ) / q) =
      ((min (m % q) (q - m % q) : ℕ) : ℝ) / q := by
  simpa [dist_to_int] using
    (abs_sub_round_div_natCast_eq (α := ℝ) (m := m) (n := q))

private lemma putnam_1997_b1_term_first
    (n m : ℕ) (hn : 0 < n) (hm : m ≤ 2 * n) :
    putnam_1997_b1_term n m = (m : ℝ) / (6 * n) := by
  have hm_lt6 : m < 6 * n := by omega
  have hm_lt3 : m < 3 * n := by omega
  rw [putnam_1997_b1_term]
  rw [show dist_to_int ((m : ℝ) / (6 * n)) =
      ((min (m % (6 * n)) (6 * n - m % (6 * n)) : ℕ) : ℝ) / (6 * n) by
        simpa [Nat.cast_mul] using putnam_1997_b1_dist_to_int_nat_div m (6 * n)]
  rw [show dist_to_int ((m : ℝ) / (3 * n)) =
      ((min (m % (3 * n)) (3 * n - m % (3 * n)) : ℕ) : ℝ) / (3 * n) by
        simpa [Nat.cast_mul] using putnam_1997_b1_dist_to_int_nat_div m (3 * n)]
  rw [Nat.mod_eq_of_lt hm_lt6, Nat.mod_eq_of_lt hm_lt3]
  have hmin6 : min m (6 * n - m) = m := by
    apply Nat.min_eq_left
    omega
  rw [hmin6]
  apply min_eq_left
  have hden6 : (0 : ℝ) < 6 * (n : ℝ) := by positivity
  have hden3 : (0 : ℝ) < 3 * (n : ℝ) := by positivity
  rw [div_le_div_iff₀ hden6 hden3]
  have hmin_ge :
      (m : ℝ) / 2 ≤ ((min m (3 * n - m) : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    apply le_min
    · have hmnonneg : (0 : ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
      nlinarith
    · rw [Nat.cast_sub (by omega : m ≤ 3 * n)]
      norm_num [Nat.cast_mul]
      nlinarith [show (m : ℝ) ≤ 2 * n by exact_mod_cast hm]
  nlinarith [hmin_ge, show (0 : ℝ) < n by exact_mod_cast hn]

private lemma putnam_1997_b1_term_second
    (n m : ℕ) (hn : 0 < n) (hlo : 2 * n < m) (hhi : m ≤ 3 * n) :
    putnam_1997_b1_term n m = ((3 * n - m : ℕ) : ℝ) / (3 * n) := by
  have hm_lt6 : m < 6 * n := by omega
  rw [putnam_1997_b1_term]
  rw [show dist_to_int ((m : ℝ) / (6 * n)) =
      ((min (m % (6 * n)) (6 * n - m % (6 * n)) : ℕ) : ℝ) / (6 * n) by
        simpa [Nat.cast_mul] using putnam_1997_b1_dist_to_int_nat_div m (6 * n)]
  rw [show dist_to_int ((m : ℝ) / (3 * n)) =
      ((min (m % (3 * n)) (3 * n - m % (3 * n)) : ℕ) : ℝ) / (3 * n) by
        simpa [Nat.cast_mul] using putnam_1997_b1_dist_to_int_nat_div m (3 * n)]
  rw [Nat.mod_eq_of_lt hm_lt6]
  have hmin6 : min m (6 * n - m) = m := by
    apply Nat.min_eq_left
    omega
  have hmin3mod :
      min (m % (3 * n)) (3 * n - m % (3 * n)) = 3 * n - m := by
    by_cases heq : m = 3 * n
    · subst m
      simp
    · have hlt : m < 3 * n := lt_of_le_of_ne hhi heq
      rw [Nat.mod_eq_of_lt hlt]
      apply Nat.min_eq_right
      omega
  rw [hmin6, hmin3mod]
  apply min_eq_right
  have hden6 : (0 : ℝ) < 6 * (n : ℝ) := by positivity
  have hden3 : (0 : ℝ) < 3 * (n : ℝ) := by positivity
  rw [div_le_div_iff₀ hden3 hden6]
  rw [Nat.cast_sub hhi]
  norm_num [Nat.cast_mul]
  nlinarith [show (2 * (n : ℝ)) ≤ m by exact_mod_cast le_of_lt hlo]

private lemma putnam_1997_b1_term_third
    (n m : ℕ) (hn : 0 < n) (hlo : 3 * n < m) (hhi : m ≤ 4 * n) :
    putnam_1997_b1_term n m = ((m - 3 * n : ℕ) : ℝ) / (3 * n) := by
  have hm_lt6 : m < 6 * n := by omega
  rw [putnam_1997_b1_term]
  rw [show dist_to_int ((m : ℝ) / (6 * n)) =
      ((min (m % (6 * n)) (6 * n - m % (6 * n)) : ℕ) : ℝ) / (6 * n) by
        simpa [Nat.cast_mul] using putnam_1997_b1_dist_to_int_nat_div m (6 * n)]
  rw [show dist_to_int ((m : ℝ) / (3 * n)) =
      ((min (m % (3 * n)) (3 * n - m % (3 * n)) : ℕ) : ℝ) / (3 * n) by
        simpa [Nat.cast_mul] using putnam_1997_b1_dist_to_int_nat_div m (3 * n)]
  rw [Nat.mod_eq_of_lt hm_lt6]
  have hmin6 : min m (6 * n - m) = 6 * n - m := by
    apply Nat.min_eq_right
    omega
  have hmod3 : m % (3 * n) = m - 3 * n := by
    rw [Nat.mod_eq_sub_mod (by omega : m ≥ 3 * n)]
    exact Nat.mod_eq_of_lt (by omega : m - 3 * n < 3 * n)
  have hmin3mod :
      min (m % (3 * n)) (3 * n - m % (3 * n)) = m - 3 * n := by
    rw [hmod3]
    apply Nat.min_eq_left
    omega
  rw [hmin6, hmin3mod]
  apply min_eq_right
  have hden6 : (0 : ℝ) < 6 * (n : ℝ) := by positivity
  have hden3 : (0 : ℝ) < 3 * (n : ℝ) := by positivity
  rw [div_le_div_iff₀ hden3 hden6]
  rw [Nat.cast_sub (by omega : 3 * n ≤ m), Nat.cast_sub (by omega : m ≤ 6 * n)]
  norm_num [Nat.cast_mul]
  nlinarith [show (m : ℝ) ≤ 4 * n by exact_mod_cast hhi]

private lemma putnam_1997_b1_term_fourth
    (n m : ℕ) (hn : 0 < n) (hlo : 4 * n < m) (hhi : m < 6 * n) :
    putnam_1997_b1_term n m = ((6 * n - m : ℕ) : ℝ) / (6 * n) := by
  rw [putnam_1997_b1_term]
  rw [show dist_to_int ((m : ℝ) / (6 * n)) =
      ((min (m % (6 * n)) (6 * n - m % (6 * n)) : ℕ) : ℝ) / (6 * n) by
        simpa [Nat.cast_mul] using putnam_1997_b1_dist_to_int_nat_div m (6 * n)]
  rw [show dist_to_int ((m : ℝ) / (3 * n)) =
      ((min (m % (3 * n)) (3 * n - m % (3 * n)) : ℕ) : ℝ) / (3 * n) by
        simpa [Nat.cast_mul] using putnam_1997_b1_dist_to_int_nat_div m (3 * n)]
  rw [Nat.mod_eq_of_lt hhi]
  have hmin6 : min m (6 * n - m) = 6 * n - m := by
    apply Nat.min_eq_right
    omega
  rw [hmin6]
  apply min_eq_left
  have hmod3 : m % (3 * n) = m - 3 * n := by
    rw [Nat.mod_eq_sub_mod (by omega : m ≥ 3 * n)]
    exact Nat.mod_eq_of_lt (by omega : m - 3 * n < 3 * n)
  rw [hmod3]
  have hden6 : (0 : ℝ) < 6 * (n : ℝ) := by positivity
  have hden3 : (0 : ℝ) < 3 * (n : ℝ) := by positivity
  rw [div_le_div_iff₀ hden6 hden3]
  have hmin_ge :
      ((6 * n - m : ℕ) : ℝ) / 2 ≤
        ((min (m - 3 * n) (3 * n - (m - 3 * n)) : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    apply le_min
    · rw [Nat.cast_sub (by omega : m ≤ 6 * n),
        Nat.cast_sub (by omega : 3 * n ≤ m)]
      norm_num [Nat.cast_mul]
      nlinarith [show (4 * (n : ℝ)) ≤ m by exact_mod_cast le_of_lt hlo]
    · have htail : 3 * n - (m - 3 * n) = 6 * n - m := by omega
      rw [htail]
      have hnonneg : (0 : ℝ) ≤ (6 * n - m : ℕ) := by
        exact_mod_cast Nat.zero_le (6 * n - m)
      nlinarith
  nlinarith [hmin_ge, show (0 : ℝ) < n by exact_mod_cast hn]

private lemma putnam_1997_b1_real_sum_range_id (N : ℕ) :
    (∑ k ∈ Finset.range N, (k : ℝ)) =
      (N : ℝ) * (N - 1 : ℕ) / 2 := by
  have h := Finset.sum_range_id_mul_two N
  have hcast :
      (((∑ k ∈ Finset.range N, k) * 2 : ℕ) : ℝ) =
        ((N * (N - 1) : ℕ) : ℝ) := by
    exact_mod_cast h
  norm_num [Nat.cast_sum, Nat.cast_mul] at hcast
  nlinarith

private lemma putnam_1997_b1_sum_first_num (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ Finset.Ico 1 (2 * n + 1), (m : ℝ)) =
      (n : ℝ) * (2 * n + 1 : ℕ) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_add_distrib]
  simp [putnam_1997_b1_real_sum_range_id, Finset.sum_const, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
  norm_num [Nat.cast_mul]
  ring

private lemma putnam_1997_b1_sum_second_num (n : ℕ) :
    (∑ m ∈ Finset.Ico (2 * n + 1) (3 * n + 1),
      ((3 * n - m : ℕ) : ℝ)) =
      (n : ℝ) * (n - 1 : ℕ) / 2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hlen : 3 * n + 1 - (2 * n + 1) = n := by omega
  rw [hlen]
  have hconv :
      (∑ x ∈ Finset.range n,
        ((3 * n - (2 * n + 1 + x) : ℕ) : ℝ)) =
        ∑ x ∈ Finset.range n, ((n - 1 - x : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    congr 1
    omega
  rw [hconv]
  rw [Finset.sum_range_reflect (fun x : ℕ => (x : ℝ)) n]
  exact putnam_1997_b1_real_sum_range_id n

private lemma putnam_1997_b1_sum_third_num (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ Finset.Ico (3 * n + 1) (4 * n + 1),
      ((m - 3 * n : ℕ) : ℝ)) =
      (n : ℝ) * (n + 1 : ℕ) / 2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hlen : 4 * n + 1 - (3 * n + 1) = n := by omega
  rw [hlen]
  have hconv :
      (∑ x ∈ Finset.range n,
        (((3 * n + 1 + x) - 3 * n : ℕ) : ℝ)) =
        ∑ x ∈ Finset.range n, ((x + 1 : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    congr 1
    omega
  rw [hconv]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_add_distrib]
  simp [putnam_1997_b1_real_sum_range_id, Finset.sum_const, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : 1 ≤ n)]
  ring

private lemma putnam_1997_b1_sum_fourth_num (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ Finset.Ico (4 * n + 1) (6 * n),
      ((6 * n - m : ℕ) : ℝ)) =
      (n : ℝ) * (2 * n - 1 : ℕ) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hlen : 6 * n - (4 * n + 1) = 2 * n - 1 := by omega
  rw [hlen]
  have hconv :
      (∑ x ∈ Finset.range (2 * n - 1),
        ((6 * n - (4 * n + 1 + x) : ℕ) : ℝ)) =
        ∑ x ∈ Finset.range (2 * n - 1), (((2 * n - 1) - x : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    congr 1
    omega
  rw [hconv]
  have hto_reflect :
      (∑ x ∈ Finset.range (2 * n - 1), (((2 * n - 1) - x : ℕ) : ℝ)) =
        ∑ x ∈ Finset.range (2 * n - 1),
          ((((2 * n - 1) - 1 - x : ℕ) : ℝ) + 1) := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    have hnat : (2 * n - 1) - x = (2 * n - 1) - 1 - x + 1 := by
      have hxlt : x < 2 * n - 1 := Finset.mem_range.mp hx
      omega
    calc
      (((2 * n - 1) - x : ℕ) : ℝ) =
          (((2 * n - 1) - 1 - x + 1 : ℕ) : ℝ) := by rw [hnat]
      _ = (((2 * n - 1) - 1 - x : ℕ) : ℝ) + 1 := by
          norm_num [Nat.cast_add]
  rw [hto_reflect]
  have href :=
    Finset.sum_range_reflect (fun x : ℕ => ((x + 1 : ℕ) : ℝ)) (2 * n - 1)
  simp only [Nat.cast_add, Nat.cast_one] at href
  rw [href]
  rw [Finset.sum_add_distrib]
  simp [putnam_1997_b1_real_sum_range_id, Finset.sum_const, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * n),
    Nat.cast_sub (by omega : 1 ≤ 2 * n - 1)]
  norm_num [Nat.cast_mul]
  have hcastB : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    norm_num [Nat.cast_mul]
  rw [hcastB]
  ring_nf

private lemma putnam_1997_b1_sum_first (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ Finset.Ico 1 (2 * n + 1), putnam_1997_b1_term n m) =
      ((2 * n + 1 : ℕ) : ℝ) / 6 := by
  have hterm :
      (∑ m ∈ Finset.Ico 1 (2 * n + 1), putnam_1997_b1_term n m) =
        ∑ m ∈ Finset.Ico 1 (2 * n + 1), (m : ℝ) / (6 * n) := by
    refine Finset.sum_congr rfl ?_
    intro m hm
    exact putnam_1997_b1_term_first n m hn (by
      have hm' := Finset.mem_Ico.mp hm
      omega)
  rw [hterm, ← Finset.sum_div, putnam_1997_b1_sum_first_num n hn]
  field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast ne_of_gt hn]

private lemma putnam_1997_b1_sum_second (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ Finset.Ico (2 * n + 1) (3 * n + 1), putnam_1997_b1_term n m) =
      ((n - 1 : ℕ) : ℝ) / 6 := by
  have hterm :
      (∑ m ∈ Finset.Ico (2 * n + 1) (3 * n + 1), putnam_1997_b1_term n m) =
        ∑ m ∈ Finset.Ico (2 * n + 1) (3 * n + 1),
          ((3 * n - m : ℕ) : ℝ) / (3 * n) := by
    refine Finset.sum_congr rfl ?_
    intro m hm
    have hm' := Finset.mem_Ico.mp hm
    exact putnam_1997_b1_term_second n m hn (by omega) (by omega)
  rw [hterm, ← Finset.sum_div, putnam_1997_b1_sum_second_num n]
  field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast ne_of_gt hn]
  ring

private lemma putnam_1997_b1_sum_third (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ Finset.Ico (3 * n + 1) (4 * n + 1), putnam_1997_b1_term n m) =
      ((n + 1 : ℕ) : ℝ) / 6 := by
  have hterm :
      (∑ m ∈ Finset.Ico (3 * n + 1) (4 * n + 1), putnam_1997_b1_term n m) =
        ∑ m ∈ Finset.Ico (3 * n + 1) (4 * n + 1),
          ((m - 3 * n : ℕ) : ℝ) / (3 * n) := by
    refine Finset.sum_congr rfl ?_
    intro m hm
    have hm' := Finset.mem_Ico.mp hm
    exact putnam_1997_b1_term_third n m hn (by omega) (by omega)
  rw [hterm, ← Finset.sum_div, putnam_1997_b1_sum_third_num n hn]
  field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast ne_of_gt hn]
  norm_num [Nat.cast_add]

private lemma putnam_1997_b1_sum_fourth (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ Finset.Ico (4 * n + 1) (6 * n), putnam_1997_b1_term n m) =
      ((2 * n - 1 : ℕ) : ℝ) / 6 := by
  have hterm :
      (∑ m ∈ Finset.Ico (4 * n + 1) (6 * n), putnam_1997_b1_term n m) =
        ∑ m ∈ Finset.Ico (4 * n + 1) (6 * n),
          ((6 * n - m : ℕ) : ℝ) / (6 * n) := by
    refine Finset.sum_congr rfl ?_
    intro m hm
    have hm' := Finset.mem_Ico.mp hm
    exact putnam_1997_b1_term_fourth n m hn (by omega) (by omega)
  rw [hterm, ← Finset.sum_div, putnam_1997_b1_sum_fourth_num n hn]
  field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast ne_of_gt hn]

private lemma putnam_1997_b1_sum (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ Finset.Icc 1 (6 * n - 1), putnam_1997_b1_term n m) = (n : ℝ) := by
  have hIcc : Finset.Icc 1 (6 * n - 1) = Finset.Ico 1 (6 * n) := by
    ext m
    simp
    omega
  rw [hIcc]
  calc
    (∑ m ∈ Finset.Ico 1 (6 * n), putnam_1997_b1_term n m)
        = (∑ m ∈ Finset.Ico 1 (4 * n + 1), putnam_1997_b1_term n m) +
          ∑ m ∈ Finset.Ico (4 * n + 1) (6 * n), putnam_1997_b1_term n m := by
            exact (Finset.sum_Ico_consecutive (fun m => putnam_1997_b1_term n m)
              (by omega : 1 ≤ 4 * n + 1) (by omega : 4 * n + 1 ≤ 6 * n)).symm
    _ = ((∑ m ∈ Finset.Ico 1 (3 * n + 1), putnam_1997_b1_term n m) +
          ∑ m ∈ Finset.Ico (3 * n + 1) (4 * n + 1), putnam_1997_b1_term n m) +
          ∑ m ∈ Finset.Ico (4 * n + 1) (6 * n), putnam_1997_b1_term n m := by
            rw [← Finset.sum_Ico_consecutive (fun m => putnam_1997_b1_term n m)
              (by omega : 1 ≤ 3 * n + 1) (by omega : 3 * n + 1 ≤ 4 * n + 1)]
    _ = (((∑ m ∈ Finset.Ico 1 (2 * n + 1), putnam_1997_b1_term n m) +
          ∑ m ∈ Finset.Ico (2 * n + 1) (3 * n + 1), putnam_1997_b1_term n m) +
          ∑ m ∈ Finset.Ico (3 * n + 1) (4 * n + 1), putnam_1997_b1_term n m) +
          ∑ m ∈ Finset.Ico (4 * n + 1) (6 * n), putnam_1997_b1_term n m := by
            rw [← Finset.sum_Ico_consecutive (fun m => putnam_1997_b1_term n m)
              (by omega : 1 ≤ 2 * n + 1) (by omega : 2 * n + 1 ≤ 3 * n + 1)]
    _ = (n : ℝ) := by
      rw [putnam_1997_b1_sum_first n hn, putnam_1997_b1_sum_second n hn,
        putnam_1997_b1_sum_third n hn, putnam_1997_b1_sum_fourth n hn]
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ 2 * n)]
      norm_num [Nat.cast_mul, Nat.cast_add]
      ring

/--
Let $\{x\}$ denote the distance between the real number $x$ and the nearest integer.  For each positive integer $n$, evaluate \[F_n=\sum_{m=1}^{6n-1} \min(\{\frac{m}{6n}\},\{\frac{m}{3n}\}).\] (Here $\min(a,b)$ denotes the minimum of $a$ and $b$.)
-/
theorem putnam_1997_b1
(F : ℕ → ℝ)
(hF : F = fun (n : ℕ) => ∑ m ∈ Finset.Icc 1 (6 * n - 1), min (dist_to_int (m/(6*n)) ) (dist_to_int (m/(3*n))))
: ∀ n, n > 0 → F n = putnam_1997_b1_solution n :=
by
  intro n hn
  rw [hF, putnam_1997_b1_solution]
  simpa [putnam_1997_b1_term] using putnam_1997_b1_sum n hn
