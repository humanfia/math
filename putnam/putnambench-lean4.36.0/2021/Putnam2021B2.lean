import Mathlib

open Filter Topology

private lemma putnam_2021_b2_rpow_nat_inv_pnat (x : ℝ) (n : ℕ+) (hx : 0 ≤ x) :
    (x ^ (n : ℕ) : ℝ) ^ (1 / (n : ℝ)) = x := by
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul hx]
  have hn : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn]
  rw [Real.rpow_one]

private lemma putnam_2021_b2_pow_two_step (N : ℕ) :
    ((2 : ℝ) ^ (N + 1)) ^ N * 4 ^ (N + 1) =
      (2 ^ (N + 2) : ℝ) ^ (N + 1) := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
  conv_lhs =>
    rw [← pow_mul]
    rw [← pow_mul]
  conv_rhs =>
    rw [← pow_mul]
  rw [← pow_add]
  congr 1
  ring_nf

private lemma putnam_2021_b2_prod_four_nat (N : ℕ) :
    (∏ k ∈ Finset.Icc 1 N, ((4 : ℝ) ^ k)) = ((2 : ℝ) ^ (N + 1)) ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      rw [Finset.prod_Icc_succ_top]
      · rw [ih]
        exact putnam_2021_b2_pow_two_step N
      · omega

private lemma putnam_2021_b2_prod_four_pnat (n : ℕ+) :
    (∏ k ∈ Finset.Icc (1 : ℕ+) n, ((4 : ℝ) ^ (k : ℕ))) =
      ((2 : ℝ) ^ ((n : ℕ) + 1)) ^ (n : ℕ) := by
  rw [PNat.Icc_eq_finset_subtype]
  calc
    (∏ k ∈ Finset.subtype (fun n : ℕ => 0 < n) (Finset.Icc 1 (n : ℕ)),
        (4 : ℝ) ^ (k : ℕ))
        = ∏ k ∈ Finset.Icc 1 (n : ℕ), (4 : ℝ) ^ k := by
          simpa using (Finset.prod_subtype_of_mem (s := Finset.Icc 1 (n : ℕ))
            (p := fun n : ℕ => 0 < n) (f := fun k : ℕ => (4 : ℝ) ^ k) (by
              intro x hx
              exact (Finset.mem_Icc.mp hx).1))
    _ = ((2 : ℝ) ^ ((n : ℕ) + 1)) ^ (n : ℕ) :=
          putnam_2021_b2_prod_four_nat (n : ℕ)

private lemma putnam_2021_b2_prod_four_root_pnat (n : ℕ+) :
    ((∏ k ∈ Finset.Icc (1 : ℕ+) n, ((4 : ℝ) ^ (k : ℕ))) ^ (1 / (n : ℝ)) : ℝ) =
      (2 : ℝ) ^ ((n : ℕ) + 1) := by
  rw [putnam_2021_b2_prod_four_pnat]
  exact putnam_2021_b2_rpow_nat_inv_pnat ((2 : ℝ) ^ ((n : ℕ) + 1)) n (by positivity)

private lemma putnam_2021_b2_amgm_scaled {a : ℕ+ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (n : ℕ+) :
    ((∏ k ∈ Finset.Icc (1 : ℕ+) n, a k) ^ (1 / (n : ℝ))) *
        (2 : ℝ) ^ ((n : ℕ) + 1) ≤
      (∑ k ∈ Finset.Icc (1 : ℕ+) n, a k * (4 : ℝ) ^ (k : ℕ)) / (n : ℝ) := by
  let s : Finset ℕ+ := Finset.Icc 1 n
  have hsumw : (∑ k ∈ s, (1 : ℝ)) = (n : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (s.card : ℝ) = (n : ℝ) := by
      dsimp [s]
      rw [PNat.card_Icc]
      norm_num
    rw [hcard]
    ring
  have hpossum : 0 < ∑ k ∈ s, (1 : ℝ) := by
    rw [hsumw]
    positivity
  have hamgm := Real.geom_mean_le_arith_mean s (fun _ : ℕ+ => (1 : ℝ))
      (fun k : ℕ+ => a k * (4 : ℝ) ^ (k : ℕ))
      (by intro k hk; norm_num) hpossum
      (by intro k hk; exact mul_nonneg (ha k) (by positivity))
  simp only [Real.rpow_one, one_mul] at hamgm
  have hleft :
      (∏ k ∈ s, (a k * (4 : ℝ) ^ (k : ℕ))) ^ (∑ k ∈ s, (1 : ℝ))⁻¹ =
        ((∏ k ∈ s, a k) ^ (1 / (n : ℝ))) * (2 : ℝ) ^ ((n : ℕ) + 1) := by
    rw [hsumw]
    rw [inv_eq_one_div]
    change (∏ k ∈ s, (a k * (4 : ℝ) ^ (k : ℕ))) ^ (1 / (n : ℝ)) =
      ((∏ k ∈ s, a k) ^ (1 / (n : ℝ))) * (2 : ℝ) ^ ((n : ℕ) + 1)
    rw [Finset.prod_mul_distrib]
    rw [Real.mul_rpow]
    · rw [putnam_2021_b2_prod_four_root_pnat]
    · exact Finset.prod_nonneg fun k hk => ha k
    · exact Finset.prod_nonneg fun k hk => by positivity
  have hright :
      (∑ k ∈ s, a k * (4 : ℝ) ^ (k : ℕ)) / (∑ k ∈ s, (1 : ℝ)) =
        (∑ k ∈ Finset.Icc (1 : ℕ+) n, a k * (4 : ℝ) ^ (k : ℕ)) / (n : ℝ) := by
    rw [hsumw]
  rw [hleft, hright] at hamgm
  simpa [s] using hamgm

private lemma putnam_2021_b2_term_le_bound {a : ℕ+ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (n : ℕ+) :
    ((n : ℝ) / 2 ^ (n : ℕ)) *
        (∏ k ∈ Finset.Icc (1 : ℕ+) n, a k) ^ (1 / (n : ℝ)) ≤
      (∑ k ∈ Finset.Icc (1 : ℕ+) n, a k * (4 : ℝ) ^ (k : ℕ)) /
        2 ^ (2 * (n : ℕ) + 1) := by
  let G := (∏ k ∈ Finset.Icc (1 : ℕ+) n, a k) ^ (1 / (n : ℝ))
  let A := ∑ k ∈ Finset.Icc (1 : ℕ+) n, a k * (4 : ℝ) ^ (k : ℕ)
  have h := putnam_2021_b2_amgm_scaled ha n
  change G * (2 : ℝ) ^ ((n : ℕ) + 1) ≤ A / (n : ℝ) at h
  have hnpos : 0 < (n : ℝ) := by positivity
  have hBpos : 0 < (2 : ℝ) ^ ((n : ℕ) + 1) := by positivity
  have hGle : G ≤ A / ((n : ℝ) * (2 : ℝ) ^ ((n : ℕ) + 1)) := by
    rw [le_div_iff₀ (mul_pos hnpos hBpos)]
    have hmul : G * (2 : ℝ) ^ ((n : ℕ) + 1) * (n : ℝ) ≤ A := by
      exact (le_div_iff₀ hnpos).mp h
    nlinarith
  have hnonneg : 0 ≤ (n : ℝ) / 2 ^ (n : ℕ) := by positivity
  calc
    ((n : ℝ) / 2 ^ (n : ℕ)) * G
        ≤ ((n : ℝ) / 2 ^ (n : ℕ)) *
            (A / ((n : ℝ) * (2 : ℝ) ^ ((n : ℕ) + 1))) := by
          exact mul_le_mul_of_nonneg_left hGle hnonneg
    _ = A / 2 ^ (2 * (n : ℕ) + 1) := by
      have hnne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hnne, pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
      ring_nf

private lemma putnam_2021_b2_geom_majorant_eq (K m : ℕ) :
    (4 : ℝ) ^ K / 2 ^ (2 * m + 1) = (4 : ℝ)^K / 2 * (4^m : ℝ)⁻¹ := by
  field_simp [pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0),
    pow_ne_zero _ (by norm_num : (4:ℝ) ≠ 0)]
  rw [show (4 : ℝ) ^ m = 2 ^ (2 * m) by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    rw [pow_mul]]
  rw [show (2 : ℝ) * 2 ^ (2 * m) = 2 ^ (2 * m + 1) by
    rw [pow_succ']]

private lemma putnam_2021_b2_geom_shift_eq (i K : ℕ) :
    (4 : ℝ)^K / 2 ^ (2 * (i + K) + 1) = (1 / 2 : ℝ) * ((1 : ℝ) / 4) ^ i := by
  rw [show ((1 : ℝ) / 4) ^ i = (4 ^ i : ℝ)⁻¹ by
    rw [div_eq_mul_inv, one_mul, inv_pow]]
  field_simp [pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0),
    pow_ne_zero _ (by norm_num : (4:ℝ) ≠ 0)]
  rw [show (4 : ℝ) ^ i = 2 ^ (2 * i) by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    rw [pow_mul]]
  rw [show (4 : ℝ) ^ K = 2 ^ (2 * K) by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    rw [pow_mul]]
  rw [mul_assoc]
  rw [show (2 : ℝ) * 2 ^ (2 * i) = 2 ^ (2 * i + 1) by
    rw [pow_succ']]
  rw [← pow_add]
  congr 1
  ring_nf

private lemma putnam_2021_b2_geom_tail_coeff_nat (K : ℕ) :
    (∑' m : ℕ, if K ≤ m then (4 : ℝ) ^ K / 2 ^ (2 * m + 1) else 0) =
      (2 : ℝ) / 3 := by
  let f : ℕ → ℝ := fun m =>
    if K ≤ m then (4 : ℝ) ^ K / 2 ^ (2 * m + 1) else 0
  have hs : Summable f := by
    unfold f
    refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) ?_
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num : (1:ℝ)/4 < 1)).mul_left ((4:ℝ)^K / 2))
    intro m
    by_cases hm : K ≤ m
    · simp [hm]
      rw [putnam_2021_b2_geom_majorant_eq]
    · simp [hm]
  have hsum := hs.sum_add_tsum_nat_add K
  have hfinite : (∑ i ∈ Finset.range K, f i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    unfold f
    have hi' : i < K := Finset.mem_range.mp hi
    have hik : ¬ K ≤ i := by omega
    simp [hik]
  have hshift :
      (∑' i : ℕ, f (i + K)) =
        (∑' i : ℕ, (1 / 2 : ℝ) * ((1 : ℝ) / 4) ^ i) := by
    apply tsum_congr
    intro i
    unfold f
    simp
    simpa [div_eq_mul_inv, inv_pow] using putnam_2021_b2_geom_shift_eq i K
  calc
    (∑' m : ℕ, f m) = ∑' i : ℕ, f (i + K) := by
      have := hsum
      rw [hfinite, zero_add] at this
      exact this.symm
    _ = ∑' i : ℕ, (1 / 2 : ℝ) * ((1 : ℝ) / 4) ^ i := hshift
    _ = (1 / 2 : ℝ) * ∑' i : ℕ, ((1 : ℝ) / 4) ^ i := by rw [tsum_mul_left]
    _ = (2 : ℝ) / 3 := by
      rw [tsum_geometric_of_lt_one] <;> norm_num

private lemma putnam_2021_b2_geom_tail_coeff_pnat (k : ℕ+) :
    (∑' n : ℕ+, if k ≤ n then (4 : ℝ) ^ (k : ℕ) / 2 ^ (2 * (n : ℕ) + 1) else 0) =
      (2 : ℝ) / 3 := by
  let f : ℕ → ℝ := fun n =>
    if (k : ℕ) ≤ n then (4 : ℝ) ^ (k : ℕ) / 2 ^ (2 * n + 1) else 0
  have hs : Summable f := by
    unfold f
    refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) ?_
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num : (1:ℝ)/4 < 1)).mul_left ((4:ℝ)^(k:ℕ) / 2))
    intro m
    by_cases hm : (k : ℕ) ≤ m
    · simp [hm]
      rw [putnam_2021_b2_geom_majorant_eq]
    · simp [hm]
  have hbridge := tsum_zero_pnat_eq_tsum_nat (G := ℝ) (f := f) hs
  have hf0 : f 0 = 0 := by
    unfold f
    have hk0 : ¬ (k : ℕ) ≤ 0 := by exact not_le.mpr k.pos
    simp [hk0]
  have hpnat :
      (∑' n : ℕ+, if k ≤ n then (4 : ℝ) ^ (k : ℕ) / 2 ^ (2 * (n : ℕ) + 1) else 0) =
        ∑' n : ℕ+, f (n : ℕ) := by
    apply tsum_congr
    intro n
    unfold f
    simp
  rw [hpnat]
  have hnat := putnam_2021_b2_geom_tail_coeff_nat (k : ℕ)
  rw [hf0, zero_add] at hbridge
  exact hbridge.trans hnat

private lemma putnam_2021_b2_tail_summable_pnat (k : ℕ+) :
    Summable fun n : ℕ+ =>
      if k ≤ n then (4 : ℝ) ^ (k : ℕ) / 2 ^ (2 * (n : ℕ) + 1) else 0 := by
  by_contra h
  have hz := tsum_eq_zero_of_not_summable h
  have hsum := putnam_2021_b2_geom_tail_coeff_pnat k
  rw [hz] at hsum
  norm_num at hsum

private lemma putnam_2021_b2_bound {a : ℕ+ → ℝ} (hsum : ∑' k, a k = 1)
    (ha : ∀ k, 0 ≤ a k) :
    (∑' n : ℕ+, ((n : ℝ) / 2 ^ (n : ℕ)) *
      (∏ k ∈ Finset.Icc (1 : ℕ+) n, a k) ^ (1 / (n : ℝ))) ≤ (2 : ℝ) / 3 := by
  let T : ℕ+ → ℝ := fun n => ((n : ℝ) / 2 ^ (n : ℕ)) *
      (∏ k ∈ Finset.Icc (1 : ℕ+) n, a k) ^ (1 / (n : ℝ))
  let B : ℕ+ → ℝ := fun n =>
      (∑ k ∈ Finset.Icc (1 : ℕ+) n, a k * (4 : ℝ) ^ (k : ℕ)) /
        2 ^ (2 * (n : ℕ) + 1)
  let D : ℕ+ × ℕ+ → ℝ := fun p =>
      if p.1 ≤ p.2 then a p.1 * ((4 : ℝ) ^ (p.1 : ℕ) /
        2 ^ (2 * (p.2 : ℕ) + 1)) else 0
  have hasum : Summable a := by
    by_contra h
    have hz := tsum_eq_zero_of_not_summable h
    rw [hz] at hsum
    norm_num at hsum
  have hD_nonneg : ∀ p, 0 ≤ D p := by
    intro p
    dsimp [D]
    split_ifs
    · exact mul_nonneg (ha p.1) (by positivity)
    · norm_num
  have hcol_summ : ∀ k : ℕ+, Summable fun n : ℕ+ => D (k, n) := by
    intro k
    have ht := putnam_2021_b2_tail_summable_pnat k
    have hmul := ht.mul_left (a k)
    refine hmul.congr ?_
    intro n
    dsimp [D]
    by_cases hkn : k ≤ n
    · simp [hkn]
    · simp [hkn]
  have hcol_sum : ∀ k : ℕ+, (∑' n : ℕ+, D (k, n)) = a k * ((2 : ℝ) / 3) := by
    intro k
    calc
      (∑' n : ℕ+, D (k, n)) =
          ∑' n : ℕ+, a k *
            (if k ≤ n then (4 : ℝ) ^ (k : ℕ) / 2 ^ (2 * (n : ℕ) + 1) else 0) := by
        apply tsum_congr
        intro n
        dsimp [D]
        by_cases hkn : k ≤ n
        · simp [hkn]
        · simp [hkn]
      _ = a k *
          (∑' n : ℕ+, if k ≤ n then (4 : ℝ) ^ (k : ℕ) /
            2 ^ (2 * (n : ℕ) + 1) else 0) := by
        rw [tsum_mul_left]
      _ = a k * ((2 : ℝ) / 3) := by rw [putnam_2021_b2_geom_tail_coeff_pnat]
  have hcol_total_summ : Summable fun k : ℕ+ => ∑' n : ℕ+, D (k, n) := by
    have hmul : Summable fun k : ℕ+ => a k * ((2 : ℝ) / 3) :=
      hasum.mul_right ((2 : ℝ) / 3)
    refine hmul.congr ?_
    intro k
    exact (hcol_sum k).symm
  have hD_summ : Summable D := by
    exact (summable_prod_of_nonneg (f := D) hD_nonneg).2 ⟨hcol_summ, hcol_total_summ⟩
  have hrow_sum : ∀ n : ℕ+, (∑' k : ℕ+, D (k, n)) = B n := by
    intro n
    dsimp [B]
    rw [tsum_eq_sum (s := Finset.Icc (1 : ℕ+) n)]
    · calc
        (∑ k ∈ Finset.Icc (1 : ℕ+) n, D (k, n))
            = ∑ k ∈ Finset.Icc (1 : ℕ+) n,
                (a k * (4 : ℝ) ^ (k : ℕ)) / 2 ^ (2 * (n : ℕ) + 1) := by
              apply Finset.sum_congr rfl
              intro k hk
              have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
              dsimp [D]
              simp [hkn, div_eq_mul_inv, mul_assoc]
        _ = (∑ k ∈ Finset.Icc (1 : ℕ+) n, a k * (4 : ℝ) ^ (k : ℕ)) /
              2 ^ (2 * (n : ℕ) + 1) := by
              rw [Finset.sum_div]
    · intro k hk
      dsimp [D]
      have hnot : ¬ k ≤ n := by
        intro hkn
        exact hk (Finset.mem_Icc.mpr ⟨PNat.one_le k, hkn⟩)
      simp [hnot]
  have hD_swap_summ : Summable fun p : ℕ+ × ℕ+ => D (p.2, p.1) := by
    simpa [Function.comp_def] using! (Equiv.prodComm ℕ+ ℕ+).summable_iff.mpr hD_summ
  have hB_summ : Summable B := by
    have hrows := hD_swap_summ.prod
    refine hrows.congr ?_
    intro n
    exact (hrow_sum n)
  have hB_tsum : (∑' n : ℕ+, B n) = (2 : ℝ) / 3 := by
    calc
      (∑' n : ℕ+, B n) = ∑' n : ℕ+, ∑' k : ℕ+, D (k, n) := by
        apply tsum_congr
        intro n
        exact (hrow_sum n).symm
      _ = ∑' k : ℕ+, ∑' n : ℕ+, D (k, n) := by
        exact Summable.tsum_comm hD_summ
      _ = ∑' k : ℕ+, a k * ((2 : ℝ) / 3) := by
        apply tsum_congr
        intro k
        exact hcol_sum k
      _ = (∑' k : ℕ+, a k) * ((2 : ℝ) / 3) := by
        rw [tsum_mul_right]
      _ = (2 : ℝ) / 3 := by
        rw [hsum]
        norm_num
  have hT_nonneg : ∀ n, 0 ≤ T n := by
    intro n
    dsimp [T]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Finset.prod_nonneg fun k hk => ha k) _)
  have hTB : ∀ n, T n ≤ B n := by
    intro n
    dsimp [T, B]
    exact putnam_2021_b2_term_le_bound ha n
  have hT_summ : Summable T := Summable.of_nonneg_of_le hT_nonneg hTB hB_summ
  calc
    (∑' n : ℕ+, ((n : ℝ) / 2 ^ (n : ℕ)) *
      (∏ k ∈ Finset.Icc (1 : ℕ+) n, a k) ^ (1 / (n : ℝ))) = ∑' n : ℕ+, T n := rfl
    _ ≤ ∑' n : ℕ+, B n := hT_summ.tsum_le_tsum hTB hB_summ
    _ = (2 : ℝ) / 3 := hB_tsum

private lemma putnam_2021_b2_prod_extremal_nat (N : ℕ) :
    (∏ k ∈ Finset.Icc 1 N, ((3 : ℝ) / 4 ^ k)) =
      ((3 : ℝ) / 2 ^ (N + 1)) ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      rw [Finset.prod_Icc_succ_top]
      · rw [ih]
        rw [div_pow, div_pow]
        calc
          3 ^ N / (2 ^ (N + 1)) ^ N * (3 / 4 ^ (N + 1))
              = 3 ^ (N + 1) /
                  (((2 : ℝ) ^ (N + 1)) ^ N * 4 ^ (N + 1)) := by
                rw [pow_succ']
                field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0),
                  pow_ne_zero _ (by norm_num : (4 : ℝ) ≠ 0)]
                ring
          _ = 3 ^ (N + 1) / (2 ^ (N + 2) : ℝ) ^ (N + 1) := by
                rw [putnam_2021_b2_pow_two_step N]
      · omega

private lemma putnam_2021_b2_prod_extremal_pnat (n : ℕ+) :
    (∏ k ∈ Finset.Icc (1 : ℕ+) n, ((3 : ℝ) / 4 ^ (k : ℕ))) =
      ((3 : ℝ) / 2 ^ ((n : ℕ) + 1)) ^ (n : ℕ) := by
  rw [PNat.Icc_eq_finset_subtype]
  calc
    (∏ k ∈ Finset.subtype (fun n : ℕ => 0 < n) (Finset.Icc 1 (n : ℕ)),
        (3 : ℝ) / 4 ^ (k : ℕ))
        = ∏ k ∈ Finset.Icc 1 (n : ℕ), (3 : ℝ) / 4 ^ k := by
          simpa using (Finset.prod_subtype_of_mem (s := Finset.Icc 1 (n : ℕ))
            (p := fun n : ℕ => 0 < n) (f := fun k : ℕ => (3 : ℝ) / 4 ^ k) (by
              intro x hx
              exact (Finset.mem_Icc.mp hx).1))
    _ = ((3 : ℝ) / 2 ^ ((n : ℕ) + 1)) ^ (n : ℕ) :=
          putnam_2021_b2_prod_extremal_nat (n : ℕ)

private lemma putnam_2021_b2_prod_extremal_root (n : ℕ+) :
    ((∏ k ∈ Finset.Icc (1 : ℕ+) n, ((3 : ℝ) / 4 ^ (k : ℕ))) ^ (1 / (n : ℝ)) : ℝ) =
      (3 : ℝ) / 2 ^ ((n : ℕ) + 1) := by
  rw [putnam_2021_b2_prod_extremal_pnat]
  exact putnam_2021_b2_rpow_nat_inv_pnat ((3 : ℝ) / 2 ^ ((n : ℕ) + 1)) n
    (by positivity)

private lemma putnam_2021_b2_extremal_sum_term (m : ℕ) :
    (3 : ℝ) / 4 ^ (m + 1) = ((3 : ℝ) / 4) * ((1 : ℝ) / 4) ^ m := by
  field_simp [pow_ne_zero _ (by norm_num : (4 : ℝ) ≠ 0)]
  symm
  calc
    4 ^ (m + 1) * ((1 : ℝ) / 4) ^ m = (4 * 4 ^ m) * ((1 : ℝ) / 4) ^ m := by
      rw [pow_succ']
    _ = 4 * (4 ^ m * ((1 : ℝ) / 4) ^ m) := by ring
    _ = 4 * 1 := by
      rw [show 4 ^ m * ((1 : ℝ) / 4) ^ m = 1 by
        rw [← mul_pow]
        norm_num]
    _ = 4 := by ring

private lemma putnam_2021_b2_tsum_extremal :
    (∑' n : ℕ+, (3 : ℝ) / 4 ^ (n : ℕ)) = 1 := by
  rw [← (OrderIso.pnatIsoNat.symm.toEquiv.tsum_eq
    (fun n : ℕ+ => (3 : ℝ) / 4 ^ (n : ℕ)))]
  have hgeom : (∑' m : ℕ, ((1 : ℝ) / 4) ^ m) = 4 / 3 := by
    rw [tsum_geometric_of_lt_one] <;> norm_num
  calc
    (∑' m : ℕ, (3 : ℝ) /
        4 ^ ((OrderIso.pnatIsoNat.symm.toEquiv m : ℕ+):ℕ))
        = ∑' m : ℕ, (3 : ℝ) / 4 ^ (m + 1) := by
          apply tsum_congr
          intro m
          simp [OrderIso.pnatIsoNat_symm_apply]
    _ = ∑' m : ℕ, ((3 : ℝ) / 4) * ((1 : ℝ) / 4) ^ m := by
          apply tsum_congr
          exact putnam_2021_b2_extremal_sum_term
    _ = ((3 : ℝ) / 4) * ∑' m : ℕ, ((1 : ℝ) / 4) ^ m := by
          rw [tsum_mul_left]
    _ = 1 := by
          rw [hgeom]
          norm_num

private lemma putnam_2021_b2_objective_term (m : ℕ) :
    (((m + 1 : ℕ) : ℝ) / 2 ^ (m + 1)) * (3 / 2 ^ (m + 2) : ℝ) =
      (3 / 2 : ℝ) * (((m + 1 : ℕ) : ℝ) * ((1 : ℝ) / 4) ^ (m + 1)) := by
  field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0),
    pow_ne_zero _ (by norm_num : (4 : ℝ) ≠ 0)]
  rw [show ((1 : ℝ) / 4) ^ (m + 1) = (4 ^ (m + 1) : ℝ)⁻¹ by
    rw [div_eq_mul_inv, one_mul, inv_pow]]
  rw [eq_comm]
  rw [mul_inv_eq_iff_eq_mul₀]
  · rw [show (4 : ℝ) ^ (m + 1) = 2 ^ (2 * (m + 1)) by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      rw [pow_mul]]
    rw [← pow_add]
    rw [show (2 : ℝ) * 2 ^ (2 * (m + 1)) = 2 ^ (2 * (m + 1) + 1) by
      rw [pow_succ]
      ring]
    congr 1
    ring_nf
  · positivity

private lemma putnam_2021_b2_shifted_geom :
    (∑' m : ℕ, (((m + 1 : ℕ) : ℝ) * ((1 : ℝ) / 4) ^ (m + 1))) =
      (4 : ℝ) / 9 := by
  have hsumm : Summable fun m : ℕ => (m : ℝ) * ((1 : ℝ) / 4) ^ m := by
    exact (hasSum_coe_mul_geometric_of_norm_lt_one
      (by norm_num : ‖((1 : ℝ) / 4)‖ < 1)).summable
  have h := hsumm.sum_add_tsum_nat_add 1
  have h' :
      (∑' i : ℕ, (((i + 1 : ℕ) : ℝ) * ((1 : ℝ) / 4) ^ (i + 1))) =
        ∑' i : ℕ, (i : ℝ) * ((1 : ℝ) / 4) ^ i := by
    simpa [Nat.cast_add, Nat.cast_one] using h
  rw [h']
  rw [tsum_coe_mul_geometric_of_norm_lt_one] <;> norm_num

private lemma putnam_2021_b2_tsum_obj :
    (∑' n : ℕ+, ((n : ℝ) / 2 ^ (n : ℕ)) *
      (3 / 2 ^ ((n : ℕ) + 1) : ℝ)) = (2 : ℝ) / 3 := by
  rw [← (OrderIso.pnatIsoNat.symm.toEquiv.tsum_eq
    (fun n : ℕ+ => ((n : ℝ) / 2 ^ (n : ℕ)) *
      (3 / 2 ^ ((n : ℕ) + 1) : ℝ)))]
  calc
    (∑' m : ℕ,
      ((((OrderIso.pnatIsoNat.symm.toEquiv m : ℕ+) : ℝ) /
        2 ^ ((OrderIso.pnatIsoNat.symm.toEquiv m : ℕ+) : ℕ)) *
          (3 / 2 ^ (((OrderIso.pnatIsoNat.symm.toEquiv m : ℕ+) : ℕ) + 1)) : ℝ))
        = ∑' m : ℕ,
            (((m + 1 : ℕ) : ℝ) / 2 ^ (m + 1)) * (3 / 2 ^ (m + 2) : ℝ) := by
          apply tsum_congr
          intro m
          simp [OrderIso.pnatIsoNat_symm_apply]
    _ = ∑' m : ℕ,
          (3 / 2 : ℝ) * (((m + 1 : ℕ) : ℝ) * ((1 : ℝ) / 4) ^ (m + 1)) := by
          apply tsum_congr
          exact putnam_2021_b2_objective_term
    _ = (3 / 2 : ℝ) *
          ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) * ((1 : ℝ) / 4) ^ (m + 1)) := by
          rw [tsum_mul_left]
    _ = (2 : ℝ) / 3 := by
          rw [putnam_2021_b2_shifted_geom]
          norm_num

noncomputable abbrev putnam_2021_b2_solution : ℝ := (2 : ℝ) / 3
-- 2 / 3
/--
Determine the maximum value of the sum $S = \sum_{n=1}^\infty \frac{n}{2^n}(a_1a_2 \dots a_n)^{1/n}$ over all sequences $a_1,a_2,a_3,\dots$ of nonnegative real numbers satisfying $\sum_{k=1}^\infty a_k=1$.
-/
theorem putnam_2021_b2 :
    IsGreatest
      {S | ∃ a : ℕ+ → ℝ, (∑' k, a k = 1) ∧ (∀ k, 0 ≤ a k) ∧
        S = ∑' n : ℕ+, n / 2 ^ (n : ℕ) * (∏ k ∈ Finset.Icc 1 n, a k) ^ (1 / n : ℝ)}
      putnam_2021_b2_solution := by
  constructor
  · refine ⟨fun n : ℕ+ => (3 : ℝ) / 4 ^ (n : ℕ), putnam_2021_b2_tsum_extremal, ?_, ?_⟩
    · intro k
      positivity
    · dsimp [putnam_2021_b2_solution]
      symm
      calc
        (∑' n : ℕ+, ((n : ℝ) / 2 ^ (n : ℕ)) *
            (∏ k ∈ Finset.Icc 1 n, ((3 : ℝ) / 4 ^ (k : ℕ))) ^ (1 / (n : ℝ)))
            = ∑' n : ℕ+, ((n : ℝ) / 2 ^ (n : ℕ)) *
                (3 / 2 ^ ((n : ℕ) + 1) : ℝ) := by
              apply tsum_congr
              intro n
              rw [putnam_2021_b2_prod_extremal_root n]
        _ = (2 : ℝ) / 3 := putnam_2021_b2_tsum_obj
  · rintro S ⟨a, hsum, ha, rfl⟩
    dsimp [putnam_2021_b2_solution]
    exact putnam_2021_b2_bound hsum ha
