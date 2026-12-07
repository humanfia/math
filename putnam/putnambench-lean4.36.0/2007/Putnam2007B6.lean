import Mathlib
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Multiset.Interval

open Set Nat

noncomputable section

private def putnam_2007_b6_g (x : ℝ) : ℝ :=
  (x - 1) * Real.log x

private def putnam_2007_b6_G (x : ℝ) : ℝ :=
  (x ^ 2 / 2 - x) * Real.log x - x ^ 2 / 4 + x

private lemma putnam_2007_b6_hasDerivAt_G {x : ℝ} (hx : 0 < x) :
    HasDerivAt putnam_2007_b6_G (putnam_2007_b6_g x) x := by
  unfold putnam_2007_b6_G putnam_2007_b6_g
  have hA : HasDerivAt (fun y : ℝ => y ^ 2 / 2 - y) (x - 1) x := by
    convert (((hasDerivAt_id' x).fun_pow 2).div_const 2).fun_sub (hasDerivAt_id' x) using 1
    push_cast
    ring
  have hB : HasDerivAt (fun y : ℝ => y ^ 2 / 4) (x / 2) x := by
    convert ((hasDerivAt_id' x).fun_pow 2).div_const 4 using 1
    push_cast
    ring
  convert ((hA.fun_mul (Real.hasDerivAt_log hx.ne.symm)).fun_sub hB).fun_add
    (hasDerivAt_id' x) using 1
  field_simp [hx.ne']
  ring

private lemma putnam_2007_b6_continuousOn_g_Icc {a b : ℝ} (ha : 0 < a) :
    ContinuousOn putnam_2007_b6_g (Set.Icc a b) := by
  unfold putnam_2007_b6_g
  refine (continuousOn_id.sub continuousOn_const).mul ?_
  refine Real.continuousOn_log.mono ?_
  intro x hx hx0
  exact (ne_of_gt (lt_of_lt_of_le ha hx.1)) (by simpa using hx0)

private lemma putnam_2007_b6_integral_g {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, putnam_2007_b6_g x = putnam_2007_b6_G b - putnam_2007_b6_G a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
  · intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact putnam_2007_b6_hasDerivAt_G (lt_of_lt_of_le ha hx.1)
  · have hcont : ContinuousOn putnam_2007_b6_g (Set.uIcc a b) := by
      simpa [Set.uIcc_of_le hab] using putnam_2007_b6_continuousOn_g_Icc (a := a) (b := b) ha
    exact hcont.intervalIntegrable

private lemma putnam_2007_b6_G_one : putnam_2007_b6_G 1 = 3 / 4 := by
  simp [putnam_2007_b6_G]
  norm_num

private lemma putnam_2007_b6_G_eq (x : ℝ) :
    putnam_2007_b6_G x = (x ^ 2 / 2 - x) * Real.log x - x ^ 2 / 4 + x := rfl

private def putnam_2007_b6_coreReal (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (j - 1)

private def putnam_2007_b6_coreNat (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.Icc 1 n, j ^ (j - 1)

private def putnam_2007_b6_lowerCoreNat (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 2 (n - 1), (n - 1).factorial / k.factorial

private def putnam_2007_b6_scale (n : ℕ) (C : ℝ) : ℝ :=
  (n : ℝ) ^ (((n : ℝ) ^ 2 / 2 + C * (n : ℝ))) *
    Real.exp (-((n : ℝ) ^ 2) / 4)

private lemma putnam_2007_b6_coreNat_cast (n : ℕ) :
    (putnam_2007_b6_coreNat n : ℝ) = putnam_2007_b6_coreReal n := by
  simp [putnam_2007_b6_coreNat, putnam_2007_b6_coreReal, Nat.cast_prod, Nat.cast_pow]

private lemma putnam_2007_b6_g_nat {j : ℕ} (hj : 1 ≤ j) :
    putnam_2007_b6_g (j : ℝ) = ((j - 1 : ℕ) : ℝ) * Real.log (j : ℝ) := by
  unfold putnam_2007_b6_g
  rw [Nat.cast_sub hj]
  norm_num

private lemma putnam_2007_b6_log_coreReal (n : ℕ) :
    Real.log (putnam_2007_b6_coreReal n) =
      ∑ j ∈ Finset.Icc 1 n, putnam_2007_b6_g (j : ℝ) := by
  classical
  unfold putnam_2007_b6_coreReal
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [Real.log_pow]
    exact (putnam_2007_b6_g_nat hj1).symm
  · intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    exact pow_ne_zero _ (by positivity)

private lemma putnam_2007_b6_g_monotoneOn {n : ℕ} :
    MonotoneOn putnam_2007_b6_g (Set.Icc (1 : ℝ) n) := by
  unfold putnam_2007_b6_g
  have hsub : MonotoneOn (fun x : ℝ => x - 1) (Set.Icc (1 : ℝ) n) := by
    intro x hx y hy hxy
    linarith
  have hlog : MonotoneOn Real.log (Set.Icc (1 : ℝ) n) := by
    exact (Real.strictMonoOn_log.mono (by intro x hx; exact lt_of_lt_of_le zero_lt_one hx.1)).monotoneOn
  exact hsub.mul hlog
    (by intro x hx; exact sub_nonneg.mpr hx.1)
    (by intro x hx; exact Real.log_nonneg hx.1)

private lemma putnam_2007_b6_integral_g_eval {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (1 : ℝ)..(n : ℝ), putnam_2007_b6_g x =
      (((n : ℝ) ^ 2 / 2 - (n : ℝ)) * Real.log (n : ℝ) -
        (n : ℝ) ^ 2 / 4 + (n : ℝ) - 3 / 4) := by
  have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [putnam_2007_b6_integral_g (a := (1 : ℝ)) (b := (n : ℝ)) zero_lt_one hnreal,
    putnam_2007_b6_G_eq, putnam_2007_b6_G_one]

private lemma putnam_2007_b6_integral_le_sum_g {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (1 : ℝ)..(n : ℝ), putnam_2007_b6_g x ≤
      ∑ j ∈ Finset.Icc 1 n, putnam_2007_b6_g (j : ℝ) := by
  have hmono := putnam_2007_b6_g_monotoneOn (n := n)
  calc
    ∫ x in (1 : ℝ)..(n : ℝ), putnam_2007_b6_g x
        ≤ ∑ i ∈ Finset.Ico 1 n, putnam_2007_b6_g ((i + 1 : ℕ) : ℝ) := by
            simpa only [Nat.cast_one] using
              (MonotoneOn.integral_le_sum_Ico hn (by simpa only [Nat.cast_one] using hmono))
    _ = ∑ j ∈ Finset.Icc 2 n, putnam_2007_b6_g (j : ℝ) := by
            rw [Finset.sum_Ico_add' (f := fun j : ℕ => putnam_2007_b6_g (j : ℝ))
              (a := 1) (b := n) (c := 1)]
            norm_num
            rw [Finset.Ico_add_one_right_eq_Icc]
    _ = ∑ j ∈ Finset.Icc 1 n, putnam_2007_b6_g (j : ℝ) := by
            have hset : insert 1 (Finset.Icc 2 n) = Finset.Icc 1 n := by
              simpa using (Finset.insert_Icc_succ_left_eq_Icc (a := 1) (b := n) hn)
            rw [← hset, Finset.sum_insert]
            · simp [putnam_2007_b6_g]
            · simp

private lemma putnam_2007_b6_sum_g_le_integral_add_top {n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Icc 1 n, putnam_2007_b6_g (j : ℝ)) ≤
      (∫ x in (1 : ℝ)..(n : ℝ), putnam_2007_b6_g x) +
        putnam_2007_b6_g (n : ℝ) := by
  have hmono := putnam_2007_b6_g_monotoneOn (n := n)
  have hbase :
      (∑ j ∈ Finset.Ico 1 n, putnam_2007_b6_g (j : ℝ)) ≤
        ∫ x in (1 : ℝ)..(n : ℝ), putnam_2007_b6_g x := by
    simpa only [Nat.cast_one] using
      (MonotoneOn.sum_le_integral_Ico hn (by simpa only [Nat.cast_one] using hmono))
  have hset : insert n (Finset.Ico 1 n) = Finset.Icc 1 n := by
    exact Finset.Ico_insert_right hn
  calc
    (∑ j ∈ Finset.Icc 1 n, putnam_2007_b6_g (j : ℝ))
        = (∑ j ∈ insert n (Finset.Ico 1 n), putnam_2007_b6_g (j : ℝ)) := by
            rw [hset]
    _ = putnam_2007_b6_g (n : ℝ) +
          ∑ j ∈ Finset.Ico 1 n, putnam_2007_b6_g (j : ℝ) := by
            rw [Finset.sum_insert]
            exact Finset.right_notMem_Ico
    _ ≤ putnam_2007_b6_g (n : ℝ) +
          ∫ x in (1 : ℝ)..(n : ℝ), putnam_2007_b6_g x := by
            nlinarith
    _ = (∫ x in (1 : ℝ)..(n : ℝ), putnam_2007_b6_g x) +
          putnam_2007_b6_g (n : ℝ) := by
            ring

private lemma putnam_2007_b6_log_core_bounds {n : ℕ} (hn : 2 ≤ n) :
    ((((n : ℝ) ^ 2 / 2 - 2 * (n : ℝ)) * Real.log (n : ℝ) -
        (n : ℝ) ^ 2 / 4) ≤ Real.log (putnam_2007_b6_coreReal n)) ∧
      (Real.log (putnam_2007_b6_coreReal n) ≤
        (((n : ℝ) ^ 2 / 2 + 3 * (n : ℝ)) * Real.log (n : ℝ) -
          (n : ℝ) ^ 2 / 4)) := by
  have hn1 : 1 ≤ n := by omega
  have hnreal : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hlog_half : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 :=
      le_trans (by norm_num : (1 / 2 : ℝ) ≤ 0.6931471803) (le_of_lt Real.log_two_gt_d9)
    exact hlog2.trans (Real.log_le_log (by norm_num) hnreal)
  constructor
  · rw [putnam_2007_b6_log_coreReal]
    calc
      (((n : ℝ) ^ 2 / 2 - 2 * (n : ℝ)) * Real.log (n : ℝ) -
          (n : ℝ) ^ 2 / 4)
          ≤ (((n : ℝ) ^ 2 / 2 - (n : ℝ)) * Real.log (n : ℝ) -
              (n : ℝ) ^ 2 / 4 + (n : ℝ) - 3 / 4) := by
              have hmul : 0 ≤ (n : ℝ) * Real.log (n : ℝ) :=
                mul_nonneg (by positivity) hlog_nonneg
              nlinarith
      _ = ∫ x in (1 : ℝ)..(n : ℝ), putnam_2007_b6_g x := by
              rw [putnam_2007_b6_integral_g_eval hn1]
      _ ≤ ∑ j ∈ Finset.Icc 1 n, putnam_2007_b6_g (j : ℝ) :=
              putnam_2007_b6_integral_le_sum_g hn1
  · rw [putnam_2007_b6_log_coreReal]
    calc
      (∑ j ∈ Finset.Icc 1 n, putnam_2007_b6_g (j : ℝ))
          ≤ (∫ x in (1 : ℝ)..(n : ℝ), putnam_2007_b6_g x) +
              putnam_2007_b6_g (n : ℝ) :=
              putnam_2007_b6_sum_g_le_integral_add_top hn1
      _ = ((((n : ℝ) ^ 2 / 2 - 1) * Real.log (n : ℝ) -
              (n : ℝ) ^ 2 / 4 + (n : ℝ) - 3 / 4)) := by
              rw [putnam_2007_b6_integral_g_eval hn1, putnam_2007_b6_g]
              ring
      _ ≤ (((n : ℝ) ^ 2 / 2 + 3 * (n : ℝ)) * Real.log (n : ℝ) -
            (n : ℝ) ^ 2 / 4) := by
              have hcoeff_nonneg : 0 ≤ 3 * (n : ℝ) + 1 := by positivity
              have hmul := mul_le_mul_of_nonneg_left hlog_half hcoeff_nonneg
              nlinarith

private lemma putnam_2007_b6_coreReal_pos {n : ℕ} :
    0 < putnam_2007_b6_coreReal n := by
  unfold putnam_2007_b6_coreReal
  refine Finset.prod_pos ?_
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  exact pow_pos (by positivity) _

private lemma putnam_2007_b6_scale_eq_exp {n : ℕ} (hn : 0 < n) (C : ℝ) :
    putnam_2007_b6_scale n C =
      Real.exp ((((n : ℝ) ^ 2 / 2 + C * (n : ℝ)) * Real.log (n : ℝ)) -
        (n : ℝ) ^ 2 / 4) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold putnam_2007_b6_scale
  rw [Real.rpow_def_of_pos hnpos, ← Real.exp_add]
  congr 1
  ring

private lemma putnam_2007_b6_coreReal_bounds {n : ℕ} (hn : 2 ≤ n) :
    putnam_2007_b6_scale n (-2) ≤ putnam_2007_b6_coreReal n ∧
      putnam_2007_b6_coreReal n ≤ putnam_2007_b6_scale n 3 := by
  have hnpos : 0 < n := by omega
  have hcorepos := putnam_2007_b6_coreReal_pos (n := n)
  have hlog := putnam_2007_b6_log_core_bounds hn
  constructor
  · rw [putnam_2007_b6_scale_eq_exp hnpos (-2)]
    exact (Real.le_log_iff_exp_le hcorepos).1 (by simpa [sub_eq_add_neg] using hlog.1)
  · rw [putnam_2007_b6_scale_eq_exp hnpos 3]
    exact (Real.log_le_iff_le_exp hcorepos).1 (by simpa [sub_eq_add_neg] using hlog.2)

private lemma putnam_2007_b6_scale_mono {n : ℕ} (hn : 2 ≤ n) {C D : ℝ} (hCD : C ≤ D) :
    putnam_2007_b6_scale n C ≤ putnam_2007_b6_scale n D := by
  have hnpos : 0 < n := by omega
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  rw [putnam_2007_b6_scale_eq_exp hnpos C, putnam_2007_b6_scale_eq_exp hnpos D]
  apply Real.exp_le_exp.mpr
  have hCn : C * (n : ℝ) ≤ D * (n : ℝ) := by
    exact mul_le_mul_of_nonneg_right hCD (by positivity)
  have hmain :
      ((n : ℝ) ^ 2 / 2 + C * (n : ℝ)) * Real.log (n : ℝ) ≤
        ((n : ℝ) ^ 2 / 2 + D * (n : ℝ)) * Real.log (n : ℝ) := by
    exact mul_le_mul_of_nonneg_right (by nlinarith) hlog_nonneg
  nlinarith

private lemma putnam_2007_b6_scale_neg20_mul_pow {n : ℕ} (hn : 2 ≤ n) :
    putnam_2007_b6_scale n (-20) * (n : ℝ) ^ (2 * n) =
      putnam_2007_b6_scale n (-18) := by
  have hnpos : 0 < n := by omega
  have hnposreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  rw [putnam_2007_b6_scale_eq_exp hnpos (-20),
    putnam_2007_b6_scale_eq_exp hnpos (-18)]
  have hpow : (n : ℝ) ^ (2 * n) = Real.exp (Real.log (n : ℝ) * ((2 * n : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hnposreal]
  rw [hpow, ← Real.exp_add]
  congr 1
  norm_num
  ring

private lemma putnam_2007_b6_two_pow_core_le_scale {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ n * putnam_2007_b6_coreReal n ≤ putnam_2007_b6_scale n 20 := by
  have hnpos : 0 < n := by omega
  have hnreal : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcorepos := putnam_2007_b6_coreReal_pos (n := n)
  have hprodpos : 0 < (2 : ℝ) ^ n * putnam_2007_b6_coreReal n :=
    mul_pos (pow_pos (by norm_num) _) hcorepos
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hlog2le : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) hnreal
  have hlogcore := (putnam_2007_b6_log_core_bounds hn).2
  rw [putnam_2007_b6_scale_eq_exp hnpos 20]
  apply (Real.log_le_iff_le_exp hprodpos).1
  rw [Real.log_mul (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) hcorepos.ne',
    Real.log_pow]
  have hnlog : (n : ℝ) * Real.log (2 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_left hlog2le (by positivity)
  have hnlog_nonneg : 0 ≤ (n : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg (by positivity) hlogn_nonneg
  nlinarith

private lemma putnam_2007_b6_factorial_div_prod (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, n.factorial / k.factorial) =
      ∏ j ∈ Finset.Icc 1 n, j ^ (j - 1) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        norm_num
      · have h1 : 1 ≤ n + 1 := by omega
        rw [Finset.prod_Icc_succ_top h1, Finset.prod_Icc_succ_top h1]
        have hleft :
            (∏ k ∈ Finset.Icc 1 n, (n + 1).factorial / k.factorial) =
              (n + 1) ^ n * ∏ k ∈ Finset.Icc 1 n, n.factorial / k.factorial := by
          calc
            (∏ k ∈ Finset.Icc 1 n, (n + 1).factorial / k.factorial)
                = ∏ k ∈ Finset.Icc 1 n, ((n + 1) * n.factorial) / k.factorial := by
                    simp [Nat.factorial_succ]
            _ = ∏ k ∈ Finset.Icc 1 n, (n + 1) * (n.factorial / k.factorial) := by
                apply Finset.prod_congr rfl
                intro k hk
                have hk_le : k.factorial ∣ n.factorial :=
                  Nat.factorial_dvd_factorial (by simpa using (Finset.mem_Icc.mp hk).2)
                rw [Nat.mul_div_assoc _ hk_le]
            _ = (∏ k ∈ Finset.Icc 1 n, (n + 1)) *
                  ∏ k ∈ Finset.Icc 1 n, (n.factorial / k.factorial) := by
                rw [Finset.prod_mul_distrib]
            _ = (n + 1) ^ n * ∏ k ∈ Finset.Icc 1 n, (n.factorial / k.factorial) := by
                rw [Finset.prod_const, Nat.card_Icc]
                have : n + 1 - 1 = n := by omega
                simp [this]
        rw [hleft, ih]
        have hdiv : (n + 1).factorial / (n + 1).factorial = 1 :=
          Nat.div_self (Nat.factorial_pos _)
        rw [hdiv]
        have hpow : n + 1 - 1 = n := by omega
        rw [hpow]
        ring

private lemma putnam_2007_b6_lowerCore_mul_factorial {n : ℕ} (hn : 2 ≤ n) :
    putnam_2007_b6_lowerCoreNat n * (n - 1).factorial =
      putnam_2007_b6_coreNat (n - 1) := by
  have hn1 : 1 ≤ n - 1 := by omega
  have hset : insert 1 (Finset.Icc 2 (n - 1)) = Finset.Icc 1 (n - 1) := by
    simpa using (Finset.insert_Icc_succ_left_eq_Icc (a := 1) (b := n - 1) hn1)
  unfold putnam_2007_b6_lowerCoreNat putnam_2007_b6_coreNat
  rw [← putnam_2007_b6_factorial_div_prod (n - 1), ← hset, Finset.prod_insert]
  · simp
    ring
  · simp

private lemma putnam_2007_b6_multiset_count_mul_le_sum (M : Multiset ℕ) (a : ℕ) :
    M.count a * a ≤ M.sum := by
  let c := M.count a
  have hle : Multiset.replicate c a ≤ M :=
    (Multiset.le_count_iff_replicate_le).mp (by simp [c])
  rcases Multiset.le_iff_exists_add.mp hle with ⟨u, hu⟩
  have hsum : c * a ≤ M.sum := by
    rw [hu, Multiset.sum_add, Multiset.sum_replicate]
    simp
  simpa [c] using hsum

private def putnam_2007_b6_coinsets (n : ℕ) : Set (Multiset ℕ) :=
  {M : Multiset ℕ | M.sum = n.factorial ∧
    ∀ m ∈ M, ∃ k ∈ Set.Icc 1 n, m = k.factorial}

private lemma putnam_2007_b6_count_factorial_le
    {n : ℕ} {M : Multiset ℕ} (hM : M ∈ putnam_2007_b6_coinsets n)
    {k : ℕ} :
    M.count k.factorial ≤ n.factorial / k.factorial := by
  have hmul := putnam_2007_b6_multiset_count_mul_le_sum M k.factorial
  rw [hM.1] at hmul
  exact (Nat.le_div_iff_mul_le (Nat.factorial_pos k)).2 hmul

private lemma putnam_2007_b6_ncard_upper (n : ℕ) :
    (putnam_2007_b6_coinsets n).ncard ≤
      ∏ k ∈ Finset.Icc 1 n, (n.factorial / k.factorial + 1) := by
  classical
  let K := {k : ℕ // k ∈ Finset.Icc 1 n}
  haveI : Fintype K := by
    dsimp [K]
    exact Finset.fintypeCoeSort (Finset.Icc 1 n)
  let enc : Multiset ℕ → ((k : K) → Fin (n.factorial / k.1.factorial + 1)) :=
    fun M k =>
      ⟨min (M.count k.1.factorial) (n.factorial / k.1.factorial),
        Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hmaps : ∀ M ∈ putnam_2007_b6_coinsets n, enc M ∈ (Set.univ :
      Set ((k : K) → Fin (n.factorial / k.1.factorial + 1))) := by
    intro M hM
    simp
  have hinj : Set.InjOn enc (putnam_2007_b6_coinsets n) := by
    intro M hM N hN henc
    apply Multiset.count_injective
    funext a
    change M.count a = N.count a
    by_cases hMa : a ∈ M
    · rcases hM.2 a hMa with ⟨k, hk, rfl⟩
      have hkfin : k ∈ Finset.Icc 1 n := by
        simpa [Finset.mem_Icc] using hk
      have h := congrArg (fun F => (F ⟨k, hkfin⟩).val) henc
      have hMle := putnam_2007_b6_count_factorial_le (n := n) (M := M) (k := k) hM
      have hNle := putnam_2007_b6_count_factorial_le (n := n) (M := N) (k := k) hN
      simpa [enc, Nat.min_eq_left hMle, Nat.min_eq_left hNle] using h
    · by_cases hNa : a ∈ N
      · rcases hN.2 a hNa with ⟨k, hk, rfl⟩
        have hkfin : k ∈ Finset.Icc 1 n := by
          simpa [Finset.mem_Icc] using hk
        have h := congrArg (fun F => (F ⟨k, hkfin⟩).val) henc
        have hMle := putnam_2007_b6_count_factorial_le (n := n) (M := M) (k := k) hM
        have hNle := putnam_2007_b6_count_factorial_le (n := n) (M := N) (k := k) hN
        have hcount : M.count k.factorial = N.count k.factorial := by
          simpa [enc, Nat.min_eq_left hMle, Nat.min_eq_left hNle] using h
        have hposN : 0 < N.count k.factorial := Multiset.count_pos.2 hNa
        have hposM : 0 < M.count k.factorial := by
          rw [hcount]
          exact hposN
        exact False.elim (hMa (Multiset.count_pos.1 hposM))
      · rw [Multiset.count_eq_zero_of_notMem hMa, Multiset.count_eq_zero_of_notMem hNa]
  have hle := Set.ncard_le_ncard_of_injOn enc hmaps hinj
    (Set.finite_univ : (Set.univ :
      Set ((k : K) → Fin (n.factorial / k.1.factorial + 1))).Finite)
  have hcard :
      Nat.card ((k : K) → Fin (n.factorial / k.1.factorial + 1)) =
        ∏ k ∈ Finset.Icc 1 n, (n.factorial / k.factorial + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [← Finset.prod_subtype (s := Finset.Icc 1 n)
      (p := fun k : ℕ => k ∈ Finset.Icc 1 n) (by intro k; rfl)
      (f := fun k => n.factorial / k.factorial + 1)]
  rw [Set.ncard_univ] at hle
  rw [hcard] at hle
  exact hle

private lemma putnam_2007_b6_upperProduct_le_two_core {n : ℕ} (hn : 2 ≤ n) :
    ((∏ k ∈ Finset.Icc 1 n, (n.factorial / k.factorial + 1) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ n * putnam_2007_b6_coreReal n := by
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      ((n.factorial / k.factorial + 1 : ℕ) : ℝ) ≤
        (2 : ℝ) * (n.factorial / k.factorial : ℕ) := by
    intro k hk
    have hk' : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hpos : 0 < n.factorial / k.factorial :=
      Nat.div_pos (Nat.factorial_le hk') (Nat.factorial_pos _)
    have hone : 1 ≤ n.factorial / k.factorial := Nat.succ_le_iff.mpr hpos
    exact_mod_cast (by omega : n.factorial / k.factorial + 1 ≤
      2 * (n.factorial / k.factorial))
  calc
    ((∏ k ∈ Finset.Icc 1 n, (n.factorial / k.factorial + 1) : ℕ) : ℝ)
        = ∏ k ∈ Finset.Icc 1 n, ((n.factorial / k.factorial + 1 : ℕ) : ℝ) := by
            simp
    _ ≤ ∏ k ∈ Finset.Icc 1 n, (2 : ℝ) * (n.factorial / k.factorial : ℕ) := by
            exact Finset.prod_le_prod₀ (by intro k hk; positivity) hterm
    _ = (∏ k ∈ Finset.Icc 1 n, (2 : ℝ)) *
          ∏ k ∈ Finset.Icc 1 n, ((n.factorial / k.factorial : ℕ) : ℝ) := by
            rw [Finset.prod_mul_distrib]
    _ = (2 : ℝ) ^ n *
          ∏ k ∈ Finset.Icc 1 n, ((n.factorial / k.factorial : ℕ) : ℝ) := by
            rw [Finset.prod_const, Nat.card_Icc]
            have hcard : n + 1 - 1 = n := by omega
            simp [hcard]
    _ = (2 : ℝ) ^ n * putnam_2007_b6_coreReal n := by
            have hprod :
                (∏ k ∈ Finset.Icc 1 n, ((n.factorial / k.factorial : ℕ) : ℝ)) =
                  putnam_2007_b6_coreReal n := by
              rw [← Nat.cast_prod, putnam_2007_b6_factorial_div_prod n]
              exact putnam_2007_b6_coreNat_cast n
            rw [hprod]

private lemma putnam_2007_b6_factorial_inj_of_one_le
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a.factorial = b.factorial) :
    a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have hfac : a.factorial < b.factorial :=
      (Nat.factorial_lt (lt_of_lt_of_le zero_lt_one ha)).2 hlt
    rw [h] at hfac
    exact False.elim (lt_irrefl _ hfac)
  · exact heq
  · have hfac : b.factorial < a.factorial :=
      (Nat.factorial_lt (lt_of_lt_of_le zero_lt_one hb)).2 hgt
    rw [h] at hfac
    exact False.elim (lt_irrefl _ hfac)

private def putnam_2007_b6_lowerIndex (n : ℕ) :=
  {k : ℕ // k ∈ Finset.Icc 2 n}

private instance putnam_2007_b6_lowerIndex_fintype (n : ℕ) :
    Fintype (putnam_2007_b6_lowerIndex n) := by
  dsimp [putnam_2007_b6_lowerIndex]
  exact Finset.fintypeCoeSort (Finset.Icc 2 n)

private def putnam_2007_b6_lowerTail (n : ℕ)
    (v : (k : putnam_2007_b6_lowerIndex n) →
      Fin (n.factorial / (n * k.1.factorial) + 1)) : Multiset ℕ :=
  ∑ k : putnam_2007_b6_lowerIndex n, Multiset.replicate (v k).val k.1.factorial

private def putnam_2007_b6_lowerTotal (n : ℕ)
    (v : (k : putnam_2007_b6_lowerIndex n) →
      Fin (n.factorial / (n * k.1.factorial) + 1)) : ℕ :=
  ∑ k : putnam_2007_b6_lowerIndex n, (v k).val * k.1.factorial

private lemma putnam_2007_b6_lowerTail_sum (n : ℕ)
    (v : (k : putnam_2007_b6_lowerIndex n) →
      Fin (n.factorial / (n * k.1.factorial) + 1)) :
    (putnam_2007_b6_lowerTail n v).sum = putnam_2007_b6_lowerTotal n v := by
  let sumHom : Multiset ℕ →+ ℕ :=
    { toFun := fun M => M.sum
      map_zero' := rfl
      map_add' := by intro A B; exact Multiset.sum_add A B }
  change sumHom (putnam_2007_b6_lowerTail n v) = putnam_2007_b6_lowerTotal n v
  unfold putnam_2007_b6_lowerTail putnam_2007_b6_lowerTotal
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  change (Multiset.replicate _ _).sum = _
  simp [Multiset.sum_replicate]

private lemma putnam_2007_b6_lowerTotal_le_factorial {n : ℕ} (hn : 2 ≤ n)
    (v : (k : putnam_2007_b6_lowerIndex n) →
      Fin (n.factorial / (n * k.1.factorial) + 1)) :
    putnam_2007_b6_lowerTotal n v ≤ n.factorial := by
  classical
  unfold putnam_2007_b6_lowerTotal
  have hterm : ∀ k : putnam_2007_b6_lowerIndex n,
      (v k).val * k.1.factorial ≤ n.factorial / n := by
    intro k
    have hnpos : 0 < n := lt_of_lt_of_le (by norm_num) hn
    have hdenpos : 0 < n * k.1.factorial := mul_pos hnpos (Nat.factorial_pos _)
    have hvle : (v k).val ≤ n.factorial / (n * k.1.factorial) :=
      Nat.lt_succ_iff.mp (v k).isLt
    refine (Nat.le_div_iff_mul_le hnpos).2 ?_
    have hmul : (v k).val * (n * k.1.factorial) ≤ n.factorial :=
      (Nat.le_div_iff_mul_le hdenpos).1 hvle
    convert hmul using 1
    ring
  calc
    ∑ k : putnam_2007_b6_lowerIndex n, (v k).val * k.1.factorial
        ≤ ∑ _k : putnam_2007_b6_lowerIndex n, n.factorial / n := by
            exact Finset.sum_le_sum fun k _ => hterm k
    _ = Fintype.card (putnam_2007_b6_lowerIndex n) * (n.factorial / n) := by
            simp
    _ ≤ n * (n.factorial / n) := by
            exact Nat.mul_le_mul_right _ (by
              dsimp [putnam_2007_b6_lowerIndex]
              rw [Fintype.card_coe, Nat.card_Icc]
              omega)
    _ ≤ n.factorial := Nat.mul_div_le _ _

private def putnam_2007_b6_lowerMultiset (n : ℕ)
    (v : (k : putnam_2007_b6_lowerIndex n) →
      Fin (n.factorial / (n * k.1.factorial) + 1)) : Multiset ℕ :=
  putnam_2007_b6_lowerTail n v +
    Multiset.replicate (n.factorial - putnam_2007_b6_lowerTotal n v) 1

private lemma putnam_2007_b6_lowerMultiset_mem {n : ℕ} (hn : 2 ≤ n)
    (v : (k : putnam_2007_b6_lowerIndex n) →
      Fin (n.factorial / (n * k.1.factorial) + 1)) :
    putnam_2007_b6_lowerMultiset n v ∈ putnam_2007_b6_coinsets n := by
  classical
  have htotal := putnam_2007_b6_lowerTotal_le_factorial hn v
  constructor
  · unfold putnam_2007_b6_lowerMultiset
    rw [Multiset.sum_add, putnam_2007_b6_lowerTail_sum, Multiset.sum_replicate]
    simp
    omega
  · intro m hm
    unfold putnam_2007_b6_lowerMultiset at hm
    rw [Multiset.mem_add] at hm
    rcases hm with htail | hfill
    · unfold putnam_2007_b6_lowerTail at htail
      rw [Multiset.mem_sum] at htail
      rcases htail with ⟨k, _hk, hrep⟩
      rw [Multiset.mem_replicate] at hrep
      rcases hrep with ⟨_, rfl⟩
      refine ⟨k.1, ?_, rfl⟩
      have hk : 2 ≤ k.1 ∧ k.1 ≤ n := Finset.mem_Icc.mp k.2
      exact ⟨by omega, hk.2⟩
    · rw [Multiset.mem_replicate] at hfill
      rcases hfill with ⟨_, rfl⟩
      refine ⟨1, ?_, by simp⟩
      exact ⟨by norm_num, le_trans (by norm_num : 1 ≤ 2) hn⟩

private lemma putnam_2007_b6_lowerTail_count (n : ℕ)
    (v : (k : putnam_2007_b6_lowerIndex n) →
      Fin (n.factorial / (n * k.1.factorial) + 1))
    (k : putnam_2007_b6_lowerIndex n) :
    (putnam_2007_b6_lowerTail n v).count k.1.factorial = (v k).val := by
  classical
  unfold putnam_2007_b6_lowerTail
  change (Multiset.countAddMonoidHom k.1.factorial)
      (∑ i : putnam_2007_b6_lowerIndex n, Multiset.replicate (v i).val i.1.factorial) =
    (v k).val
  rw [map_sum]
  refine (Finset.sum_eq_single (s := Finset.univ)
    (f := fun i : putnam_2007_b6_lowerIndex n =>
      (Multiset.countAddMonoidHom k.1.factorial)
        (Multiset.replicate (v i).val i.1.factorial)) k ?_ ?_).trans ?_
  · intro i _hi hik
    have hne : i.1.factorial ≠ k.1.factorial := by
      intro hfac
      apply hik
      apply Subtype.ext
      have hi1 : 1 ≤ i.1 := by
        have hi : 2 ≤ i.1 ∧ i.1 ≤ n := Finset.mem_Icc.mp i.2
        omega
      have hk1 : 1 ≤ k.1 := by
        have hk : 2 ≤ k.1 ∧ k.1 ≤ n := Finset.mem_Icc.mp k.2
        omega
      exact putnam_2007_b6_factorial_inj_of_one_le hi1 hk1 hfac
    simp [Multiset.count_replicate, hne]
  · intro hknot
    simp at hknot
  · simp

private lemma putnam_2007_b6_lowerMultiset_count {n : ℕ}
    (v : (k : putnam_2007_b6_lowerIndex n) →
      Fin (n.factorial / (n * k.1.factorial) + 1))
    (k : putnam_2007_b6_lowerIndex n) :
    (putnam_2007_b6_lowerMultiset n v).count k.1.factorial = (v k).val := by
  unfold putnam_2007_b6_lowerMultiset
  rw [Multiset.count_add, putnam_2007_b6_lowerTail_count]
  have hkfac_ne_one : k.1.factorial ≠ 1 := by
    have hk : 2 ≤ k.1 ∧ k.1 ≤ n := Finset.mem_Icc.mp k.2
    have hgt : 1 < k.1.factorial := by
      exact Nat.one_lt_factorial.mpr (by omega)
    exact Nat.ne_of_gt hgt
  have hone_ne : (1 : ℕ) ≠ k.1.factorial := hkfac_ne_one.symm
  simp [Multiset.count_replicate, hone_ne]

private lemma putnam_2007_b6_coinsets_finite (n : ℕ) :
    (putnam_2007_b6_coinsets n).Finite := by
  classical
  let K := {k : ℕ // k ∈ Finset.Icc 1 n}
  haveI : Fintype K := by
    dsimp [K]
    exact Finset.fintypeCoeSort (Finset.Icc 1 n)
  let enc : Multiset ℕ → ((k : K) → Fin (n.factorial / k.1.factorial + 1)) :=
    fun M k =>
      ⟨min (M.count k.1.factorial) (n.factorial / k.1.factorial),
        Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hmaps : Set.MapsTo enc (putnam_2007_b6_coinsets n) Set.univ := by
    intro M hM
    simp
  have hinj : Set.InjOn enc (putnam_2007_b6_coinsets n) := by
    intro M hM N hN henc
    apply Multiset.count_injective
    funext a
    change M.count a = N.count a
    by_cases hMa : a ∈ M
    · rcases hM.2 a hMa with ⟨k, hk, rfl⟩
      have hkfin : k ∈ Finset.Icc 1 n := by
        simpa [Finset.mem_Icc] using hk
      have h := congrArg (fun F => (F ⟨k, hkfin⟩).val) henc
      have hMle := putnam_2007_b6_count_factorial_le (n := n) (M := M) (k := k) hM
      have hNle := putnam_2007_b6_count_factorial_le (n := n) (M := N) (k := k) hN
      simpa [enc, Nat.min_eq_left hMle, Nat.min_eq_left hNle] using h
    · by_cases hNa : a ∈ N
      · rcases hN.2 a hNa with ⟨k, hk, rfl⟩
        have hkfin : k ∈ Finset.Icc 1 n := by
          simpa [Finset.mem_Icc] using hk
        have h := congrArg (fun F => (F ⟨k, hkfin⟩).val) henc
        have hMle := putnam_2007_b6_count_factorial_le (n := n) (M := M) (k := k) hM
        have hNle := putnam_2007_b6_count_factorial_le (n := n) (M := N) (k := k) hN
        have hcount : M.count k.factorial = N.count k.factorial := by
          simpa [enc, Nat.min_eq_left hMle, Nat.min_eq_left hNle] using h
        have hposN : 0 < N.count k.factorial := Multiset.count_pos.2 hNa
        have hposM : 0 < M.count k.factorial := by
          rw [hcount]
          exact hposN
        exact False.elim (hMa (Multiset.count_pos.1 hposM))
      · rw [Multiset.count_eq_zero_of_notMem hMa, Multiset.count_eq_zero_of_notMem hNa]
  exact Set.Finite.of_injOn hmaps hinj (Set.finite_univ)

private lemma putnam_2007_b6_ncard_lower {n : ℕ} (hn : 2 ≤ n) :
    (∏ k ∈ Finset.Icc 2 n, (n.factorial / (n * k.factorial) + 1)) ≤
      (putnam_2007_b6_coinsets n).ncard := by
  classical
  let V := (k : putnam_2007_b6_lowerIndex n) →
    Fin (n.factorial / (n * k.1.factorial) + 1)
  let dec : V → Multiset ℕ := fun v => putnam_2007_b6_lowerMultiset n v
  have hmaps : ∀ v ∈ (Set.univ : Set V), dec v ∈ putnam_2007_b6_coinsets n := by
    intro v _hv
    exact putnam_2007_b6_lowerMultiset_mem hn v
  have hinj : Set.InjOn dec (Set.univ : Set V) := by
    intro v _hv w _hw hdec
    funext k
    apply Fin.ext
    have hcount := congrArg (fun M : Multiset ℕ => M.count k.1.factorial) hdec
    simpa [dec, putnam_2007_b6_lowerMultiset_count] using hcount
  have hle := Set.ncard_le_ncard_of_injOn dec hmaps hinj
    (putnam_2007_b6_coinsets_finite n)
  have hcard :
      Nat.card V =
        ∏ k ∈ Finset.Icc 2 n, (n.factorial / (n * k.factorial) + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    simp only [Fintype.card_fin]
    change
      (∏ a : {k : ℕ // k ∈ Finset.Icc 2 n},
          (n.factorial / (n * a.1.factorial) + 1)) =
        ∏ k ∈ Finset.Icc 2 n, (n.factorial / (n * k.factorial) + 1)
    exact (Finset.prod_subtype (s := Finset.Icc 2 n)
      (p := fun k : ℕ => k ∈ Finset.Icc 2 n) (by intro k; rfl)
      (f := fun k => n.factorial / (n * k.factorial) + 1)).symm
  rw [Set.ncard_univ] at hle
  rw [hcard] at hle
  exact hle

private lemma putnam_2007_b6_lowerCore_le_ncard {n : ℕ} (hn : 2 ≤ n) :
    putnam_2007_b6_lowerCoreNat n ≤ (putnam_2007_b6_coinsets n).ncard := by
  classical
  have hsubset : Finset.Icc 2 (n - 1) ⊆ Finset.Icc 2 n := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  have hterm : ∀ k ∈ Finset.Icc 2 (n - 1),
      (n - 1).factorial / k.factorial ≤ n.factorial / (n * k.factorial) + 1 := by
    intro k hk
    have hk' : 2 ≤ k ∧ k ≤ n - 1 := Finset.mem_Icc.mp hk
    have hdiv : k.factorial ∣ (n - 1).factorial :=
      Nat.factorial_dvd_factorial hk'.2
    have hnpos : 0 < n := by omega
    have hdenpos : 0 < n * k.factorial := mul_pos hnpos (Nat.factorial_pos _)
    have hmul : ((n - 1).factorial / k.factorial) * (n * k.factorial) ≤ n.factorial := by
      calc
        ((n - 1).factorial / k.factorial) * (n * k.factorial)
            = n * (((n - 1).factorial / k.factorial) * k.factorial) := by ring
        _ = n * (n - 1).factorial := by rw [Nat.div_mul_cancel hdiv]
        _ ≤ n.factorial := by rw [Nat.mul_factorial_pred (by omega : n ≠ 0)]
    have hq := (Nat.le_div_iff_mul_le hdenpos).2 hmul
    omega
  have hprod1 :
      putnam_2007_b6_lowerCoreNat n ≤
        ∏ k ∈ Finset.Icc 2 (n - 1), (n.factorial / (n * k.factorial) + 1) := by
    unfold putnam_2007_b6_lowerCoreNat
    exact Finset.prod_le_prod₀ (by intro k hk; positivity) hterm
  have hprod2 :
      (∏ k ∈ Finset.Icc 2 (n - 1), (n.factorial / (n * k.factorial) + 1)) ≤
        ∏ k ∈ Finset.Icc 2 n, (n.factorial / (n * k.factorial) + 1) := by
    exact Finset.prod_le_prod_of_subset_of_one_le' hsubset
      (by intro k hk hks; exact Nat.succ_le_succ (Nat.zero_le _))
  exact le_trans hprod1 (le_trans hprod2 (putnam_2007_b6_ncard_lower hn))

private lemma putnam_2007_b6_coreReal_step {n : ℕ} (hn : 2 ≤ n) :
    putnam_2007_b6_coreReal n =
      putnam_2007_b6_coreReal (n - 1) * (n : ℝ) ^ (n - 1) := by
  unfold putnam_2007_b6_coreReal
  conv_lhs =>
    rw [show n = (n - 1) + 1 by omega]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ (n - 1) + 1)]
  rw [show (n - 1) + 1 = n by omega]

private lemma putnam_2007_b6_coreReal_le_lowerCore_mul_pow {n : ℕ} (hn : 2 ≤ n) :
    putnam_2007_b6_coreReal n ≤
      (putnam_2007_b6_lowerCoreNat n : ℝ) * (n : ℝ) ^ (2 * n) := by
  have hmul := putnam_2007_b6_lowerCore_mul_factorial hn
  have hcast :
      (putnam_2007_b6_lowerCoreNat n : ℝ) * ((n - 1).factorial : ℝ) =
        putnam_2007_b6_coreReal (n - 1) := by
    rw [← putnam_2007_b6_coreNat_cast (n - 1)]
    exact_mod_cast hmul
  have hfact_nat : (n - 1).factorial ≤ n ^ (n - 1) := by
    exact (Nat.factorial_le_pow (n - 1)).trans (Nat.pow_le_pow_left (Nat.sub_le n 1) (n - 1))
  have hfact : ((n - 1).factorial : ℝ) ≤ (n : ℝ) ^ (n - 1) := by
    exact_mod_cast hfact_nat
  have hlower_nonneg : 0 ≤ (putnam_2007_b6_lowerCoreNat n : ℝ) := by positivity
  have hnnonneg : 0 ≤ (n : ℝ) := by positivity
  calc
    putnam_2007_b6_coreReal n
        = putnam_2007_b6_coreReal (n - 1) * (n : ℝ) ^ (n - 1) :=
            putnam_2007_b6_coreReal_step hn
    _ = ((putnam_2007_b6_lowerCoreNat n : ℝ) * ((n - 1).factorial : ℝ)) *
          (n : ℝ) ^ (n - 1) := by rw [hcast]
    _ ≤ ((putnam_2007_b6_lowerCoreNat n : ℝ) * (n : ℝ) ^ (n - 1)) *
          (n : ℝ) ^ (n - 1) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfact hlower_nonneg)
              (pow_nonneg hnnonneg _)
    _ = (putnam_2007_b6_lowerCoreNat n : ℝ) *
          ((n : ℝ) ^ (n - 1) * (n : ℝ) ^ (n - 1)) := by ring
    _ ≤ (putnam_2007_b6_lowerCoreNat n : ℝ) * (n : ℝ) ^ (2 * n) := by
            apply mul_le_mul_of_nonneg_left _ hlower_nonneg
            have hbase : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            have hpow :
                (n : ℝ) ^ (n - 1) * (n : ℝ) ^ (n - 1) =
                  (n : ℝ) ^ ((n - 1) + (n - 1)) := by
              rw [← pow_add]
            rw [hpow]
            exact pow_le_pow_right₀ hbase (by omega : (n - 1) + (n - 1) ≤ 2 * n)

private lemma putnam_2007_b6_scale_neg20_le_lowerCore {n : ℕ} (hn : 2 ≤ n) :
    putnam_2007_b6_scale n (-20) ≤ (putnam_2007_b6_lowerCoreNat n : ℝ) := by
  have hpowpos : 0 < (n : ℝ) ^ (2 * n) := by
    exact pow_pos (by positivity) _
  apply (mul_le_mul_iff_of_pos_right hpowpos).1
  rw [putnam_2007_b6_scale_neg20_mul_pow hn]
  exact le_trans
    (putnam_2007_b6_scale_mono hn (by norm_num : (-18 : ℝ) ≤ -2))
    (le_trans (putnam_2007_b6_coreReal_bounds hn).1
      (putnam_2007_b6_coreReal_le_lowerCore_mul_pow hn))

/--
For each positive integer $n$, let $f(n)$ be the number of ways to make $n!$ cents using an unordered collection of coins, each worth $k!$ cents for some $k$, $1 \leq k \leq n$. Prove that for some constant $C$, independent of $n$,
\[
n^{n^2/2 - Cn} e^{-n^2/4} \leq f(n) \leq n^{n^2/2 + Cn}e^{-n^2/4}.
\]
-/
theorem putnam_2007_b6
(f : ℕ → ℕ)
(hf : f = fun n ↦ {M : Multiset ℕ | M.sum = (n)! ∧ ∀ m ∈ M, ∃ k ∈ Icc 1 n, m = (k)!}.ncard)
: (∃ C : ℝ, ∀ n : ℕ, n ≥ 2 → n ^ (n ^ 2 / 2 - C * n) * Real.exp (-(n ^ 2) / 4) ≤ f n ∧ f n ≤ n ^ (n ^ 2 / 2 + C * n) * Real.exp (-(n ^ 2) / 4)) :=
by
  refine ⟨20, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := hn
  have hfcoin : f n = (putnam_2007_b6_coinsets n).ncard := by
    rw [hf]
    rfl
  have hfcoin_cast : ((f n : ℕ) : ℝ) = ((putnam_2007_b6_coinsets n).ncard : ℝ) := by
    rw [hfcoin]
  constructor
  · have hlowerNat := putnam_2007_b6_lowerCore_le_ncard hn2
    have hlower :
        putnam_2007_b6_scale n (-20) ≤ ((putnam_2007_b6_coinsets n).ncard : ℝ) := by
      exact le_trans (putnam_2007_b6_scale_neg20_le_lowerCore hn2) (by exact_mod_cast hlowerNat)
    rw [hfcoin_cast]
    simpa [putnam_2007_b6_scale, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc]
      using hlower
  · have hupperNat := putnam_2007_b6_ncard_upper n
    have hupperProd :
        ((putnam_2007_b6_coinsets n).ncard : ℝ) ≤
          ((∏ k ∈ Finset.Icc 1 n, (n.factorial / k.factorial + 1) : ℕ) : ℝ) := by
      exact_mod_cast hupperNat
    have hupper :
        ((putnam_2007_b6_coinsets n).ncard : ℝ) ≤ putnam_2007_b6_scale n 20 :=
      le_trans hupperProd
        (le_trans (putnam_2007_b6_upperProduct_le_two_core hn2)
          (putnam_2007_b6_two_pow_core_le_scale hn2))
    rw [hfcoin_cast]
    simpa [putnam_2007_b6_scale, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc]
      using hupper
