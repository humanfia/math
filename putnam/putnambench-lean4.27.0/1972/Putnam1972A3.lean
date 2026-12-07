import Mathlib

open Filter Topology Set

-- Note: uses (ℝ → ℝ) instead of (Set.Icc 0 1 → ℝ)
abbrev putnam_1972_a3_solution : Set (ℝ → ℝ) :=
  {f | ∃ A B : ℝ, ∀ x ∈ Set.Icc 0 1, f x = A * x + B}
-- {f | ∃ A B : ℝ, ∀ x ∈ Set.Icc 0 1, f x = A * x + B}

private noncomputable def putnam_1972_a3_cesaroMean (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, x i) / (n : ℝ)

private lemma putnam_1972_a3_sum_affine_range (A B : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (A * x i + B)) =
      A * (∑ i ∈ Finset.range n, x i) + (n : ℝ) * B := by
  rw [Finset.sum_add_distrib]
  simp [Finset.mul_sum]

private lemma putnam_1972_a3_cesaro_affine_eventually_eq
    {f : ℝ → ℝ} {A B : ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = A * x + B)
    (x : ℕ → ℝ) (hx : ∀ i : ℕ, x i ∈ Set.Icc (0 : ℝ) 1) :
    (fun n => putnam_1972_a3_cesaroMean (fun i => f (x i)) n) =ᶠ[atTop]
      (fun n => A * putnam_1972_a3_cesaroMean x n + B) := by
  change ∀ᶠ n in atTop,
    putnam_1972_a3_cesaroMean (fun i => f (x i)) n =
      A * putnam_1972_a3_cesaroMean x n + B
  rw [Filter.eventually_atTop]
  refine ⟨1, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hn0r : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  unfold putnam_1972_a3_cesaroMean
  have hsum : (∑ i ∈ Finset.range n, f (x i)) =
      ∑ i ∈ Finset.range n, (A * x i + B) := by
    refine Finset.sum_congr rfl ?_
    intro i _hi
    exact hf (x i) (hx i)
  rw [hsum, putnam_1972_a3_sum_affine_range]
  field_simp [hn0r]

private lemma putnam_1972_a3_affine_supercontinuous
    (climit_exists : (ℕ → ℝ) → Prop)
    (supercontinuous : (ℝ → ℝ) → Prop)
    (hclimit_exists :
      ∀ x, climit_exists x ↔
        ∃ C : ℝ, Tendsto (fun n => putnam_1972_a3_cesaroMean x n) atTop (𝓝 C))
    (hsupercontinuous :
      ∀ f, supercontinuous f ↔
        ∀ (x : ℕ → ℝ), (∀ i : ℕ, x i ∈ Icc 0 1) →
          climit_exists x → climit_exists (fun i => f (x i)))
    {f : ℝ → ℝ} {A B : ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = A * x + B) :
    supercontinuous f := by
  rw [hsupercontinuous]
  intro x hx hcx
  rw [hclimit_exists] at hcx ⊢
  rcases hcx with ⟨C, hC⟩
  refine ⟨A * C + B, ?_⟩
  have hlim :
      Tendsto (fun n => A * putnam_1972_a3_cesaroMean x n + B) atTop
        (𝓝 (A * C + B)) := by
    exact (hC.const_mul A).add tendsto_const_nhds
  exact Filter.Tendsto.congr'
    (putnam_1972_a3_cesaro_affine_eventually_eq hf x hx).symm hlim

private def putnam_1972_a3_binaryBlock (n : ℕ) : Prop :=
  n ≠ 0 ∧ Odd (Nat.log2 n)

private noncomputable instance : DecidablePred putnam_1972_a3_binaryBlock :=
  Classical.decPred _

private noncomputable def putnam_1972_a3_binaryCount (n : ℕ) : ℕ :=
  ((Finset.range n).filter putnam_1972_a3_binaryBlock).card

private lemma putnam_1972_a3_binaryCount_zero :
    putnam_1972_a3_binaryCount 0 = 0 := by
  simp [putnam_1972_a3_binaryCount]

private lemma putnam_1972_a3_binaryCount_succ_of_binary {n : ℕ}
    (h : putnam_1972_a3_binaryBlock n) :
    putnam_1972_a3_binaryCount (n + 1) = putnam_1972_a3_binaryCount n + 1 := by
  unfold putnam_1972_a3_binaryCount
  rw [Finset.range_add_one, Finset.filter_insert, if_pos h]
  apply Finset.card_insert_of_notMem
  simp

private lemma putnam_1972_a3_binaryCount_succ_of_not_binary {n : ℕ}
    (h : ¬ putnam_1972_a3_binaryBlock n) :
    putnam_1972_a3_binaryCount (n + 1) = putnam_1972_a3_binaryCount n := by
  unfold putnam_1972_a3_binaryCount
  rw [Finset.range_add_one, Finset.filter_insert, if_neg h]

private noncomputable def putnam_1972_a3_bitNat (x : ℝ) (m : ℕ) : ℕ :=
  Nat.floor (((m + 1 : ℕ) : ℝ) * x) - Nat.floor ((m : ℝ) * x)

private lemma putnam_1972_a3_bitNat_floor_mono {x : ℝ} (hx0 : 0 ≤ x) (m : ℕ) :
    Nat.floor ((m : ℝ) * x) ≤ Nat.floor (((m + 1 : ℕ) : ℝ) * x) := by
  have hmle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right hmle hx0)

private lemma putnam_1972_a3_bitNat_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (m : ℕ) :
    putnam_1972_a3_bitNat x m ≤ 1 := by
  unfold putnam_1972_a3_bitNat
  have harg_le : (((m + 1 : ℕ) : ℝ) * x) ≤ (m : ℝ) * x + 1 := by
    have hm : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by norm_num
    rw [hm]
    nlinarith [hx1]
  have hfloor_le :
      Nat.floor (((m + 1 : ℕ) : ℝ) * x) ≤ Nat.floor ((m : ℝ) * x) + 1 := by
    calc
      Nat.floor (((m + 1 : ℕ) : ℝ) * x) ≤ Nat.floor ((m : ℝ) * x + 1) :=
        Nat.floor_le_floor harg_le
      _ = Nat.floor ((m : ℝ) * x) + 1 := by
        rw [Nat.floor_add_one]
        exact mul_nonneg (Nat.cast_nonneg _) hx0
  omega

private lemma putnam_1972_a3_bitNat_eq_zero_or_one {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (m : ℕ) :
    putnam_1972_a3_bitNat x m = 0 ∨ putnam_1972_a3_bitNat x m = 1 := by
  have h := putnam_1972_a3_bitNat_le_one hx0 hx1 m
  omega

private noncomputable def putnam_1972_a3_testSeq (x : ℝ) (n : ℕ) : ℝ :=
  if putnam_1972_a3_binaryBlock n then
    (putnam_1972_a3_bitNat x (putnam_1972_a3_binaryCount n) : ℝ)
  else
    x

private lemma putnam_1972_a3_testSeq_of_binary {x : ℝ} {n : ℕ}
    (h : putnam_1972_a3_binaryBlock n) :
    putnam_1972_a3_testSeq x n =
      (putnam_1972_a3_bitNat x (putnam_1972_a3_binaryCount n) : ℝ) := by
  simp [putnam_1972_a3_testSeq, h]

private lemma putnam_1972_a3_testSeq_of_not_binary {x : ℝ} {n : ℕ}
    (h : ¬ putnam_1972_a3_binaryBlock n) :
    putnam_1972_a3_testSeq x n = x := by
  simp [putnam_1972_a3_testSeq, h]

private lemma putnam_1972_a3_bitNat_cast_eq {x : ℝ} (hx0 : 0 ≤ x) (m : ℕ) :
    (putnam_1972_a3_bitNat x m : ℝ) =
      (Nat.floor (((m + 1 : ℕ) : ℝ) * x) : ℝ) -
        (Nat.floor ((m : ℝ) * x) : ℝ) := by
  unfold putnam_1972_a3_bitNat
  rw [Nat.cast_sub (putnam_1972_a3_bitNat_floor_mono hx0 m)]

private lemma putnam_1972_a3_floor_succ_eq_floor_add_bitNat {x : ℝ} (hx0 : 0 ≤ x)
    (m : ℕ) :
    Nat.floor (((m + 1 : ℕ) : ℝ) * x) =
      Nat.floor ((m : ℝ) * x) + putnam_1972_a3_bitNat x m := by
  unfold putnam_1972_a3_bitNat
  have hmono := putnam_1972_a3_bitNat_floor_mono hx0 m
  omega

private lemma putnam_1972_a3_apply_bitNat {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (f : ℝ → ℝ) (m : ℕ) :
    f (putnam_1972_a3_bitNat x m : ℝ) =
      (1 - (putnam_1972_a3_bitNat x m : ℝ)) * f 0 +
        (putnam_1972_a3_bitNat x m : ℝ) * f 1 := by
  rcases putnam_1972_a3_bitNat_eq_zero_or_one hx0 hx1 m with h | h <;> simp [h]

private lemma putnam_1972_a3_testSeq_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) :
    putnam_1972_a3_testSeq x n ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hbin : putnam_1972_a3_binaryBlock n
  · rw [putnam_1972_a3_testSeq_of_binary hbin]
    rcases putnam_1972_a3_bitNat_eq_zero_or_one hx.1 hx.2
        (putnam_1972_a3_binaryCount n) with h | h <;> simp [h]
  · rw [putnam_1972_a3_testSeq_of_not_binary hbin]
    exact hx

private lemma putnam_1972_a3_sum_testSeq_formula {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ,
      (∑ i ∈ Finset.range n, putnam_1972_a3_testSeq x i) =
        ((n : ℝ) - (putnam_1972_a3_binaryCount n : ℝ)) * x +
          (Nat.floor ((putnam_1972_a3_binaryCount n : ℝ) * x) : ℝ)
  | 0 => by simp [putnam_1972_a3_binaryCount_zero]
  | n + 1 => by
      have ih := putnam_1972_a3_sum_testSeq_formula hx0 hx1 n
      rw [Finset.sum_range_succ, ih]
      by_cases hbin : putnam_1972_a3_binaryBlock n
      · have hcnt :
            putnam_1972_a3_binaryCount (n + 1) = putnam_1972_a3_binaryCount n + 1 :=
          putnam_1972_a3_binaryCount_succ_of_binary hbin
        rw [putnam_1972_a3_testSeq_of_binary hbin, hcnt]
        have hbit := putnam_1972_a3_bitNat_cast_eq (x := x) hx0
          (putnam_1972_a3_binaryCount n)
        rw [hbit]
        norm_num
      · have hcnt :
            putnam_1972_a3_binaryCount (n + 1) = putnam_1972_a3_binaryCount n :=
          putnam_1972_a3_binaryCount_succ_of_not_binary hbin
        rw [putnam_1972_a3_testSeq_of_not_binary hbin, hcnt]
        norm_num [Nat.cast_add, Nat.cast_one]
        ring

private lemma putnam_1972_a3_sum_image_testSeq_formula {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (f : ℝ → ℝ) :
    ∀ n : ℕ,
      (∑ i ∈ Finset.range n, f (putnam_1972_a3_testSeq x i)) =
        ((n : ℝ) - (putnam_1972_a3_binaryCount n : ℝ)) * f x +
          ((putnam_1972_a3_binaryCount n : ℝ) -
              (Nat.floor ((putnam_1972_a3_binaryCount n : ℝ) * x) : ℝ)) * f 0 +
            (Nat.floor ((putnam_1972_a3_binaryCount n : ℝ) * x) : ℝ) * f 1
  | 0 => by simp [putnam_1972_a3_binaryCount_zero]
  | n + 1 => by
      have ih := putnam_1972_a3_sum_image_testSeq_formula hx0 hx1 f n
      rw [Finset.sum_range_succ, ih]
      by_cases hbin : putnam_1972_a3_binaryBlock n
      · have hcnt :
            putnam_1972_a3_binaryCount (n + 1) = putnam_1972_a3_binaryCount n + 1 :=
          putnam_1972_a3_binaryCount_succ_of_binary hbin
        rw [putnam_1972_a3_testSeq_of_binary hbin,
          putnam_1972_a3_apply_bitNat hx0 hx1 f (putnam_1972_a3_binaryCount n), hcnt]
        have hfloor := putnam_1972_a3_floor_succ_eq_floor_add_bitNat (x := x) hx0
          (putnam_1972_a3_binaryCount n)
        rw [hfloor]
        norm_num [Nat.cast_add, Nat.cast_one]
        ring
      · have hcnt :
            putnam_1972_a3_binaryCount (n + 1) = putnam_1972_a3_binaryCount n :=
          putnam_1972_a3_binaryCount_succ_of_not_binary hbin
        rw [putnam_1972_a3_testSeq_of_not_binary hbin, hcnt]
        norm_num [Nat.cast_add, Nat.cast_one]
        ring

private lemma putnam_1972_a3_floor_error_abs_le_one {x : ℝ} (hx0 : 0 ≤ x) (m : ℕ) :
    |(Nat.floor ((m : ℝ) * x) : ℝ) - (m : ℝ) * x| ≤ 1 := by
  have hnonneg : 0 ≤ (m : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx0
  have hle : (Nat.floor ((m : ℝ) * x) : ℝ) ≤ (m : ℝ) * x := Nat.floor_le hnonneg
  have hlt : (m : ℝ) * x < (Nat.floor ((m : ℝ) * x) : ℝ) + 1 :=
    Nat.lt_floor_add_one ((m : ℝ) * x)
  rw [abs_le]
  constructor <;> linarith

private lemma putnam_1972_a3_testSeq_tendsto_cesaro {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    Tendsto (fun n => putnam_1972_a3_cesaroMean (putnam_1972_a3_testSeq x) n)
      atTop (𝓝 x) := by
  have hnorm_bound :
      ∀ᶠ n : ℕ in atTop,
        ‖putnam_1972_a3_cesaroMean (putnam_1972_a3_testSeq x) n - x‖ ≤ 1 / (n : ℝ) := by
    rw [Filter.eventually_atTop]
    refine ⟨1, ?_⟩
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hn0r : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    unfold putnam_1972_a3_cesaroMean
    rw [putnam_1972_a3_sum_testSeq_formula hx0 hx1 n]
    have herr := putnam_1972_a3_floor_error_abs_le_one (x := x) hx0
      (putnam_1972_a3_binaryCount n)
    have hcalc :
        (((n : ℝ) - (putnam_1972_a3_binaryCount n : ℝ)) * x +
            (Nat.floor ((putnam_1972_a3_binaryCount n : ℝ) * x) : ℝ)) / (n : ℝ) - x =
          ((Nat.floor ((putnam_1972_a3_binaryCount n : ℝ) * x) : ℝ) -
              (putnam_1972_a3_binaryCount n : ℝ) * x) / (n : ℝ) := by
      field_simp [hn0r]
      ring
    rw [hcalc]
    rw [Real.norm_eq_abs]
    have hpos : 0 ≤ (n : ℝ) := by positivity
    rw [abs_div, abs_of_nonneg hpos]
    have hnpos : 0 < (n : ℝ) := by positivity
    exact div_le_div_of_nonneg_right herr (le_of_lt hnpos)
  have hnorm0 :
      Tendsto
        (fun n => ‖putnam_1972_a3_cesaroMean (putnam_1972_a3_testSeq x) n - x‖)
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_atTop_nhds_zero_nat ?_ hnorm_bound
    exact Filter.Eventually.of_forall (fun n => norm_nonneg _)
  have hdiff0 :
      Tendsto (fun n => putnam_1972_a3_cesaroMean (putnam_1972_a3_testSeq x) n - x)
        atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
  have hconst : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  have hsum := hdiff0.add hconst
  simpa [sub_add_cancel] using hsum

private lemma putnam_1972_a3_binaryCount_add_of_all_binary (a : ℕ) :
    ∀ m : ℕ, (∀ j < m, putnam_1972_a3_binaryBlock (a + j)) →
      putnam_1972_a3_binaryCount (a + m) = putnam_1972_a3_binaryCount a + m
  | 0, _ => by simp
  | m + 1, h => by
      have hprev : ∀ j < m, putnam_1972_a3_binaryBlock (a + j) :=
        fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self m))
      have hlast : putnam_1972_a3_binaryBlock (a + m) := h m (Nat.lt_succ_self m)
      have ih := putnam_1972_a3_binaryCount_add_of_all_binary a m hprev
      calc
        putnam_1972_a3_binaryCount (a + (m + 1)) =
            putnam_1972_a3_binaryCount ((a + m) + 1) := by
              rw [show a + (m + 1) = (a + m) + 1 by omega]
        _ = putnam_1972_a3_binaryCount (a + m) + 1 :=
              putnam_1972_a3_binaryCount_succ_of_binary hlast
        _ = putnam_1972_a3_binaryCount a + (m + 1) := by
              rw [ih]
              omega

private lemma putnam_1972_a3_binaryCount_add_of_all_not_binary (a : ℕ) :
    ∀ m : ℕ, (∀ j < m, ¬ putnam_1972_a3_binaryBlock (a + j)) →
      putnam_1972_a3_binaryCount (a + m) = putnam_1972_a3_binaryCount a
  | 0, _ => by simp
  | m + 1, h => by
      have hprev : ∀ j < m, ¬ putnam_1972_a3_binaryBlock (a + j) :=
        fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self m))
      have hlast : ¬ putnam_1972_a3_binaryBlock (a + m) := h m (Nat.lt_succ_self m)
      have ih := putnam_1972_a3_binaryCount_add_of_all_not_binary a m hprev
      calc
        putnam_1972_a3_binaryCount (a + (m + 1)) =
            putnam_1972_a3_binaryCount ((a + m) + 1) := by
              rw [show a + (m + 1) = (a + m) + 1 by omega]
        _ = putnam_1972_a3_binaryCount (a + m) :=
              putnam_1972_a3_binaryCount_succ_of_not_binary hlast
        _ = putnam_1972_a3_binaryCount a := ih

private lemma putnam_1972_a3_binaryBlock_of_odd_interval (k n : ℕ)
    (hlo : 2 * 4 ^ k ≤ n) (hhi : n < 4 ^ (k + 1)) :
    putnam_1972_a3_binaryBlock n := by
  have hn0 : n ≠ 0 := by
    have hpos : 0 < 2 * 4 ^ k := by positivity
    exact Nat.ne_of_gt (lt_of_lt_of_le hpos hlo)
  have hlog : Nat.log2 n = 2 * k + 1 := by
    rw [Nat.log2_eq_log_two]
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · simpa [show 2 ^ (2 * k + 1) = 2 * 4 ^ k by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← Nat.pow_mul]
        ring_nf] using hlo
    · simpa [show 2 ^ (2 * k + 1 + 1) = 4 ^ (k + 1) by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← Nat.pow_mul]
        ring_nf] using hhi
  exact ⟨hn0, by rw [hlog]; use k⟩

private lemma putnam_1972_a3_not_binaryBlock_of_even_interval (k n : ℕ)
    (hlo : 4 ^ (k + 1) ≤ n) (hhi : n < 2 * 4 ^ (k + 1)) :
    ¬ putnam_1972_a3_binaryBlock n := by
  have hlog : Nat.log2 n = 2 * k + 2 := by
    rw [Nat.log2_eq_log_two]
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · simpa [show 2 ^ (2 * k + 2) = 4 ^ (k + 1) by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← Nat.pow_mul]
        ring_nf] using hlo
    · simpa [show 2 ^ (2 * k + 2 + 1) = 2 * 4 ^ (k + 1) by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← Nat.pow_mul]
        ring_nf] using hhi
  rintro ⟨_, hodd⟩
  rw [hlog] at hodd
  rcases hodd with ⟨m, hm⟩
  omega

private lemma putnam_1972_a3_four_pow_mod_three (k : ℕ) :
    4 ^ k % 3 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [Nat.pow_succ]
      omega

private lemma putnam_1972_a3_binaryCount_formulas :
    ∀ k : ℕ,
      putnam_1972_a3_binaryCount (2 * 4 ^ k) = 2 * (4 ^ k - 1) / 3 ∧
        putnam_1972_a3_binaryCount (4 ^ (k + 1)) =
          2 * (4 ^ (k + 1) - 1) / 3
  | 0 => by
      have hnot0 : ¬ putnam_1972_a3_binaryBlock 0 := by
        simp [putnam_1972_a3_binaryBlock]
      have hnot1 : ¬ putnam_1972_a3_binaryBlock 1 := by
        rw [putnam_1972_a3_binaryBlock, Nat.log2_eq_log_two]
        simp
      have hC2 : putnam_1972_a3_binaryCount 2 = 0 := by
        calc
          putnam_1972_a3_binaryCount 2 =
              putnam_1972_a3_binaryCount (1 + 1) := by norm_num
          _ = putnam_1972_a3_binaryCount 1 :=
              putnam_1972_a3_binaryCount_succ_of_not_binary hnot1
          _ = putnam_1972_a3_binaryCount (0 + 1) := by norm_num
          _ = putnam_1972_a3_binaryCount 0 :=
              putnam_1972_a3_binaryCount_succ_of_not_binary hnot0
          _ = 0 := putnam_1972_a3_binaryCount_zero
      have hC4 : putnam_1972_a3_binaryCount 4 = 2 := by
        have hadd :=
          putnam_1972_a3_binaryCount_add_of_all_binary 2 2 (by
            intro j hj
            apply putnam_1972_a3_binaryBlock_of_odd_interval 0 (2 + j)
            · norm_num
            · omega)
        have harg : 2 + 2 = 4 := by norm_num
        rw [harg] at hadd
        omega
      constructor
      · simpa using hC2
      · simpa using hC4
  | k + 1 => by
      rcases putnam_1972_a3_binaryCount_formulas k with ⟨ih2, ih4⟩
      have hfalse :
          putnam_1972_a3_binaryCount (4 ^ (k + 1) + 4 ^ (k + 1)) =
            putnam_1972_a3_binaryCount (4 ^ (k + 1)) := by
        apply putnam_1972_a3_binaryCount_add_of_all_not_binary
        intro j hj
        apply putnam_1972_a3_not_binaryBlock_of_even_interval k (4 ^ (k + 1) + j)
        · exact Nat.le_add_right _ _
        · have hlt : 4 ^ (k + 1) + j < 4 ^ (k + 1) + 4 ^ (k + 1) :=
            Nat.add_lt_add_left hj _
          simpa [two_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hlt
      have hfirst_next :
          putnam_1972_a3_binaryCount (2 * 4 ^ (k + 1)) =
            2 * (4 ^ (k + 1) - 1) / 3 := by
        have harg : 2 * 4 ^ (k + 1) = 4 ^ (k + 1) + 4 ^ (k + 1) := by ring
        rw [harg, hfalse, ih4]
      have harg_next :
          4 ^ ((k + 1) + 1) = 2 * 4 ^ (k + 1) + 2 * 4 ^ (k + 1) := by
        rw [Nat.pow_succ]
        ring
      have htrue :
          putnam_1972_a3_binaryCount (2 * 4 ^ (k + 1) + 2 * 4 ^ (k + 1)) =
            putnam_1972_a3_binaryCount (2 * 4 ^ (k + 1)) + 2 * 4 ^ (k + 1) := by
        apply putnam_1972_a3_binaryCount_add_of_all_binary
        intro j hj
        apply putnam_1972_a3_binaryBlock_of_odd_interval (k + 1)
          (2 * 4 ^ (k + 1) + j)
        · exact Nat.le_add_right _ _
        · have hlt :
              2 * 4 ^ (k + 1) + j <
                2 * 4 ^ (k + 1) + 2 * 4 ^ (k + 1) :=
            Nat.add_lt_add_left hj _
          simpa [harg_next] using hlt
      have hsecond_next :
          putnam_1972_a3_binaryCount (4 ^ ((k + 1) + 1)) =
            2 * (4 ^ ((k + 1) + 1) - 1) / 3 := by
        rw [harg_next, htrue, hfirst_next]
        have hmod := putnam_1972_a3_four_pow_mod_three (k + 1)
        omega
      exact ⟨hfirst_next, hsecond_next⟩

private lemma putnam_1972_a3_binaryCount_two_mul_four_pow (k : ℕ) :
    putnam_1972_a3_binaryCount (2 * 4 ^ k) = 2 * (4 ^ k - 1) / 3 :=
  (putnam_1972_a3_binaryCount_formulas k).1

private lemma putnam_1972_a3_binaryCount_four_pow_succ (k : ℕ) :
    putnam_1972_a3_binaryCount (4 ^ (k + 1)) =
      2 * (4 ^ (k + 1) - 1) / 3 :=
  (putnam_1972_a3_binaryCount_formulas k).2

private lemma putnam_1972_a3_cast_count_expr (k : ℕ) :
    (((2 * (4 ^ k - 1)) / 3 : ℕ) : ℝ) =
      2 * ((4 ^ k : ℝ) - 1) / 3 := by
  have hdvd : (3 : ℕ) ∣ 2 * (4 ^ k - 1) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hmod := putnam_1972_a3_four_pow_mod_three k
    omega
  rw [Nat.cast_div hdvd (by norm_num : ((3 : ℕ) : ℝ) ≠ 0)]
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub]
  · norm_num
  · exact Nat.one_le_pow _ _ (by norm_num)

private lemma putnam_1972_a3_binaryCount_ratio_two_mul_four_pow_tendsto :
    Tendsto
      (fun k : ℕ =>
        (putnam_1972_a3_binaryCount (2 * 4 ^ k) : ℝ) / ((2 * 4 ^ k : ℕ) : ℝ))
      atTop (𝓝 ((1 : ℝ) / 3)) := by
  have hpow : Tendsto (fun k : ℕ => (4 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)
  have herr : Tendsto (fun k : ℕ => (1 : ℝ) / ((3 : ℝ) * ((4 : ℝ) ^ k)))
      atTop (𝓝 0) := by
    have hden : Tendsto (fun k : ℕ => (3 : ℝ) * ((4 : ℝ) ^ k)) atTop atTop :=
      hpow.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
    exact hden.const_div_atTop (1 : ℝ)
  have hmain :
      Tendsto (fun k : ℕ => (1 : ℝ) / 3 - (1 : ℝ) / ((3 : ℝ) * ((4 : ℝ) ^ k)))
        atTop (𝓝 ((1 : ℝ) / 3 - 0)) :=
    tendsto_const_nhds.sub herr
  convert hmain using 1
  · ext k
    rw [putnam_1972_a3_binaryCount_two_mul_four_pow,
      putnam_1972_a3_cast_count_expr]
    norm_num [Nat.cast_mul, Nat.cast_pow]
    have hpos : ((4 : ℝ) ^ k) ≠ 0 := by positivity
    field_simp [hpos]
  · ring_nf

private lemma putnam_1972_a3_binaryCount_ratio_four_pow_succ_tendsto :
    Tendsto
      (fun k : ℕ =>
        (putnam_1972_a3_binaryCount (4 ^ (k + 1)) : ℝ) / ((4 ^ (k + 1) : ℕ) : ℝ))
      atTop (𝓝 ((2 : ℝ) / 3)) := by
  have hpow : Tendsto (fun k : ℕ => (4 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)
  have hpow_succ : Tendsto (fun k : ℕ => (4 : ℝ) ^ (k + 1)) atTop atTop :=
    hpow.comp (Filter.tendsto_add_atTop_nat 1)
  have herr : Tendsto (fun k : ℕ => (2 : ℝ) / ((3 : ℝ) * ((4 : ℝ) ^ (k + 1))))
      atTop (𝓝 0) := by
    have hden : Tendsto (fun k : ℕ => (3 : ℝ) * ((4 : ℝ) ^ (k + 1))) atTop atTop :=
      hpow_succ.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
    exact hden.const_div_atTop (2 : ℝ)
  have hmain :
      Tendsto (fun k : ℕ => (2 : ℝ) / 3 - (2 : ℝ) / ((3 : ℝ) * ((4 : ℝ) ^ (k + 1))))
        atTop (𝓝 ((2 : ℝ) / 3 - 0)) :=
    tendsto_const_nhds.sub herr
  convert hmain using 1
  · ext k
    rw [putnam_1972_a3_binaryCount_four_pow_succ,
      putnam_1972_a3_cast_count_expr]
    norm_num [Nat.cast_mul, Nat.cast_pow]
    have hpos : ((4 : ℝ) ^ (k + 1)) ≠ 0 := by positivity
    field_simp [hpos]
  · ring_nf

private lemma putnam_1972_a3_floor_mul_div_tendsto
    {c n : ℕ → ℕ} {r x : ℝ} (hx0 : 0 ≤ x)
    (hcn : Tendsto (fun k => (c k : ℝ) / (n k : ℝ)) atTop (𝓝 r))
    (hn : Tendsto (fun k => (n k : ℝ)) atTop atTop) :
    Tendsto (fun k => (Nat.floor ((c k : ℝ) * x) : ℝ) / (n k : ℝ))
      atTop (𝓝 (r * x)) := by
  have hsmall : Tendsto (fun k => (1 : ℝ) / (n k : ℝ)) atTop (𝓝 0) :=
    hn.const_div_atTop (1 : ℝ)
  have hnorm_bound :
      ∀ᶠ k : ℕ in atTop,
        ‖((Nat.floor ((c k : ℝ) * x) : ℝ) - (c k : ℝ) * x) / (n k : ℝ)‖ ≤
          (1 : ℝ) / (n k : ℝ) := by
    have hnpos_ev : ∀ᶠ k : ℕ in atTop, (0 : ℝ) < (n k : ℝ) :=
      hn.eventually (Ioi_mem_atTop (0 : ℝ))
    filter_upwards [hnpos_ev] with k hnpos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hnpos]
    exact div_le_div_of_nonneg_right
      (putnam_1972_a3_floor_error_abs_le_one hx0 (c k)) hnpos.le
  have hnorm0 :
      Tendsto
        (fun k => ‖((Nat.floor ((c k : ℝ) * x) : ℝ) - (c k : ℝ) * x) /
          (n k : ℝ)‖)
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hsmall ?_ hnorm_bound
    exact Filter.Eventually.of_forall (fun k => norm_nonneg _)
  have herr0 :
      Tendsto
        (fun k => ((Nat.floor ((c k : ℝ) * x) : ℝ) - (c k : ℝ) * x) /
          (n k : ℝ))
        atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
  have hmain :
      Tendsto
        (fun k => ((c k : ℝ) / (n k : ℝ)) * x +
          ((Nat.floor ((c k : ℝ) * x) : ℝ) - (c k : ℝ) * x) /
            (n k : ℝ))
        atTop (𝓝 (r * x + 0)) :=
    (hcn.mul tendsto_const_nhds).add herr0
  convert hmain using 1
  · ext k
    ring
  · ring_nf

private lemma putnam_1972_a3_image_testSeq_subseq_tendsto {x r : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (f : ℝ → ℝ) {n : ℕ → ℕ}
    (hnpos : ∀ k : ℕ, n k ≠ 0)
    (hratio :
      Tendsto
        (fun k : ℕ => (putnam_1972_a3_binaryCount (n k) : ℝ) / (n k : ℝ))
        atTop (𝓝 r))
    (hnR : Tendsto (fun k : ℕ => (n k : ℝ)) atTop atTop) :
    Tendsto
      (fun k : ℕ =>
        putnam_1972_a3_cesaroMean (fun i => f (putnam_1972_a3_testSeq x i)) (n k))
      atTop (𝓝 ((1 - r) * f x + (r * (1 - x)) * f 0 + (r * x) * f 1)) := by
  have hfloor :
      Tendsto
        (fun k : ℕ =>
          (Nat.floor ((putnam_1972_a3_binaryCount (n k) : ℝ) * x) : ℝ) /
            (n k : ℝ))
        atTop (𝓝 (r * x)) :=
    putnam_1972_a3_floor_mul_div_tendsto (c := fun k => putnam_1972_a3_binaryCount (n k))
      (n := n) hx0 hratio hnR
  have hA :
      Tendsto
        (fun k : ℕ => (1 - (putnam_1972_a3_binaryCount (n k) : ℝ) / (n k : ℝ)) *
          f x)
        atTop (𝓝 ((1 - r) * f x)) :=
    (tendsto_const_nhds.sub hratio).mul tendsto_const_nhds
  have hB :
      Tendsto
        (fun k : ℕ =>
          ((putnam_1972_a3_binaryCount (n k) : ℝ) / (n k : ℝ) -
              (Nat.floor ((putnam_1972_a3_binaryCount (n k) : ℝ) * x) : ℝ) /
                (n k : ℝ)) * f 0)
        atTop (𝓝 ((r - r * x) * f 0)) :=
    (hratio.sub hfloor).mul tendsto_const_nhds
  have hC :
      Tendsto
        (fun k : ℕ =>
          ((Nat.floor ((putnam_1972_a3_binaryCount (n k) : ℝ) * x) : ℝ) /
            (n k : ℝ)) * f 1)
        atTop (𝓝 ((r * x) * f 1)) :=
    hfloor.mul tendsto_const_nhds
  have hsum := (hA.add hB).add hC
  have hlim :
      Tendsto
        (fun k : ℕ =>
          (1 - (putnam_1972_a3_binaryCount (n k) : ℝ) / (n k : ℝ)) * f x +
            ((putnam_1972_a3_binaryCount (n k) : ℝ) / (n k : ℝ) -
                (Nat.floor ((putnam_1972_a3_binaryCount (n k) : ℝ) * x) : ℝ) /
                  (n k : ℝ)) * f 0 +
              ((Nat.floor ((putnam_1972_a3_binaryCount (n k) : ℝ) * x) : ℝ) /
                (n k : ℝ)) * f 1)
        atTop (𝓝 ((1 - r) * f x + (r * (1 - x)) * f 0 + (r * x) * f 1)) := by
    convert hsum using 1
    ring_nf
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards with k
  unfold putnam_1972_a3_cesaroMean
  rw [putnam_1972_a3_sum_image_testSeq_formula hx0 hx1 f (n k)]
  have hn0r : (n k : ℝ) ≠ 0 := by exact_mod_cast hnpos k
  field_simp [hn0r]

/--
We call a function $f$ from $[0,1]$ to the reals to be supercontinuous on $[0,1]$ if the Cesaro-limit exists for the sequence $f(x_1), f(x_2), f(x_3), \dots$ whenever it does for the sequence $x_1, x_2, x_3 \dots$. Find all supercontinuous functions on $[0,1]$.
-/
theorem putnam_1972_a3
    (climit_exists : (ℕ → ℝ) → Prop)
    (supercontinuous : (ℝ → ℝ) → Prop)
    (hclimit_exists : ∀ x, climit_exists x ↔ ∃ C : ℝ, Tendsto (fun n => (∑ i ∈ Finset.range n, (x i))/(n : ℝ)) atTop (𝓝 C))
    (hsupercontinuous : ∀ f, supercontinuous f ↔ ∀ (x : ℕ → ℝ), (∀ i : ℕ, x i ∈ Icc 0 1) → climit_exists x → climit_exists (fun i => f (x i))) :
    {f | supercontinuous f} = putnam_1972_a3_solution :=
  by
  classical
  have hclimit_exists' :
      ∀ x, climit_exists x ↔
        ∃ C : ℝ, Tendsto (fun n => putnam_1972_a3_cesaroMean x n) atTop (𝓝 C) := by
    intro x
    simpa [putnam_1972_a3_cesaroMean] using hclimit_exists x
  ext f
  constructor
  · intro hf
    refine ⟨f 1 - f 0, f 0, ?_⟩
    intro x hx
    have hfseq :
        ∀ (xseq : ℕ → ℝ), (∀ i : ℕ, xseq i ∈ Icc 0 1) →
          climit_exists xseq → climit_exists (fun i => f (xseq i)) :=
      (hsupercontinuous f).mp hf
    have hcx : climit_exists (putnam_1972_a3_testSeq x) := by
      rw [hclimit_exists']
      exact ⟨x, putnam_1972_a3_testSeq_tendsto_cesaro hx.1 hx.2⟩
    have hcy :
        climit_exists (fun i => f (putnam_1972_a3_testSeq x i)) :=
      hfseq (putnam_1972_a3_testSeq x)
        (putnam_1972_a3_testSeq_mem_Icc hx) hcx
    rw [hclimit_exists'] at hcy
    rcases hcy with ⟨L, hL⟩
    have hpowNat : Tendsto (fun k : ℕ => (4 : ℕ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 4)
    have hn1Nat : Tendsto (fun k : ℕ => 2 * (4 : ℕ) ^ k) atTop atTop :=
      Filter.tendsto_atTop_mono
        (fun k => Nat.le_mul_of_pos_left ((4 : ℕ) ^ k) (by norm_num : 0 < 2))
        hpowNat
    have hn2Nat : Tendsto (fun k : ℕ => (4 : ℕ) ^ (k + 1)) atTop atTop :=
      hpowNat.comp (Filter.tendsto_add_atTop_nat 1)
    have hn1R : Tendsto (fun k : ℕ => ((2 * (4 : ℕ) ^ k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hn1Nat
    have hn2R : Tendsto (fun k : ℕ => (((4 : ℕ) ^ (k + 1) : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hn2Nat
    have hL1 :
        Tendsto
          (fun k : ℕ =>
            putnam_1972_a3_cesaroMean
              (fun i => f (putnam_1972_a3_testSeq x i)) (2 * 4 ^ k))
          atTop (𝓝 L) :=
      hL.comp hn1Nat
    have hL2 :
        Tendsto
          (fun k : ℕ =>
            putnam_1972_a3_cesaroMean
              (fun i => f (putnam_1972_a3_testSeq x i)) (4 ^ (k + 1)))
          atTop (𝓝 L) :=
      hL.comp hn2Nat
    have hE1 :
        Tendsto
          (fun k : ℕ =>
            putnam_1972_a3_cesaroMean
              (fun i => f (putnam_1972_a3_testSeq x i)) (2 * 4 ^ k))
          atTop
            (𝓝 ((1 - (1 : ℝ) / 3) * f x +
              (((1 : ℝ) / 3) * (1 - x)) * f 0 +
                (((1 : ℝ) / 3) * x) * f 1)) :=
      putnam_1972_a3_image_testSeq_subseq_tendsto (x := x) (r := (1 : ℝ) / 3)
        hx.1 hx.2 f
        (n := fun k : ℕ => 2 * 4 ^ k)
        (fun k => Nat.ne_of_gt (by positivity))
        putnam_1972_a3_binaryCount_ratio_two_mul_four_pow_tendsto hn1R
    have hE2 :
        Tendsto
          (fun k : ℕ =>
            putnam_1972_a3_cesaroMean
              (fun i => f (putnam_1972_a3_testSeq x i)) (4 ^ (k + 1)))
          atTop
            (𝓝 ((1 - (2 : ℝ) / 3) * f x +
              (((2 : ℝ) / 3) * (1 - x)) * f 0 +
                (((2 : ℝ) / 3) * x) * f 1)) :=
      putnam_1972_a3_image_testSeq_subseq_tendsto (x := x) (r := (2 : ℝ) / 3)
        hx.1 hx.2 f
        (n := fun k : ℕ => 4 ^ (k + 1))
        (fun k => Nat.ne_of_gt (by positivity))
        putnam_1972_a3_binaryCount_ratio_four_pow_succ_tendsto hn2R
    have hsame :
        (1 - (1 : ℝ) / 3) * f x + (((1 : ℝ) / 3) * (1 - x)) * f 0 +
            (((1 : ℝ) / 3) * x) * f 1 =
          (1 - (2 : ℝ) / 3) * f x + (((2 : ℝ) / 3) * (1 - x)) * f 0 +
            (((2 : ℝ) / 3) * x) * f 1 := by
      exact (tendsto_nhds_unique hL1 hE1).symm.trans (tendsto_nhds_unique hL2 hE2)
    have hxaff : f x = (1 - x) * f 0 + x * f 1 := by
      linarith
    calc
      f x = (1 - x) * f 0 + x * f 1 := hxaff
      _ = (f 1 - f 0) * x + f 0 := by ring
  · intro hf
    rcases hf with ⟨A, B, haffine⟩
    exact putnam_1972_a3_affine_supercontinuous
      climit_exists supercontinuous hclimit_exists' hsupercontinuous haffine
