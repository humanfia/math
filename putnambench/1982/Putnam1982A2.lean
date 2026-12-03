import Mathlib

open Set Function Filter Topology Polynomial Real

abbrev putnam_1982_a2_solution : Prop := True
-- True

noncomputable def putnam_1982_a2_majorant (n : ℕ) : ℝ :=
  if n ≤ 1 then 2 else 2 / ((n : ℝ) * (Nat.log2 n : ℝ) ^ 2)

lemma putnam_1982_a2_majorant_nonneg :
    ∀ n : ℕ, 0 ≤ putnam_1982_a2_majorant n := by
  intro n
  unfold putnam_1982_a2_majorant
  by_cases hn : n ≤ 1
  · simp [hn]
  · have hn2 : 2 ≤ n := by omega
    have hlognat : 0 < Nat.log2 n := by
      rw [Nat.log2_eq_log_two]
      exact Nat.log_pos Nat.one_lt_two hn2
    positivity

lemma putnam_1982_a2_majorant_le_two {n : ℕ} (hn : 2 ≤ n) :
    putnam_1982_a2_majorant n ≤ 2 := by
  unfold putnam_1982_a2_majorant
  have hn1 : ¬ n ≤ 1 := by omega
  simp [hn1]
  have hlognat : 0 < Nat.log2 n := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_pos Nat.one_lt_two hn
  have hden_ge_one : (1 : ℝ) ≤ (n : ℝ) * (Nat.log2 n : ℝ) ^ 2 := by
    have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_ge_one : (1 : ℝ) ≤ (Nat.log2 n : ℝ) := by exact_mod_cast hlognat
    have hsq_ge_one : (1 : ℝ) ≤ (Nat.log2 n : ℝ) ^ 2 := one_le_pow₀ hlog_ge_one
    simpa using
      mul_le_mul hn_ge_one hsq_ge_one (by norm_num : (0 : ℝ) ≤ 1)
        (by positivity : (0 : ℝ) ≤ (n : ℝ))
  simpa using
    div_le_div_of_nonneg_left (a := (2 : ℝ))
      (b := (n : ℝ) * (Nat.log2 n : ℝ) ^ 2) (c := 1)
      (by norm_num) (by norm_num) hden_ge_one

lemma putnam_1982_a2_majorant_antitone :
    ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n →
      putnam_1982_a2_majorant n ≤ putnam_1982_a2_majorant m := by
  intro m n hm hmn
  by_cases hm1 : m ≤ 1
  · have hm_eq : m = 1 := by omega
    subst m
    by_cases hn1 : n ≤ 1
    · have hn_eq : n = 1 := by omega
      subst n
      simp [putnam_1982_a2_majorant]
    · have hn2 : 2 ≤ n := by omega
      simpa [putnam_1982_a2_majorant] using putnam_1982_a2_majorant_le_two hn2
  · have hm2 : 2 ≤ m := by omega
    have hn2 : 2 ≤ n := by omega
    unfold putnam_1982_a2_majorant
    have hn1 : ¬ n ≤ 1 := by omega
    simp [hm1, hn1]
    have hlogm_nat : 0 < Nat.log2 m := by
      rw [Nat.log2_eq_log_two]
      exact Nat.log_pos Nat.one_lt_two hm2
    have hdenm_pos : 0 < (m : ℝ) * (Nat.log2 m : ℝ) ^ 2 := by positivity
    have hden_le :
        (m : ℝ) * (Nat.log2 m : ℝ) ^ 2 ≤
          (n : ℝ) * (Nat.log2 n : ℝ) ^ 2 := by
      have hm_cast : (m : ℝ) ≤ n := by exact_mod_cast hmn
      have hlog_le_nat : Nat.log2 m ≤ Nat.log2 n := by
        rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
        exact Nat.log_mono_right hmn
      have hlog_le : (Nat.log2 m : ℝ) ≤ (Nat.log2 n : ℝ) := by
        exact_mod_cast hlog_le_nat
      exact mul_le_mul hm_cast (pow_le_pow_left₀ (by positivity) hlog_le 2)
        (sq_nonneg _) (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) hdenm_pos hden_le

lemma putnam_1982_a2_majorant_condensed_tail (k : ℕ) :
    (2 : ℝ) ^ (k + 1) * putnam_1982_a2_majorant (2 ^ (k + 1)) =
      2 / (((k + 1 : ℕ) : ℝ) ^ 2) := by
  unfold putnam_1982_a2_majorant
  have hpow_gt_one : ¬ 2 ^ (k + 1) ≤ 1 := by
    have h : 1 < 2 ^ (k + 1) := by
      exact Nat.one_lt_pow (by omega) Nat.one_lt_two
    omega
  simp [hpow_gt_one, Nat.log2_eq_log_two, Nat.log_pow Nat.one_lt_two]
  have hpos : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  field_simp [hpos]

lemma putnam_1982_a2_majorant_summable :
    Summable putnam_1982_a2_majorant := by
  refine (summable_condensed_iff_of_nonneg putnam_1982_a2_majorant_nonneg
    putnam_1982_a2_majorant_antitone).1 ?_
  have htail :
      Summable fun k : ℕ =>
        (2 : ℝ) ^ (k + 1) * putnam_1982_a2_majorant (2 ^ (k + 1)) := by
    have hs :
        Summable fun k : ℕ => 2 * (1 / (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ))) := by
      have hs0 :
          Summable fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ)) := by
        have hsbase : Summable fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ (2 : ℕ)) := by
          exact Real.summable_one_div_nat_pow.mpr (by norm_num)
        exact (summable_nat_add_iff (G := ℝ) 1).2 hsbase
      exact hs0.mul_left 2
    refine hs.congr fun k => ?_
    rw [putnam_1982_a2_majorant_condensed_tail k]
    ring
  exact (summable_nat_add_iff (G := ℝ) 1).1 htail

lemma putnam_1982_a2_B_bound (n : ℕ) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ Real.logb n 2) ≤ 2 * (n : ℝ) := by
  have hxnonneg : 0 ≤ Real.logb (n : ℝ) 2 := by
    exact Real.logb_nonneg (by exact_mod_cast hn) (by norm_num : (1 : ℝ) ≤ 2)
  calc
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ Real.logb n 2)
        ≤ ∑ k ∈ Finset.Icc 1 n, (2 : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro k hk
          have hk_nonneg : 0 ≤ (k : ℝ) := by positivity
          have hkle : (k : ℝ) ≤ n := by
            exact_mod_cast (Finset.mem_Icc.mp hk).2
          calc
            (k : ℝ) ^ Real.logb n 2 ≤ (n : ℝ) ^ Real.logb n 2 :=
              Real.rpow_le_rpow hk_nonneg hkle hxnonneg
            _ = (2 : ℝ) := by
              exact Real.rpow_logb (by positivity : 0 < (n : ℝ))
                (by exact_mod_cast (by omega : n ≠ 1)) (by norm_num : (0 : ℝ) < 2)
    _ = 2 * (n : ℝ) := by
          simp [Nat.card_Icc]
          ring

lemma putnam_1982_a2_den_bound {n : ℕ} (hn : 2 ≤ n) {A : ℝ}
    (hA : A ≤ 2 * (n : ℝ)) :
    A / ((n : ℝ) * Real.logb 2 n) ^ 2 ≤ putnam_1982_a2_majorant n := by
  unfold putnam_1982_a2_majorant
  have hn1 : ¬ n ≤ 1 := by omega
  simp [hn1]
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hn)
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by
    exact Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hden_nonneg : 0 ≤ ((n : ℝ) * Real.logb 2 n) ^ 2 := sq_nonneg _
  calc
    A / ((n : ℝ) * Real.logb 2 n) ^ 2
        ≤ (2 * (n : ℝ)) / ((n : ℝ) * Real.logb 2 n) ^ 2 :=
          div_le_div_of_nonneg_right hA hden_nonneg
    _ = 2 / ((n : ℝ) * (Real.logb 2 n) ^ 2) := by
          field_simp [hnpos.ne', hlog_pos.ne']
    _ ≤ 2 / ((n : ℝ) * (Nat.log2 n : ℝ) ^ 2) := by
          have hlog2_nat_pos : 0 < Nat.log2 n := by
            rw [Nat.log2_eq_log_two]
            exact Nat.log_pos Nat.one_lt_two hn
          have hlog_le : (Nat.log2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
            exact Real.log2_le_logb n
          have hden2_pos : 0 < (n : ℝ) * (Nat.log2 n : ℝ) ^ 2 := by positivity
          have hden_le :
              (n : ℝ) * (Nat.log2 n : ℝ) ^ 2 ≤
                (n : ℝ) * (Real.logb 2 n) ^ 2 := by
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog_le 2)
              (by positivity)
          exact div_le_div_of_nonneg_left (by norm_num) hden2_pos hden_le

lemma putnam_1982_a2_term_nonneg
    (B : ℕ → ℝ → ℝ)
    (hB : B = fun (n : ℕ) (x : ℝ) ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ x)
    (f : ℕ → ℝ)
    (hf : f = fun n ↦ B n (logb n 2) / (n * logb 2 n) ^ 2)
    {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ f n := by
  rw [hf, hB]
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by
    exact Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  positivity

lemma putnam_1982_a2_term_le_majorant
    (B : ℕ → ℝ → ℝ)
    (hB : B = fun (n : ℕ) (x : ℝ) ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ x)
    (f : ℕ → ℝ)
    (hf : f = fun n ↦ B n (logb n 2) / (n * logb 2 n) ^ 2)
    {n : ℕ} (hn : 2 ≤ n) :
    f n ≤ putnam_1982_a2_majorant n := by
  rw [hf, hB]
  exact putnam_1982_a2_den_bound hn (putnam_1982_a2_B_bound n hn)

lemma putnam_1982_a2_sum_Icc_two_eq_range (f : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.Icc 2 N, f j) = ∑ i ∈ Finset.range (N - 1), f (i + 2) := by
  let e : ℕ ↪ ℕ := addRightEmbedding 2
  have hmap : (Finset.range (N - 1)).map e = Finset.Icc 2 N := by
    ext j
    simp [e, Finset.mem_range]
    constructor
    · intro h
      rcases h with ⟨i, hi, rfl⟩
      omega
    · intro h
      refine ⟨j - 2, ?_, by omega⟩
      omega
  rw [← hmap]
  simp [e, Finset.sum_map]

/--
Let $B_n(x) = 1^x + 2^x + \dots + n^x$ and let $f(n) = \frac{B_n(\log_n 2)}{(n \log_2 n)^2}$. Does $f(2) + f(3) + f(4) + \dots$ converge?
-/
theorem putnam_1982_a2
(B : ℕ → ℝ → ℝ)
(hB : B = fun (n : ℕ) (x : ℝ) ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ x)
(f : ℕ → ℝ)
(hf : f = fun n ↦ B n (logb n 2) / (n * logb 2 n) ^ 2)
: (∃ L : ℝ, Tendsto (fun N ↦ ∑ j ∈ Finset.Icc 2 N, f j) atTop (𝓝 L)) ↔ putnam_1982_a2_solution :=
by
  constructor
  · intro _
    trivial
  · intro _
    have hmajorant_shift :
        Summable fun i : ℕ => putnam_1982_a2_majorant (i + 2) :=
      (summable_nat_add_iff (G := ℝ) 2).2 putnam_1982_a2_majorant_summable
    have hf_shift : Summable fun i : ℕ => f (i + 2) := by
      refine Summable.of_norm_bounded hmajorant_shift ?_
      intro i
      have hi2 : 2 ≤ i + 2 := by omega
      have hnonneg := putnam_1982_a2_term_nonneg B hB f hf hi2
      have hle := putnam_1982_a2_term_le_majorant B hB f hf hi2
      simpa [Real.norm_of_nonneg hnonneg] using hle
    refine ⟨∑' i : ℕ, f (i + 2), ?_⟩
    have htend : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, f (i + 2)) atTop
        (𝓝 (∑' i : ℕ, f (i + 2))) := hf_shift.hasSum.tendsto_sum_nat
    have htend_sub :
        Tendsto (fun N : ℕ => ∑ i ∈ Finset.range (N - 1), f (i + 2)) atTop
          (𝓝 (∑' i : ℕ, f (i + 2))) :=
      htend.comp (tendsto_sub_atTop_nat 1)
    exact htend_sub.congr'
      (Eventually.of_forall fun N => (putnam_1982_a2_sum_Icc_two_eq_range f N).symm)
