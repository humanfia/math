import Mathlib

open Set Function Filter Topology

private lemma putnam_1964_a5_prefix_pos
    {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 < a n) (n : ℕ) :
    0 < ∑ i ∈ Finset.range (n + 1), a i := by
  exact Finset.sum_pos' (fun i _ => (ha i).le) ⟨n, by simp, ha n⟩

private lemma putnam_1964_a5_term_le_block
    {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 < a n) (n : ℕ) :
    (n + 1 : ℝ) / (∑ i ∈ Finset.range (n + 1), a i) ≤
      ∑ i ∈ Finset.Ico (n / 2) (n + 1), (4 : ℝ) / (i + 1) * (1 / a i) := by
  let s : Finset ℕ := Finset.Ico (n / 2) (n + 1)
  let A : ℝ := ∑ i ∈ s, a i
  let B : ℝ := ∑ i ∈ s, 1 / a i
  have hn_mem_s : n ∈ s := by
    simp [s, Nat.div_le_self]
  have hApos : 0 < A := by
    exact Finset.sum_pos' (fun i _ => (ha i).le) ⟨n, hn_mem_s, ha n⟩
  have hs_card : (s.card : ℝ) = (n + 1 - n / 2 : ℕ) := by
    simp [s, Nat.card_Ico]
  have hs_sum_one : (∑ _i ∈ s, (1 : ℝ)) = (s.card : ℝ) := by
    simp
  have htitu :
      (s.card : ℝ) ^ 2 / A ≤ B := by
    have h := Finset.sq_sum_div_le_sum_sq_div (s := s) (f := fun _ : ℕ => (1 : ℝ))
      (g := a) (fun i _ => ha i)
    simpa [A, B, hs_sum_one] using h
  have hA_le_prefix : A ≤ ∑ i ∈ Finset.range (n + 1), a i := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro i hi
      simp [s] at hi ⊢
      exact hi.2
    · intro i _ _; exact (ha i).le
  have hprefix_step :
      (n + 1 : ℝ) / (∑ i ∈ Finset.range (n + 1), a i) ≤
        (n + 1 : ℝ) / A :=
    div_le_div_of_nonneg_left (by positivity) hApos hA_le_prefix
  have hcard_nat : n + 1 ≤ 2 * (n + 1 - n / 2) := by omega
  have hcard_sq : ((n + 1 : ℝ) ^ 2) ≤ (4 : ℝ) * (s.card : ℝ) ^ 2 := by
    have hcard_real : (n + 1 : ℝ) ≤ (2 : ℝ) * (s.card : ℝ) := by
      rw [hs_card]
      exact_mod_cast hcard_nat
    nlinarith [sq_nonneg ((n + 1 : ℝ) - 2 * (s.card : ℝ))]
  have htitu_mul : (s.card : ℝ) ^ 2 ≤ B * A := by
    exact (div_le_iff₀ hApos).mp htitu
  have hmul : ((n + 1 : ℝ) ^ 2) ≤ (4 : ℝ) * B * A := by
    nlinarith
  have hcoef :
      (n + 1 : ℝ) / A ≤ (4 : ℝ) * B / (n + 1) := by
    have hnpos : 0 < (n + 1 : ℝ) := by positivity
    rw [div_le_div_iff₀ hApos hnpos]
    nlinarith
  have hweighted :
      (4 : ℝ) * B / (n + 1) ≤
        ∑ i ∈ s, (4 : ℝ) / (i + 1) * (1 / a i) := by
    calc
      (4 : ℝ) * B / (n + 1)
          = ((4 : ℝ) / (n + 1)) * B := by ring
      _ = ∑ i ∈ s, ((4 : ℝ) / (n + 1)) * (1 / a i) := by
              simp [B, Finset.mul_sum]
      _ ≤ ∑ i ∈ s, (4 : ℝ) / (i + 1) * (1 / a i) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          have hi_le : i ≤ n := by
            have hi' := (Finset.mem_Ico.mp hi).2
            exact Nat.lt_succ_iff.mp hi'
          have hden : (i + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hi_le
          have hfrac : (4 : ℝ) / (n + 1) ≤ (4 : ℝ) / (i + 1) := by
            have hipos : 0 < (i + 1 : ℝ) := by positivity
            exact div_le_div_of_nonneg_left (by norm_num) hipos hden
          exact mul_le_mul_of_nonneg_right hfrac (div_nonneg zero_le_one (ha i).le)
  exact hprefix_step.trans (hcoef.trans hweighted)

private lemma putnam_1964_a5_fiber_card_le (N i : ℕ) :
    ((Finset.range N).filter fun n => i ∈ Finset.Ico (n / 2) (n + 1)).card ≤ 2 * (i + 1) := by
  calc
    ((Finset.range N).filter fun n => i ∈ Finset.Ico (n / 2) (n + 1)).card
        ≤ (Finset.range (2 * (i + 1))).card := by
          refine Finset.card_le_card ?_
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hn ⊢
          have hdiv : n / 2 ≤ i := hn.2.1
          have hdivlt : n / 2 < i + 1 := Nat.lt_succ_of_le hdiv
          simpa [Nat.mul_comm] using Nat.lt_mul_of_div_lt hdivlt (by norm_num : 0 < 2)
    _ = 2 * (i + 1) := by simp

private lemma putnam_1964_a5_partial_bound
    {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 < a n) (N : ℕ) :
    ∑ n ∈ Finset.range N, (n + 1 : ℝ) / (∑ i ∈ Finset.range (n + 1), a i) ≤
      (8 : ℝ) * ∑ i ∈ Finset.range N, 1 / a i := by
  let F : ℕ → ℝ := fun i => (4 : ℝ) / (i + 1) * (1 / a i)
  have hterm :
      ∑ n ∈ Finset.range N, (n + 1 : ℝ) / (∑ i ∈ Finset.range (n + 1), a i) ≤
        ∑ n ∈ Finset.range N, ∑ i ∈ Finset.Ico (n / 2) (n + 1), F i := by
    refine Finset.sum_le_sum ?_
    intro n _
    simpa [F] using putnam_1964_a5_term_le_block (a := a) ha n
  have hblocks :
      ∑ n ∈ Finset.range N, ∑ i ∈ Finset.Ico (n / 2) (n + 1), F i =
        ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range N,
          (if i ∈ Finset.Ico (n / 2) (n + 1) then F i else 0 : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hsub : Finset.Ico (n / 2) (n + 1) ⊆ Finset.range N := by
      intro i hi
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
      exact Finset.mem_range.mpr (lt_of_le_of_lt hi_le (Finset.mem_range.mp hn))
    have hfilter :
        (Finset.range N).filter (fun i => i ∈ Finset.Ico (n / 2) (n + 1)) =
          Finset.Ico (n / 2) (n + 1) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · intro hi
        exact hi.2
      · intro hi
        exact ⟨hsub hi, hi⟩
    rw [← Finset.sum_filter, hfilter]
  have hswap :
      ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range N,
          (if i ∈ Finset.Ico (n / 2) (n + 1) then F i else 0 : ℝ) =
        ∑ i ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (if i ∈ Finset.Ico (n / 2) (n + 1) then F i else 0 : ℝ) := by
    exact Finset.sum_comm
  have hinner_bound :
      ∑ i ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (if i ∈ Finset.Ico (n / 2) (n + 1) then F i else 0 : ℝ) ≤
        ∑ i ∈ Finset.range N, (8 : ℝ) * (1 / a i) := by
    refine Finset.sum_le_sum ?_
    intro i _
    let T : Finset ℕ := (Finset.range N).filter fun n => i ∈ Finset.Ico (n / 2) (n + 1)
    have hsum_filter :
        ∑ n ∈ Finset.range N, (if i ∈ Finset.Ico (n / 2) (n + 1) then F i else 0 : ℝ) =
          ∑ n ∈ T, F i := by
      dsimp [T]
      rw [← Finset.sum_filter]
    have hsum_const : (∑ n ∈ T, F i) = (T.card : ℝ) * F i := by
      simp [F, nsmul_eq_mul]
    have hcard : (T.card : ℝ) ≤ (2 * (i + 1) : ℕ) := by
      exact_mod_cast putnam_1964_a5_fiber_card_le N i
    have hF_nonneg : 0 ≤ F i := by
      dsimp [F]
      exact mul_nonneg (div_nonneg (by norm_num) (by positivity))
        (div_nonneg zero_le_one (ha i).le)
    calc
      ∑ n ∈ Finset.range N, (if i ∈ Finset.Ico (n / 2) (n + 1) then F i else 0 : ℝ)
          = (T.card : ℝ) * F i := by rw [hsum_filter, hsum_const]
      _ ≤ (2 * (i + 1) : ℕ) * F i := by
          exact mul_le_mul_of_nonneg_right hcard hF_nonneg
      _ = (8 : ℝ) * (1 / a i) := by
          rw [show ((2 * (i + 1) : ℕ) : ℝ) = (2 : ℝ) * (i + 1) by norm_num]
          dsimp [F]
          field_simp
          ring
  calc
    ∑ n ∈ Finset.range N, (n + 1 : ℝ) / (∑ i ∈ Finset.range (n + 1), a i)
        ≤ ∑ n ∈ Finset.range N, ∑ i ∈ Finset.Ico (n / 2) (n + 1), F i := hterm
    _ = ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range N,
          (if i ∈ Finset.Ico (n / 2) (n + 1) then F i else 0 : ℝ) := hblocks
    _ = ∑ i ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (if i ∈ Finset.Ico (n / 2) (n + 1) then F i else 0 : ℝ) := hswap
    _ ≤ ∑ i ∈ Finset.range N, (8 : ℝ) * (1 / a i) := hinner_bound
    _ = (8 : ℝ) * ∑ i ∈ Finset.range N, 1 / a i := by
      simp [Finset.mul_sum]

/--
Prove that there exists a constant $k$ such that for any sequence $a_i$ of positive numbers,
\[
\sum_{n=1}^{\infty} \frac{n}{a_1 + a_2 + \dots + a_n} \leq k \sum_{n=1}^{\infty}\frac{1}{a_n}.
\]
-/
theorem putnam_1964_a5
    (pa : (ℕ → ℝ) → Prop)
    (hpa : ∀ a, pa a ↔ (∀ n : ℕ, a n > 0) ∧ ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, 1 / a n) atTop (𝓝 L)) :
    ∃ k : ℝ, ∀ a : ℕ → ℝ, pa a →
      ∑' n : ℕ, (n + 1) / (∑ i ∈ Finset.range (n + 1), a i) ≤ k * ∑' n : ℕ, 1 / a n :=
by
  refine ⟨8, ?_⟩
  intro a hpa_a
  rcases (hpa a).mp hpa_a with ⟨ha, L, hL⟩
  have hb_nonneg : ∀ n : ℕ, 0 ≤ 1 / a n := fun n => div_nonneg zero_le_one (ha n).le
  have hb_hasSum : HasSum (fun n : ℕ => 1 / a n) L :=
    (hasSum_iff_tendsto_nat_of_nonneg hb_nonneg L).mpr hL
  have hb_summable : Summable fun n : ℕ => 1 / a n := hb_hasSum.summable
  have hlhs_nonneg :
      ∀ n : ℕ, 0 ≤ (n + 1 : ℝ) / (∑ i ∈ Finset.range (n + 1), a i) := by
    intro n
    exact div_nonneg (by positivity) (putnam_1964_a5_prefix_pos ha n).le
  refine Real.tsum_le_of_sum_range_le hlhs_nonneg ?_
  intro N
  calc
    ∑ n ∈ Finset.range N, (n + 1 : ℝ) / (∑ i ∈ Finset.range (n + 1), a i)
        ≤ (8 : ℝ) * ∑ i ∈ Finset.range N, 1 / a i :=
          putnam_1964_a5_partial_bound ha N
    _ ≤ 8 * ∑' n : ℕ, 1 / a n := by
      exact mul_le_mul_of_nonneg_left
        (hb_summable.sum_le_tsum (Finset.range N) (fun i _ => hb_nonneg i)) (by norm_num)
