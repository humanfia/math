import Mathlib

open Set Filter Topology
open scoped BigOperators

private lemma putnam_1988_b4_sum_Icc_eq_sum_range (f : ℕ → ℝ) (N : ℕ) :
    (∑ n : Set.Icc 1 N, f n) = ∑ k ∈ Finset.range N, f (k + 1) := by
  rw [show (∑ n : Set.Icc 1 N, f n) = ∑ n ∈ Finset.Icc 1 N, f n by
    rw [← Finset.sum_subtype (s := Finset.Icc 1 N)
      (p := fun x : ℕ => x ∈ Set.Icc 1 N) (h := by intro x; simp) (f := f)]]
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      by_cases hN : N = 0
      · subst N
        simp
      · rw [Finset.sum_Icc_succ_top]
        · rw [ih]
        · omega

private lemma putnam_1988_b4_term_bound {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    x ^ ((n : ℝ) / (n + 1)) ≤ 2 * x + ((1 / 2 : ℝ) ^ n) := by
  let w1 : ℝ := (n : ℝ) / (n + 1)
  let w2 : ℝ := (1 : ℝ) / (n + 1)
  let δ : ℝ := (1 / 2 : ℝ) ^ (n + 1)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hdenpos : 0 < ((n : ℝ) + 1) := by positivity
  have hden_ne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hdenpos
  have hw1_nonneg : 0 ≤ w1 := by positivity
  have hw2_nonneg : 0 ≤ w2 := by positivity
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hw_sum : w1 + w2 = 1 := by
    dsimp [w1, w2]
    field_simp [hden_ne]
  have hAM : x ^ w1 * δ ^ w2 ≤ w1 * x + w2 * δ :=
    Real.geom_mean_le_arith_mean2_weighted hw1_nonneg hw2_nonneg hx hδ_nonneg hw_sum
  have hδpow : δ ^ w2 = (1 / 2 : ℝ) := by
    have hbase_nonneg : 0 ≤ (1 / 2 : ℝ) := by norm_num
    have hn1_cast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by norm_num
    calc
      δ ^ w2 = (((1 / 2 : ℝ) ^ (n + 1 : ℕ)) : ℝ) ^ ((1 : ℝ) / (n + 1)) := by rfl
      _ = (1 / 2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * ((1 : ℝ) / (n + 1))) := by
        rw [← Real.rpow_natCast, Real.rpow_mul hbase_nonneg]
      _ = (1 / 2 : ℝ) := by
        have hmul : (((n + 1 : ℕ) : ℝ) * ((1 : ℝ) / (n + 1))) = 1 := by
          rw [hn1_cast]
          field_simp [hden_ne]
        rw [hmul, Real.rpow_one]
  have hmul : x ^ w1 * (1 / 2 : ℝ) ≤ w1 * x + w2 * δ := by
    simpa [hδpow] using hAM
  have hscale : x ^ w1 ≤ 2 * (w1 * x + w2 * δ) := by
    nlinarith
  have hw1_le_one : w1 ≤ 1 := by
    dsimp [w1]
    exact div_le_one_of_le₀ (by linarith) hdenpos.le
  have hw2_le_one : w2 ≤ 1 := by
    dsimp [w2]
    exact div_le_one_of_le₀ (by linarith [hnpos]) hdenpos.le
  have hweighted_le : w1 * x + w2 * δ ≤ x + δ := by
    have h1 : w1 * x ≤ 1 * x := mul_le_mul_of_nonneg_right hw1_le_one hx
    have h2 : w2 * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hw2_le_one hδ_nonneg
    linarith
  have hδsimp : 2 * δ = (1 / 2 : ℝ) ^ n := by
    dsimp [δ]
    rw [pow_succ]
    ring
  calc
    x ^ ((n : ℝ) / (n + 1)) = x ^ w1 := by rfl
    _ ≤ 2 * (x + δ) := by nlinarith [hscale, hweighted_le]
    _ = 2 * x + (1 / 2 : ℝ) ^ n := by
      rw [mul_add, hδsimp]

private lemma putnam_1988_b4_hasSum_shift_of_Icc
    {f : ℕ → ℝ} {s : ℝ}
    (hf_nonneg : ∀ k : ℕ, 0 ≤ f (k + 1))
    (hf_tendsto : Tendsto (fun N : ℕ => ∑ n : Set.Icc 1 N, f n) atTop (𝓝 s)) :
    HasSum (fun k : ℕ => f (k + 1)) s := by
  have hpartial :
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, f (k + 1)) atTop (𝓝 s) := by
    simpa [putnam_1988_b4_sum_Icc_eq_sum_range] using hf_tendsto
  exact (hasSum_iff_tendsto_nat_of_nonneg hf_nonneg s).mpr hpartial

/--
Prove that if $\sum_{n=1}^\infty a_n$ is a convergent series of positive real numbers, then so is $\sum_{n=1}^\infty (a_n)^{n/(n+1)}$.
-/
theorem putnam_1988_b4
    (a : ℕ → ℝ)
    (IsPosConv : (ℕ → ℝ) → Prop)
    (IsPosConv_def : ∀ a' : ℕ → ℝ, IsPosConv a' ↔
      (∀ n ≥ 1, a' n > 0) ∧
      (∃ s : ℝ, Tendsto (fun N : ℕ => ∑ n : Set.Icc 1 N, a' n) atTop (𝓝 s))) :
    (IsPosConv a) → IsPosConv (fun n : ℕ => (a n) ^ ((n : ℝ) / (n + 1))) :=
  by
  intro ha
  rcases (IsPosConv_def a).mp ha with ⟨ha_pos, s, ha_tendsto⟩
  let b : ℕ → ℝ := fun k : ℕ =>
    (a (k + 1)) ^ (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1))
  have ha_tail_hasSum : HasSum (fun k : ℕ => a (k + 1)) s :=
    putnam_1988_b4_hasSum_shift_of_Icc
      (fun k => (ha_pos (k + 1) (by omega)).le) ha_tendsto
  have ha_tail_summable : Summable fun k : ℕ => a (k + 1) :=
    ha_tail_hasSum.summable
  have hgeo : Summable fun k : ℕ => ((1 / 2 : ℝ) ^ (k + 1)) := by
    exact summable_geometric_two.comp_injective (fun x y hxy => Nat.succ.inj hxy)
  have hmajorant : Summable fun k : ℕ => 2 * a (k + 1) + (1 / 2 : ℝ) ^ (k + 1) :=
    (ha_tail_summable.mul_left 2).add hgeo
  have hb_summable : Summable b := by
    refine Summable.of_norm_bounded hmajorant ?_
    intro k
    have hak_pos : 0 < a (k + 1) := ha_pos (k + 1) (by omega)
    have hb_nonneg : 0 ≤ b k := by
      dsimp [b]
      exact Real.rpow_nonneg hak_pos.le _
    rw [Real.norm_of_nonneg hb_nonneg]
    simpa [b] using
      putnam_1988_b4_term_bound (x := a (k + 1)) hak_pos.le (n := k + 1) (by omega)
  refine (IsPosConv_def (fun n : ℕ => (a n) ^ ((n : ℝ) / (n + 1)))).mpr ⟨?_, ?_⟩
  · intro n hn
    exact Real.rpow_pos_of_pos (ha_pos n hn) _
  · refine ⟨∑' k : ℕ, b k, ?_⟩
    have hb_tendsto : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, b k)
        atTop (𝓝 (∑' k : ℕ, b k)) :=
      hb_summable.hasSum.tendsto_sum_nat
    have hpartial_eq :
        (fun N : ℕ => ∑ n : Set.Icc 1 N, (a n) ^ ((n : ℝ) / (n + 1))) =
          (fun N : ℕ => ∑ k ∈ Finset.range N, b k) := by
      funext N
      rw [putnam_1988_b4_sum_Icc_eq_sum_range
        (fun n : ℕ => (a n) ^ ((n : ℝ) / (n + 1))) N]
    simpa [hpartial_eq] using hb_tendsto
