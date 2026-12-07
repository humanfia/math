import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Totient

open Set Filter Function
open scoped BigOperators Topology

namespace Submission.Truncation

noncomputable section

private def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, a i

private lemma exists_block_end {a : ℕ → ℝ}
    (hdiv : Tendsto (partialSum a) atTop atTop) (N : ℕ) :
    ∃ M, N < M ∧ 1 ≤ ∑ i ∈ Finset.Ico N M, a i := by
  obtain ⟨M, hNM, hM⟩ := exists_lt_of_tendsto_atTop hdiv N (partialSum a N + 1)
  refine ⟨M, ?_, ?_⟩
  · exact hNM.lt_of_ne fun h => by
      subst M
      linarith
  · rw [Finset.sum_Ico_eq_sub _ hNM]
    dsimp only [partialSum] at hM ⊢
    linarith

private noncomputable def blockNext (a : ℕ → ℝ)
    (hdiv : Tendsto (partialSum a) atTop atTop) (N : ℕ) : ℕ :=
  Classical.choose (exists_block_end hdiv N)

private lemma blockNext_spec (a : ℕ → ℝ)
    (hdiv : Tendsto (partialSum a) atTop atTop) (N : ℕ) :
    N < blockNext a hdiv N ∧ 1 ≤ ∑ i ∈ Finset.Ico N (blockNext a hdiv N), a i :=
  Classical.choose_spec (exists_block_end hdiv N)

private noncomputable def blockStart (a : ℕ → ℝ)
    (hdiv : Tendsto (partialSum a) atTop atTop) : ℕ → ℕ
  | 0 => 0
  | k + 1 => blockNext a hdiv (blockStart a hdiv k)

private lemma blockStart_succ_spec (a : ℕ → ℝ)
    (hdiv : Tendsto (partialSum a) atTop atTop) (k : ℕ) :
    blockStart a hdiv k < blockStart a hdiv (k + 1) ∧
      1 ≤ ∑ i ∈ Finset.Ico (blockStart a hdiv k) (blockStart a hdiv (k + 1)), a i := by
  rw [blockStart]
  exact blockNext_spec a hdiv (blockStart a hdiv k)

private lemma blockStart_strictMono (a : ℕ → ℝ)
    (hdiv : Tendsto (partialSum a) atTop atTop) : StrictMono (blockStart a hdiv) :=
  strictMono_nat_of_lt_succ fun k => (blockStart_succ_spec a hdiv k).1

private lemma exists_blockIndex (a : ℕ → ℝ)
    (hdiv : Tendsto (partialSum a) atTop atTop) (n : ℕ) :
    ∃ k, n < blockStart a hdiv (k + 1) := by
  refine ⟨n, ?_⟩
  exact (Nat.lt_succ_self n).trans_le ((blockStart_strictMono a hdiv).id_le (n + 1))

private noncomputable def blockIndex (a : ℕ → ℝ)
    (hdiv : Tendsto (partialSum a) atTop atTop) (n : ℕ) : ℕ :=
  Nat.find (exists_blockIndex a hdiv n)

private lemma blockIndex_spec (a : ℕ → ℝ)
    (hdiv : Tendsto (partialSum a) atTop atTop) (n : ℕ) :
    n < blockStart a hdiv (blockIndex a hdiv n + 1) :=
  Nat.find_spec (exists_blockIndex a hdiv n)

private lemma blockIndex_eq_of_mem (a : ℕ → ℝ)
    (hdiv : Tendsto (partialSum a) atTop atTop) {k n : ℕ}
    (hn_lower : blockStart a hdiv k ≤ n)
    (hn_upper : n < blockStart a hdiv (k + 1)) :
    blockIndex a hdiv n = k := by
  unfold blockIndex
  apply (Nat.find_eq_iff (exists_blockIndex a hdiv n)).2
  refine ⟨hn_upper, ?_⟩
  intro j hj
  have hjk : j + 1 ≤ k := Nat.succ_le_iff.mpr hj
  have hstart : blockStart a hdiv (j + 1) ≤ blockStart a hdiv k :=
    (blockStart_strictMono a hdiv).monotone hjk
  exact not_lt_of_ge (hstart.trans hn_lower)

private lemma blockIndex_tendsto_atTop (a : ℕ → ℝ)
    (hdiv : Tendsto (partialSum a) atTop atTop) :
    Tendsto (blockIndex a hdiv) atTop atTop := by
  rw [tendsto_atTop]
  intro k
  filter_upwards [eventually_ge_atTop (blockStart a hdiv k)] with n hn
  by_contra hnk
  have hk : blockIndex a hdiv n < k := Nat.lt_of_not_ge hnk
  have hstart : blockStart a hdiv (blockIndex a hdiv n + 1) ≤
      blockStart a hdiv k :=
    (blockStart_strictMono a hdiv).monotone (Nat.succ_le_iff.mpr hk)
  exact (not_lt_of_ge hn) ((blockIndex_spec a hdiv n).trans_le hstart)

private def blockCap (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private lemma blockCap_nonneg (k : ℕ) : 0 ≤ blockCap k := by
  unfold blockCap
  positivity

private lemma blockCap_le_one (k : ℕ) : blockCap k ≤ 1 := by
  unfold blockCap
  apply (div_le_one (by positivity)).2
  norm_num

private lemma blockCap_tendsto_zero : Tendsto blockCap atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private lemma cap_le_sum_min_of_one_le_sum {s : Finset ℕ} {a : ℕ → ℝ} {c : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hc : 0 ≤ c) (hc_one : c ≤ 1)
    (hs : 1 ≤ ∑ n ∈ s, a n) :
    c ≤ ∑ n ∈ s, min (a n) c := by
  by_cases hlarge : ∃ n ∈ s, c ≤ a n
  · obtain ⟨n, hn, hcn⟩ := hlarge
    calc
      c = min (a n) c := (min_eq_right hcn).symm
      _ ≤ ∑ i ∈ s, min (a i) c :=
        Finset.single_le_sum (fun i _ => le_min (ha i) hc) hn
  · have hsmall : ∀ n ∈ s, a n ≤ c := by
      intro n hn
      exact le_of_not_gt fun hcn => hlarge ⟨n, hn, hcn.le⟩
    calc
      c ≤ 1 := hc_one
      _ ≤ ∑ n ∈ s, a n := hs
      _ = ∑ n ∈ s, min (a n) c := by
        apply Finset.sum_congr rfl
        intro n hn
        exact (min_eq_left (hsmall n hn)).symm

private lemma sum_blocks_eq_sum_range (a : ℕ → ℝ)
    (hdiv : Tendsto (partialSum a) atTop atTop) (f : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K,
        ∑ n ∈ Finset.Ico (blockStart a hdiv k) (blockStart a hdiv (k + 1)), f n =
      ∑ n ∈ Finset.range (blockStart a hdiv K), f n := by
  induction K with
  | zero => simp [blockStart]
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      exact Finset.sum_range_add_sum_Ico f (blockStart_succ_spec a hdiv K).1.le

private def totientSeries (δ : ℕ → ℝ) (n : ℕ) : ℝ := n.totient * δ n

private noncomputable def truncatedRadius (δ : ℕ → ℝ)
    (hdiv : Tendsto (partialSum (totientSeries δ)) atTop atTop) (n : ℕ) : ℝ :=
  min (δ n) (blockCap (blockIndex (totientSeries δ) hdiv n))

private lemma truncatedRadius_nonneg (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n)
    (hdiv : Tendsto (partialSum (totientSeries δ)) atTop atTop) (n : ℕ) :
    0 ≤ truncatedRadius δ hdiv n := by
  exact le_min (hδ n) (blockCap_nonneg _)

private lemma truncatedRadius_le (δ : ℕ → ℝ)
    (hdiv : Tendsto (partialSum (totientSeries δ)) atTop atTop) (n : ℕ) :
    truncatedRadius δ hdiv n ≤ δ n :=
  min_le_left _ _

private lemma truncatedRadius_tendsto_zero (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n)
    (hdiv : Tendsto (partialSum (totientSeries δ)) atTop atTop) :
    Tendsto (truncatedRadius δ hdiv) atTop (𝓝 0) := by
  apply squeeze_zero (truncatedRadius_nonneg δ hδ hdiv)
      (fun n => min_le_right _ _)
  exact blockCap_tendsto_zero.comp (blockIndex_tendsto_atTop (totientSeries δ) hdiv)

private lemma min_totientSeries_cap_le_weighted_truncatedRadius
    (δ : ℕ → ℝ)
    (hdiv : Tendsto (partialSum (totientSeries δ)) atTop atTop) (n : ℕ) :
    min (totientSeries δ n) (blockCap (blockIndex (totientSeries δ) hdiv n)) ≤
      n.totient * truncatedRadius δ hdiv n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [totientSeries, truncatedRadius]
  · have htotient : (1 : ℝ) ≤ n.totient := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hn)))
    have hcap : 0 ≤ blockCap (blockIndex (totientSeries δ) hdiv n) := blockCap_nonneg _
    calc
      min (totientSeries δ n) (blockCap (blockIndex (totientSeries δ) hdiv n)) ≤
          min (totientSeries δ n)
            ((n.totient : ℝ) * blockCap (blockIndex (totientSeries δ) hdiv n)) := by
        apply min_le_min le_rfl
        exact le_mul_of_one_le_left hcap htotient
      _ = n.totient * truncatedRadius δ hdiv n := by
        rw [truncatedRadius, totientSeries, mul_min_of_nonneg]
        positivity

private lemma blockCap_le_sum_weighted_truncatedRadius
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n)
    (hdiv : Tendsto (partialSum (totientSeries δ)) atTop atTop) (k : ℕ) :
    blockCap k ≤ ∑ n ∈ Finset.Ico (blockStart (totientSeries δ) hdiv k)
        (blockStart (totientSeries δ) hdiv (k + 1)),
      n.totient * truncatedRadius δ hdiv n := by
  let s := Finset.Ico (blockStart (totientSeries δ) hdiv k)
    (blockStart (totientSeries δ) hdiv (k + 1))
  have ha : ∀ n, 0 ≤ totientSeries δ n := by
    intro n
    exact mul_nonneg (Nat.cast_nonneg _) (hδ n)
  calc
    blockCap k ≤ ∑ n ∈ s, min (totientSeries δ n) (blockCap k) :=
      cap_le_sum_min_of_one_le_sum ha (blockCap_nonneg k) (blockCap_le_one k)
        (blockStart_succ_spec (totientSeries δ) hdiv k).2
    _ ≤ ∑ n ∈ s, n.totient * truncatedRadius δ hdiv n := by
      apply Finset.sum_le_sum
      intro n hn
      have hindex : blockIndex (totientSeries δ) hdiv n = k :=
        blockIndex_eq_of_mem (totientSeries δ) hdiv (Finset.mem_Ico.mp hn).1
          (Finset.mem_Ico.mp hn).2
      simpa only [hindex] using
        min_totientSeries_cap_le_weighted_truncatedRadius δ hdiv n

private lemma weighted_truncatedRadius_not_summable
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n)
    (hdiv : Tendsto (partialSum (totientSeries δ)) atTop atTop) :
    ¬Summable fun n : ℕ => n.totient * truncatedRadius δ hdiv n := by
  intro hsummable
  have hweighted_nonneg : ∀ n : ℕ, 0 ≤ n.totient * truncatedRadius δ hdiv n := by
    intro n
    exact mul_nonneg (Nat.cast_nonneg _) (truncatedRadius_nonneg δ hδ hdiv n)
  have hbound : ∀ K, ∑ k ∈ Finset.range K, blockCap k ≤
      ∑' n : ℕ, n.totient * truncatedRadius δ hdiv n := by
    intro K
    calc
      ∑ k ∈ Finset.range K, blockCap k ≤
          ∑ k ∈ Finset.range K,
            ∑ n ∈ Finset.Ico (blockStart (totientSeries δ) hdiv k)
                (blockStart (totientSeries δ) hdiv (k + 1)),
              n.totient * truncatedRadius δ hdiv n := by
        apply Finset.sum_le_sum
        intro k hk
        exact blockCap_le_sum_weighted_truncatedRadius δ hδ hdiv k
      _ = ∑ n ∈ Finset.range (blockStart (totientSeries δ) hdiv K),
          n.totient * truncatedRadius δ hdiv n :=
        sum_blocks_eq_sum_range (totientSeries δ) hdiv
          (fun n => n.totient * truncatedRadius δ hdiv n) K
      _ ≤ ∑' n : ℕ, n.totient * truncatedRadius δ hdiv n :=
        hsummable.sum_le_tsum _ (fun n _ => hweighted_nonneg n)
  obtain ⟨K, _, hK⟩ := exists_lt_of_tendsto_atTop
    Real.tendsto_sum_range_one_div_nat_succ_atTop 0
      (∑' n : ℕ, n.totient * truncatedRadius δ hdiv n)
  exact (not_lt_of_ge (hbound K)) (by simpa [blockCap] using hK)

theorem exists_divergence_preserving_truncation
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n)
    (hnonsummable : ¬Summable fun n : ℕ => n.totient * δ n) :
    ∃ ε : ℕ → ℝ,
      (∀ n, 0 ≤ ε n) ∧
      (∀ n, ε n ≤ δ n) ∧
      Tendsto ε atTop (𝓝 0) ∧
      ¬Summable fun n : ℕ => n.totient * ε n := by
  have hseries_nonneg : ∀ n, 0 ≤ totientSeries δ n := by
    intro n
    exact mul_nonneg (Nat.cast_nonneg _) (hδ n)
  change ¬Summable (totientSeries δ) at hnonsummable
  have hdiv : Tendsto (partialSum (totientSeries δ)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hseries_nonneg).mp hnonsummable
  exact ⟨truncatedRadius δ hdiv,
    truncatedRadius_nonneg δ hδ hdiv,
    truncatedRadius_le δ hdiv,
    truncatedRadius_tendsto_zero δ hδ hdiv,
    weighted_truncatedRadius_not_summable δ hδ hdiv⟩

end

end Submission.Truncation
