import Mathlib

open Matrix Filter Topology Set Nat

/--
Let $a_1 < a_2 < a_3 < \dots$ be an increasing sequence of positive integers. Assume that the sequences $\sum_{i = 1}^{\infty} 1/(a n)$ is convergent. For any number $x$, let $k(x)$ be the number of $a_n$'s which do not exceed $x$. Show that $\lim_{x \to \infty} k(x)/x = 0$.
-/
theorem putnam_1969_b5
(a : ℕ → ℝ)
(ha : StrictMono a ∧ (∀ x : ℕ, a x > 0))
(hinvasum : ∃ C : ℝ, Tendsto (fun n => ∑ i : Fin n, 1/(a i)) atTop (𝓝 C))
(k : ℝ → ℕ)
(hk : k = fun x => {n | a n ≤ x}.ncard)
: Tendsto (fun t => (k t)/t) atTop (𝓝 0) :=
by
  classical
  subst k
  obtain ⟨C, hC⟩ := hinvasum
  let f : ℕ → ℝ := fun n => 1 / a n
  have hf_nonneg : ∀ n, 0 ≤ f n := by
    intro n
    exact div_nonneg zero_le_one (le_of_lt (ha.2 n))
  have hC_range : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 C) := by
    convert hC using 1
    ext n
    exact (Fin.sum_univ_eq_sum_range (fun i => 1 / a i) n).symm
  have hf_summable : Summable f := by
    exact ((hasSum_iff_tendsto_nat_of_nonneg hf_nonneg C).2 hC_range).summable
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hnonneg : 0 ≤ (({n | a n ≤ t} : Set ℕ).ncard : ℝ) / t := by
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt ht)
    exact lt_of_lt_of_le hb hnonneg
  · intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.1 hf_summable) (ε / 2) hε2
    have hsmall_lim : Tendsto (fun t : ℝ => (s.card : ℝ) / t) atTop (𝓝 0) := by
      simpa using (Filter.Tendsto.const_div_atTop
        (Filter.tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop) (s.card : ℝ))
    have hsmall : ∀ᶠ t : ℝ in atTop, (s.card : ℝ) / t < ε / 2 :=
      (tendsto_order.1 hsmall_lim).2 (ε / 2) hε2
    filter_upwards [hsmall, Filter.eventually_gt_atTop (0 : ℝ)] with t ht_small ht_pos
    let S : Set ℕ := {n | a n ≤ t}
    by_cases hSfin : S.Finite
    · let U : Finset ℕ := hSfin.toFinset
      let V : Finset ℕ := U \ s
      have hcard_le : U.card ≤ s.card + V.card := by
        simpa [V, Nat.add_comm] using
          (Finset.card_le_card_sdiff_add_card (s := U) (t := s))
      have hcard_div_le : (U.card : ℝ) / t ≤ ((s.card + V.card : ℕ) : ℝ) / t := by
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (le_of_lt ht_pos)
      have hsplit : ((s.card + V.card : ℕ) : ℝ) / t =
          (s.card : ℝ) / t + (V.card : ℝ) / t := by
        rw [Nat.cast_add, add_div]
      have hV_card_div : (V.card : ℝ) / t = ∑ n ∈ V, (1 / t : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      have hpoint : ∀ n ∈ V, (1 / t : ℝ) ≤ f n := by
        intro n hnV
        have hnU : n ∈ U := (Finset.mem_sdiff.mp hnV).1
        have hnS : n ∈ S := by
          simpa [U] using (hSfin.mem_toFinset.mp hnU)
        have hle : a n ≤ t := by
          simpa [S] using hnS
        exact one_div_le_one_div_of_le (ha.2 n) hle
      have hV_div_le_sum : (V.card : ℝ) / t ≤ ∑ n ∈ V, f n := by
        rw [hV_card_div]
        exact Finset.sum_le_sum hpoint
      have hsum_nonneg : 0 ≤ ∑ n ∈ V, f n := by
        exact Finset.sum_nonneg (fun n _ => hf_nonneg n)
      have htail_norm : ‖∑ n ∈ V, f n‖ < ε / 2 := by
        exact hs V Finset.sdiff_disjoint
      have htail : ∑ n ∈ V, f n < ε / 2 := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hsum_nonneg] using htail_norm
      have hratio_le : (U.card : ℝ) / t ≤ (s.card : ℝ) / t + ∑ n ∈ V, f n := by
        calc
          (U.card : ℝ) / t ≤ ((s.card + V.card : ℕ) : ℝ) / t := hcard_div_le
          _ = (s.card : ℝ) / t + (V.card : ℝ) / t := hsplit
          _ ≤ (s.card : ℝ) / t + ∑ n ∈ V, f n :=
            add_le_add (le_refl _) hV_div_le_sum
      have hratio_lt : (U.card : ℝ) / t < ε := by
        exact lt_of_le_of_lt hratio_le
          (by simpa [add_halves ε] using add_lt_add ht_small htail)
      have hncard_eq : S.ncard = U.card := by
        exact Set.ncard_eq_toFinset_card S hSfin
      simpa [S, U, hncard_eq] using hratio_lt
    · have hSinf : S.Infinite := by
        exact (Set.finite_or_infinite S).resolve_left hSfin
      have hncard_zero : S.ncard = 0 := Set.Infinite.ncard hSinf
      simp [S, hncard_zero, hε]
