import Mathlib

open Set Filter Topology
open scoped BigOperators

/--
Let $a_n$ be a sequence of positive integers such that $\sum_{n=1}^{\infty} 1/a_n$ converges. For all $n$, let $b_n$ be the number of $a_n$ which are at most $n$. Prove that $\lim_{n \to \infty} b_n/n = 0$.
-/
theorem putnam_1964_b1
    (a b : ℕ → ℕ)
    (h : ∀ n, 0 < a n)
    (h' : Summable fun n ↦ (1 : ℝ) / a n)
    (h'' : ∀ n, b n = {k | a k ≤ n}.ncard) :
    Tendsto (fun n ↦ (b n : ℝ) / n) atTop (𝓝 0) :=
  by
  classical
  let f : ℕ → ℝ := fun k ↦ (1 : ℝ) / a k
  have hf : Summable f := by
    simpa [f] using h'
  have hf_nonneg : ∀ k, 0 ≤ f k := by
    intro k
    dsimp [f]
    positivity
  have hfinite_level : ∀ n : ℕ, {k | a k ≤ n}.Finite := by
    intro n
    have hε : 0 < (1 : ℝ) / (n + 1 : ℕ) := by
      positivity
    have hev : ∀ᶠ k in atTop, f k < (1 : ℝ) / (n + 1 : ℕ) :=
      (tendsto_order.1 hf.tendsto_atTop_zero).2 _ hε
    rcases Filter.eventually_atTop.1 hev with ⟨K, hK⟩
    refine (finite_lt_nat K).subset ?_
    intro k hk
    by_contra hklt
    have hkge : K ≤ k := le_of_not_gt hklt
    have hupper := hK k hkge
    have hden : (a k : ℝ) ≤ (n + 1 : ℕ) := by
      exact_mod_cast Nat.le_succ_of_le hk
    have hlower : (1 : ℝ) / (n + 1 : ℕ) ≤ f k := by
      dsimp [f]
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (h k)) hden
    exact not_le_of_gt hupper hlower
  have htail_tendsto : Tendsto (fun N : ℕ => ∑' i : ℕ, f (i + N)) atTop (𝓝 0) :=
    tendsto_sum_nat_add f
  have hcount_bound :
      ∀ N n : ℕ, 0 < n →
        (({k | a k ≤ n}.ncard : ℝ) / n) ≤
          (N : ℝ) / n + ∑' i : ℕ, f (i + N) := by
    intro N n hn
    let S : Set ℕ := {k | a k ≤ n}
    let P : Set ℕ := (Finset.range N : Set ℕ)
    let T : Set ℕ := {k | N ≤ k ∧ a k ≤ n}
    let U : Set ℕ := {i | a (i + N) ≤ n}
    have hSfin : S.Finite := by
      simpa [S] using hfinite_level n
    have hTfin : T.Finite := by
      exact hSfin.subset (by intro k hk; exact hk.2)
    have hUfin : U.Finite := by
      have hpre : U = (fun i : ℕ => i + N) ⁻¹' S := by
        ext i
        simp [U, S]
      rw [hpre]
      exact hSfin.preimage (fun x _ y _ hxy => Nat.add_right_cancel hxy)
    have hS_subset : S ⊆ P ∪ T := by
      intro k hk
      by_cases hkN : k < N
      · exact Or.inl (by simpa [P] using hkN)
      · exact Or.inr ⟨le_of_not_gt hkN, by simpa [S] using hk⟩
    have hT_image : T = (fun i : ℕ => i + N) '' U := by
      ext k
      constructor
      · intro hk
        refine ⟨k - N, ?_, ?_⟩
        · have hsub : k - N + N = k := Nat.sub_add_cancel hk.1
          simpa [U, hsub] using hk.2
        · exact Nat.sub_add_cancel hk.1
      · rintro ⟨i, hi, rfl⟩
        constructor
        · exact Nat.le_add_left N i
        · simpa [U] using hi
    have hT_card : T.ncard = U.ncard := by
      rw [hT_image, Set.ncard_image_of_injective U (fun x y hxy => Nat.add_right_cancel hxy)]
    have hPfin : P.Finite := by
      simpa [P] using (Finset.finite_toSet (Finset.range N))
    have hPcard : P.ncard = N := by
      simpa [P] using (Set.ncard_coe_finset (Finset.range N))
    have hcard_nat : S.ncard ≤ N + U.ncard := by
      calc
        S.ncard ≤ (P ∪ T).ncard := Set.ncard_le_ncard hS_subset (hPfin.union hTfin)
        _ ≤ P.ncard + T.ncard := Set.ncard_union_le P T
        _ = N + U.ncard := by
          rw [hPcard, hT_card]
    have hU_lower :
        ((U.ncard : ℝ) / n) ≤ ∑' i : ℕ, f (i + N) := by
      have hsum_lower :
          ((U.ncard : ℝ) * ((1 : ℝ) / n)) ≤
            ∑ i ∈ hUfin.toFinset, f (i + N) := by
        calc
          ((U.ncard : ℝ) * ((1 : ℝ) / n)) =
              ∑ i ∈ hUfin.toFinset, ((1 : ℝ) / n) := by
                simp [Set.ncard_eq_toFinset_card U hUfin, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ hUfin.toFinset, f (i + N) := by
            refine Finset.sum_le_sum ?_
            intro i hi
            have hiU : i ∈ U := (Set.Finite.mem_toFinset hUfin).1 hi
            have hden : (a (i + N) : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast hiU
            dsimp [f]
            exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (h (i + N))) hden
      have hsum_upper :
          (∑ i ∈ hUfin.toFinset, f (i + N)) ≤ ∑' i : ℕ, f (i + N) := by
        have htail_summable : Summable fun i : ℕ => f (i + N) :=
          hf.comp_injective (fun x y hxy => Nat.add_right_cancel hxy)
        exact htail_summable.sum_le_tsum hUfin.toFinset (fun i _ => hf_nonneg (i + N))
      calc
        ((U.ncard : ℝ) / n) = ((U.ncard : ℝ) * ((1 : ℝ) / n)) := by
          rw [div_eq_mul_one_div]
        _ ≤ ∑ i ∈ hUfin.toFinset, f (i + N) := hsum_lower
        _ ≤ ∑' i : ℕ, f (i + N) := hsum_upper
    have hcard_real : (S.ncard : ℝ) ≤ (N : ℝ) + (U.ncard : ℝ) := by
      exact_mod_cast hcard_nat
    calc
      (({k | a k ≤ n}.ncard : ℝ) / n) = (S.ncard : ℝ) / n := by simp [S]
      _ ≤ ((N : ℝ) + (U.ncard : ℝ)) / n :=
        div_le_div_of_nonneg_right hcard_real (Nat.cast_nonneg n)
      _ = (N : ℝ) / n + (U.ncard : ℝ) / n := by ring
      _ ≤ (N : ℝ) / n + ∑' i : ℕ, f (i + N) :=
        by
          simpa [add_comm, add_left_comm, add_assoc] using
            add_le_add_left hU_lower ((N : ℝ) / n)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro c hc
    refine Eventually.of_forall ?_
    intro n
    have hnonneg : 0 ≤ (b n : ℝ) / n := by
      positivity
    exact hc.trans_le hnonneg
  · intro ε hε
    have hhalf : 0 < ε / 2 := by linarith
    have htail_eventually : ∀ᶠ N in atTop, (∑' i : ℕ, f (i + N)) < ε / 2 :=
      (tendsto_order.1 htail_tendsto).2 _ hhalf
    rcases Filter.eventually_atTop.1 htail_eventually with ⟨N, hN⟩
    have htail_lt : (∑' i : ℕ, f (i + N)) < ε / 2 := hN N le_rfl
    have hprefix_tendsto : Tendsto (fun n : ℕ => (N : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (N : ℝ)
    have hprefix_eventually : ∀ᶠ n : ℕ in atTop, (N : ℝ) / (n : ℝ) < ε / 2 :=
      (tendsto_order.1 hprefix_tendsto).2 _ hhalf
    have hpos_eventually : ∀ᶠ n in atTop, 0 < n :=
      Filter.eventually_atTop.2 ⟨1, by intro n hn; omega⟩
    filter_upwards [hprefix_eventually, hpos_eventually] with n hprefix hnpos
    have hmain := hcount_bound N n hnpos
    have hratio :
        (b n : ℝ) / n ≤ (N : ℝ) / n + ∑' i : ℕ, f (i + N) := by
      simpa [h'' n] using hmain
    linarith
