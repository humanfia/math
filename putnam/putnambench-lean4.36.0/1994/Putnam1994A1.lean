import Mathlib

open Filter Topology

private def putnam_1994_a1_index : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * putnam_1994_a1_index k + 1

private lemma putnam_1994_a1_set_sum_eq_Ico (a : ℕ → ℝ) (N : ℕ) :
    (∑ n : Set.Icc 1 N, a n) = ∑ n ∈ Finset.Ico 1 (N + 1), a n := by
  calc
    (∑ n : Set.Icc 1 N, a n) = ∑ n ∈ Finset.Icc 1 N, a n := by
      exact (Finset.sum_subtype (Finset.Icc 1 N)
        (by intro x; simp [Set.mem_Icc]) a).symm
    _ = ∑ n ∈ Finset.Ico 1 (N + 1), a n := by
      rw [Finset.Ico_add_one_right_eq_Icc]

private lemma putnam_1994_a1_children_even_sum (a : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Ico 1 (N + 1), a (2 * n)) =
      ∑ k ∈ (Finset.Ico 2 (2 * N + 2)).filter Even, a k := by
  refine Finset.sum_bij (fun n _ => 2 * n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
    constructor
    · omega
    · exact ⟨n, by omega⟩
  · intro n hn m hm hnm
    change 2 * n = 2 * m at hnm
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk
    rcases hk.2 with ⟨n, hn⟩
    refine ⟨n, ?_, ?_⟩
    · simp only [Finset.mem_Ico]
      omega
    · change 2 * n = k
      omega
  · intro n hn
    rfl

private lemma putnam_1994_a1_children_odd_sum (a : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Ico 1 (N + 1), a (2 * n + 1)) =
      ∑ k ∈ (Finset.Ico 2 (2 * N + 2)).filter (fun k => ¬ Even k), a k := by
  refine Finset.sum_bij (fun n _ => 2 * n + 1) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
    constructor
    · omega
    · simp
  · intro n hn m hm hnm
    change 2 * n + 1 = 2 * m + 1 at hnm
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk
    have hkodd : Odd k := Nat.not_even_iff_odd.mp hk.2
    rcases hkodd with ⟨n, hn⟩
    refine ⟨n, ?_, ?_⟩
    · simp only [Finset.mem_Ico]
      omega
    · change 2 * n + 1 = k
      omega
  · intro n hn
    rfl

private lemma putnam_1994_a1_children_sum (a : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Ico 1 (N + 1), (a (2 * n) + a (2 * n + 1))) =
      ∑ k ∈ Finset.Ico 2 (2 * N + 2), a k := by
  rw [Finset.sum_add_distrib]
  rw [putnam_1994_a1_children_even_sum, putnam_1994_a1_children_odd_sum]
  exact Finset.sum_filter_add_sum_filter_not (Finset.Ico 2 (2 * N + 2)) Even a

private lemma putnam_1994_a1_split_one (a : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Ico 1 (2 * N + 2), a n) =
      a 1 + ∑ n ∈ Finset.Ico 2 (2 * N + 2), a n := by
  have h := Finset.sum_Ico_consecutive a (m := 1) (n := 2) (k := 2 * N + 2)
    (by omega) (by omega)
  simp at h
  linarith

private lemma putnam_1994_a1_step (a : ℕ → ℝ)
    (ha : ∀ n ≥ 1, 0 < a n ∧ a n ≤ a (2 * n) + a (2 * n + 1)) (N : ℕ) :
    (∑ n ∈ Finset.Ico 1 (N + 1), a n) + a 1 ≤
      ∑ n ∈ Finset.Ico 1 (2 * N + 2), a n := by
  have hsum : (∑ n ∈ Finset.Ico 1 (N + 1), a n) ≤
      ∑ n ∈ Finset.Ico 1 (N + 1), (a (2 * n) + a (2 * n + 1)) := by
    refine Finset.sum_le_sum ?_
    intro n hn
    exact (ha n (by simpa [Finset.mem_Ico] using (Finset.mem_Ico.mp hn).1)).2
  rw [putnam_1994_a1_children_sum] at hsum
  have hsplit := putnam_1994_a1_split_one a N
  linarith

private lemma putnam_1994_a1_prefix_mono (a : ℕ → ℝ)
    (ha0 : ∀ n, 1 ≤ n → 0 ≤ a n) {M N : ℕ} (hMN : M ≤ N) :
    (∑ n ∈ Finset.Ico 1 (M + 1), a n) ≤
      ∑ n ∈ Finset.Ico 1 (N + 1), a n := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro n hn
    simp only [Finset.mem_Ico] at hn ⊢
    omega
  · intro n hn hnot
    simp only [Finset.mem_Ico] at hn
    exact ha0 n hn.1

private lemma putnam_1994_a1_lower_bound (a : ℕ → ℝ)
    (ha : ∀ n ≥ 1, 0 < a n ∧ a n ≤ a (2 * n) + a (2 * n + 1)) :
    ∀ k : ℕ, (k : ℝ) * a 1 ≤
      ∑ n ∈ Finset.Ico 1 (putnam_1994_a1_index k + 1), a n := by
  intro k
  induction k with
  | zero =>
      simp [putnam_1994_a1_index, (ha 1 le_rfl).1.le]
  | succ k ih =>
      have hstep : (∑ n ∈ Finset.Ico 1 (putnam_1994_a1_index k + 1), a n) + a 1 ≤
          ∑ n ∈ Finset.Ico 1 (putnam_1994_a1_index (k + 1) + 1), a n := by
        simpa [putnam_1994_a1_index] using
          putnam_1994_a1_step a ha (putnam_1994_a1_index k)
      have hle : (k : ℝ) * a 1 + a 1 ≤
          ∑ n ∈ Finset.Ico 1 (putnam_1994_a1_index (k + 1) + 1), a n := by
        have htmp := add_le_add_right ih (a 1)
        linarith
      calc
        ((k + 1 : ℕ) : ℝ) * a 1 = (k : ℝ) * a 1 + a 1 := by
          norm_num
          ring
        _ ≤ ∑ n ∈ Finset.Ico 1 (putnam_1994_a1_index (k + 1) + 1), a n := hle

/--
Suppose that a sequence $a_1,a_2,a_3,\dots$ satisfies $0< a_n \leq a_{2n}+a_{2n+1}$ for all $n \geq 1$. Prove that the series $\sum_{n=1}^\infty a_n$ diverges.
-/
theorem putnam_1994_a1
    (a : ℕ → ℝ)
    (ha : ∀ n ≥ 1, 0 < a n ∧ a n ≤ a (2 * n) + a (2 * n + 1)) :
    Tendsto (fun N : ℕ => ∑ n : Set.Icc 1 N, a n) atTop atTop :=
  by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have ha1pos : 0 < a 1 := (ha 1 le_rfl).1
  rcases Archimedean.arch B ha1pos with ⟨k, hk⟩
  refine ⟨putnam_1994_a1_index k, ?_⟩
  intro N hN
  have ha0 : ∀ n, 1 ≤ n → 0 ≤ a n := fun n hn => (ha n hn).1.le
  have hlow := putnam_1994_a1_lower_bound a ha k
  have hmono := putnam_1994_a1_prefix_mono a ha0 hN
  calc
    B ≤ (k : ℝ) * a 1 := by simpa [nsmul_eq_mul] using hk
    _ ≤ ∑ n ∈ Finset.Ico 1 (putnam_1994_a1_index k + 1), a n := hlow
    _ ≤ ∑ n ∈ Finset.Ico 1 (N + 1), a n := hmono
    _ = ∑ n : Set.Icc 1 N, a n := (putnam_1994_a1_set_sum_eq_Ico a N).symm
