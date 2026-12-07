import Mathlib

open RingHom Set Nat Filter Topology

private lemma putnam_1977_b5_pair_bound
    {n : ℕ} (a : Fin n → ℝ) {i j : Fin n} (hij : i < j) :
    (∑ k : Fin n, a k)^2 ≤
      ((n : ℝ) - 1) * (∑ k : Fin n, (a k)^2 + 2 * (a i) * (a j)) := by
  have hij_ne : i ≠ j := ne_of_lt hij
  have hi_mem : i ∈ (Finset.univ.erase j : Finset (Fin n)) := by
    simp [hij_ne]
  have hsum_eq :
      ∑ k ∈ (Finset.univ.erase j), Function.update a i (a i + a j) k =
        ∑ k : Fin n, a k := by
    calc
      ∑ k ∈ (Finset.univ.erase j), Function.update a i (a i + a j) k
          = (a i + a j) + ∑ k ∈ (Finset.univ.erase j : Finset (Fin n)) \ {i}, a k := by
            exact Finset.sum_update_of_mem hi_mem a (a i + a j)
      _ = a j + (a i + ∑ k ∈ (Finset.univ.erase j : Finset (Fin n)).erase i, a k) := by
            simp [Finset.sdiff_singleton_eq_erase]
            ring
      _ = a j + ∑ k ∈ (Finset.univ.erase j : Finset (Fin n)), a k := by
            rw [Finset.add_sum_erase _ a hi_mem]
      _ = ∑ k : Fin n, a k := by
            rw [Finset.add_sum_erase Finset.univ a (Finset.mem_univ j)]
  have hsumsq_eq :
      ∑ k ∈ (Finset.univ.erase j), (Function.update a i (a i + a j) k)^2 =
        ∑ k : Fin n, (a k)^2 + 2 * (a i) * (a j) := by
    have hupdate_sq :
        (fun k => (Function.update a i (a i + a j) k)^2) =
          Function.update (fun k => (a k)^2) i ((a i + a j)^2) := by
      funext k
      by_cases hk : k = i <;> simp [Function.update, hk]
    calc
      ∑ k ∈ (Finset.univ.erase j), (Function.update a i (a i + a j) k)^2
          = ∑ k ∈ (Finset.univ.erase j),
              Function.update (fun k => (a k)^2) i ((a i + a j)^2) k := by
            rw [hupdate_sq]
      _ = (a i + a j)^2 +
            ∑ k ∈ (Finset.univ.erase j : Finset (Fin n)) \ {i}, (a k)^2 := by
            exact Finset.sum_update_of_mem hi_mem (fun k => (a k)^2) ((a i + a j)^2)
      _ = (a j)^2 +
            ((a i)^2 + ∑ k ∈ (Finset.univ.erase j : Finset (Fin n)).erase i, (a k)^2) +
            2 * (a i) * (a j) := by
            simp [Finset.sdiff_singleton_eq_erase]
            ring
      _ = (a j)^2 + ∑ k ∈ (Finset.univ.erase j : Finset (Fin n)), (a k)^2 +
            2 * (a i) * (a j) := by
            rw [Finset.add_sum_erase _ (fun k => (a k)^2) hi_mem]
      _ = ∑ k : Fin n, (a k)^2 + 2 * (a i) * (a j) := by
            rw [Finset.add_sum_erase Finset.univ (fun k => (a k)^2) (Finset.mem_univ j)]
  have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hcauchy :=
    sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ.erase j : Finset (Fin n)))
      (f := Function.update a i (a i + a j))
  simpa [hsum_eq, hsumsq_eq, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin, Nat.cast_pred hnpos] using hcauchy

/--
If $a_1, a_2, \dots, a_n$ are real numbers with $n > 1$ and $A$ satisfies $$A + \sum_{i = 1}^{n} a_i^2 < \frac{1}{n-1}\left(\sum_{i=1}^{n}a_i\right)^2,$$ prove that $A < 2a_{i}a_{j}$ for all $i, j$ with $1 \le i < j \le n$.
-/
theorem putnam_1977_b5
    (n : ℕ)
    (hn : n > 1)
    (a : Fin n → ℝ)
    (A : ℝ)
    (hA : A + ∑ i : Fin n, (a i)^2 <
      (1 / ((n : ℝ) - 1)) * (∑ i : Fin n, a i)^2) :
    ∀ i j : Fin n, i < j → A < 2 * (a i) * (a j) := by
  intro i j hij
  let d : ℝ := (n : ℝ) - 1
  let S : ℝ := ∑ k : Fin n, (a k)^2
  let T : ℝ := ∑ k : Fin n, a k
  let P : ℝ := 2 * (a i) * (a j)
  have hdpos : 0 < d := by
    dsimp [d]
    exact sub_pos.mpr (by exact_mod_cast hn)
  have hpair : T^2 ≤ d * (S + P) := by
    dsimp [T, S, P, d]
    simpa [mul_assoc] using putnam_1977_b5_pair_bound (a := a) hij
  have hdiv_le : (1 / d) * T^2 ≤ S + P := by
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ hdpos).2 (by simpa [mul_comm] using hpair)
  have hlt : A + S < S + P := by
    exact lt_of_lt_of_le (by simpa [S, T, d] using hA) hdiv_le
  dsimp [P] at hlt ⊢
  linarith
