import Mathlib

open Topology Filter

private def putnam_2000_b1_good {N : ℕ} (a b c : Fin N → ℤ) : Fin 7 → Fin N → Prop
  | ⟨0, _⟩, j => Odd (a j)
  | ⟨1, _⟩, j => Odd (b j)
  | ⟨2, _⟩, j => Odd (c j)
  | ⟨3, _⟩, j => Odd (a j + b j)
  | ⟨4, _⟩, j => Odd (a j + c j)
  | ⟨5, _⟩, j => Odd (b j + c j)
  | ⟨_, _⟩, j => Odd (a j + b j + c j)

private instance putnam_2000_b1_goodDecidable {N : ℕ} (a b c : Fin N → ℤ) (i : Fin 7)
    (j : Fin N) : Decidable (putnam_2000_b1_good a b c i j) := by
  unfold putnam_2000_b1_good
  split <;> infer_instance

private lemma putnam_2000_b1_good_0 {N : ℕ} (a b c : Fin N → ℤ) (j : Fin N) :
    putnam_2000_b1_good a b c 0 j ↔ Odd (a j) := Iff.rfl

private lemma putnam_2000_b1_good_1 {N : ℕ} (a b c : Fin N → ℤ) (j : Fin N) :
    putnam_2000_b1_good a b c 1 j ↔ Odd (b j) := Iff.rfl

private lemma putnam_2000_b1_good_2 {N : ℕ} (a b c : Fin N → ℤ) (j : Fin N) :
    putnam_2000_b1_good a b c 2 j ↔ Odd (c j) := Iff.rfl

private lemma putnam_2000_b1_good_3 {N : ℕ} (a b c : Fin N → ℤ) (j : Fin N) :
    putnam_2000_b1_good a b c 3 j ↔ Odd (a j + b j) := Iff.rfl

private lemma putnam_2000_b1_good_4 {N : ℕ} (a b c : Fin N → ℤ) (j : Fin N) :
    putnam_2000_b1_good a b c 4 j ↔ Odd (a j + c j) := Iff.rfl

private lemma putnam_2000_b1_good_5 {N : ℕ} (a b c : Fin N → ℤ) (j : Fin N) :
    putnam_2000_b1_good a b c 5 j ↔ Odd (b j + c j) := Iff.rfl

private lemma putnam_2000_b1_good_6 {N : ℕ} (a b c : Fin N → ℤ) (j : Fin N) :
    putnam_2000_b1_good a b c 6 j ↔ Odd (a j + b j + c j) := Iff.rfl

private lemma putnam_2000_b1_good_sum {N : ℕ} (a b c : Fin N → ℤ) (j : Fin N)
    (hj : Odd (a j) ∨ Odd (b j) ∨ Odd (c j)) :
    (∑ i : Fin 7, if putnam_2000_b1_good a b c i j then (1 : ℝ) else 0) = 4 := by
  rcases Int.even_or_odd (a j) with haE | haO
  · have hna : ¬ Odd (a j) := Int.not_odd_iff_even.mpr haE
    rcases Int.even_or_odd (b j) with hbE | hbO
    · have hnb : ¬ Odd (b j) := Int.not_odd_iff_even.mpr hbE
      rcases Int.even_or_odd (c j) with hcE | hcO
      · exfalso
        rcases hj with ha | hb | hc
        · exact hna ha
        · exact hnb hb
        · exact (Int.not_odd_iff_even.mpr hcE) hc
      · have hncE : ¬ Even (c j) := Int.not_even_iff_odd.mpr hcO
        rw [Fin.sum_univ_seven]
        simp only [putnam_2000_b1_good_0, putnam_2000_b1_good_1, putnam_2000_b1_good_2, putnam_2000_b1_good_3, putnam_2000_b1_good_4, putnam_2000_b1_good_5, putnam_2000_b1_good_6]
        norm_num [haE, hbE, hcO, hna, hnb, hncE, Int.odd_add]
    · have hnbE : ¬ Even (b j) := Int.not_even_iff_odd.mpr hbO
      rcases Int.even_or_odd (c j) with hcE | hcO
      · have hnc : ¬ Odd (c j) := Int.not_odd_iff_even.mpr hcE
        rw [Fin.sum_univ_seven]
        simp only [putnam_2000_b1_good_0, putnam_2000_b1_good_1, putnam_2000_b1_good_2, putnam_2000_b1_good_3, putnam_2000_b1_good_4, putnam_2000_b1_good_5, putnam_2000_b1_good_6]
        norm_num [haE, hbO, hcE, hna, hnbE, hnc, Int.odd_add]
      · have hncE : ¬ Even (c j) := Int.not_even_iff_odd.mpr hcO
        rw [Fin.sum_univ_seven]
        simp only [putnam_2000_b1_good_0, putnam_2000_b1_good_1, putnam_2000_b1_good_2, putnam_2000_b1_good_3, putnam_2000_b1_good_4, putnam_2000_b1_good_5, putnam_2000_b1_good_6]
        norm_num [haE, hbO, hcO, hna, hnbE, hncE, Int.odd_add]
  · have hnaE : ¬ Even (a j) := Int.not_even_iff_odd.mpr haO
    rcases Int.even_or_odd (b j) with hbE | hbO
    · have hnb : ¬ Odd (b j) := Int.not_odd_iff_even.mpr hbE
      rcases Int.even_or_odd (c j) with hcE | hcO
      · have hnc : ¬ Odd (c j) := Int.not_odd_iff_even.mpr hcE
        rw [Fin.sum_univ_seven]
        simp only [putnam_2000_b1_good_0, putnam_2000_b1_good_1, putnam_2000_b1_good_2, putnam_2000_b1_good_3, putnam_2000_b1_good_4, putnam_2000_b1_good_5, putnam_2000_b1_good_6]
        norm_num [haO, hbE, hcE, hnaE, hnb, hnc, Int.odd_add]
      · have hncE : ¬ Even (c j) := Int.not_even_iff_odd.mpr hcO
        rw [Fin.sum_univ_seven]
        simp only [putnam_2000_b1_good_0, putnam_2000_b1_good_1, putnam_2000_b1_good_2, putnam_2000_b1_good_3, putnam_2000_b1_good_4, putnam_2000_b1_good_5, putnam_2000_b1_good_6]
        norm_num [haO, hbE, hcO, hnaE, hnb, hncE, Int.odd_add]
    · have hnbE : ¬ Even (b j) := Int.not_even_iff_odd.mpr hbO
      rcases Int.even_or_odd (c j) with hcE | hcO
      · have hnc : ¬ Odd (c j) := Int.not_odd_iff_even.mpr hcE
        rw [Fin.sum_univ_seven]
        simp only [putnam_2000_b1_good_0, putnam_2000_b1_good_1, putnam_2000_b1_good_2, putnam_2000_b1_good_3, putnam_2000_b1_good_4, putnam_2000_b1_good_5, putnam_2000_b1_good_6]
        norm_num [haO, hbO, hcE, hnaE, hnbE, hnc, Int.odd_add]
      · have hncE : ¬ Even (c j) := Int.not_even_iff_odd.mpr hcO
        rw [Fin.sum_univ_seven]
        simp only [putnam_2000_b1_good_0, putnam_2000_b1_good_1, putnam_2000_b1_good_2, putnam_2000_b1_good_3, putnam_2000_b1_good_4, putnam_2000_b1_good_5, putnam_2000_b1_good_6]
        norm_num [haO, hbO, hcO, hnaE, hnbE, hncE, Int.odd_add]

/--
Let $a_j,b_j,c_j$ be integers for $1\leq j\leq N$. Assume for each $j$, at least one of $a_j,b_j,c_j$ is odd. Show that there exist integers $r$, $s$, $t$ such that $ra_j+sb_j+tc_j$ is odd for at least $4N/7$ values of $j$, $1\leq j\leq N$.
-/
theorem putnam_2000_b1
(N : ℕ)
(a b c : Fin N → ℤ)
(Nge1 : N ≥ 1)
(hodd : ∀ j : Fin N, Odd (a j) ∨ Odd (b j) ∨ Odd (c j))
: (∃ r s t : ℤ, {j : Fin N | Odd (r * a j + s * b j + t * c j)}.ncard ≥ (4 * N : ℝ) / 7) :=
by
  classical
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp Nge1
  let count : Fin 7 → ℝ :=
    fun i => ({j : Fin N | putnam_2000_b1_good a b c i j}.ncard : ℝ)
  have hcount (i : Fin 7) :
      count i = ∑ j : Fin N, if putnam_2000_b1_good a b c i j then (1 : ℝ) else 0 := by
    dsimp [count]
    rw [Set.ncard_eq_toFinset_card]
    simp [Finset.sum_boole]
  have hsum : (∑ i : Fin 7, count i) = (4 * N : ℝ) := by
    calc
      (∑ i : Fin 7, count i)
          = ∑ i : Fin 7, ∑ j : Fin N,
              if putnam_2000_b1_good a b c i j then (1 : ℝ) else 0 := by
              simp [hcount]
      _ = ∑ j : Fin N, ∑ i : Fin 7,
              if putnam_2000_b1_good a b c i j then (1 : ℝ) else 0 := by
              rw [Finset.sum_comm]
      _ = ∑ _j : Fin N, (4 : ℝ) := by
              refine Finset.sum_congr rfl ?_
              intro j _
              exact putnam_2000_b1_good_sum a b c j (hodd j)
      _ = (4 * N : ℝ) := by
              simp [Fintype.card_fin]
              ring
  have havg_sum :
      (∑ _i : Fin 7, ((4 * N : ℝ) / 7)) ≤ ∑ i : Fin 7, count i := by
    rw [hsum]
    have hconst : (∑ _i : Fin 7, ((4 * N : ℝ) / 7)) = (4 * N : ℝ) := by
      simp [Fintype.card_fin]
      ring
    rw [hconst]
  rcases Finset.exists_le_of_sum_le
      (s := (Finset.univ : Finset (Fin 7)))
      (f := fun _ : Fin 7 => ((4 * N : ℝ) / 7)) (g := count)
      (by simp) (by simpa using havg_sum) with ⟨i, _hi_mem, hi⟩
  fin_cases i
  · refine ⟨1, 0, 0, ?_⟩
    simpa [count, putnam_2000_b1_good] using! hi
  · refine ⟨0, 1, 0, ?_⟩
    simpa [count, putnam_2000_b1_good] using! hi
  · refine ⟨0, 0, 1, ?_⟩
    simpa [count, putnam_2000_b1_good] using! hi
  · refine ⟨1, 1, 0, ?_⟩
    simpa [count, putnam_2000_b1_good, add_assoc] using! hi
  · refine ⟨1, 0, 1, ?_⟩
    simpa [count, putnam_2000_b1_good, add_assoc] using! hi
  · refine ⟨0, 1, 1, ?_⟩
    simpa [count, putnam_2000_b1_good, add_assoc] using! hi
  · refine ⟨1, 1, 1, ?_⟩
    simpa [count, putnam_2000_b1_good, add_assoc] using hi
