import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackLD5__partition
import Submission.Obl.FoolingSlackLD5__level_seg
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackCross.boundsJ`

The J-side quadrant bounds: for `j ≥ m` the `J`-cell `(b_j, q_j)` lies in the SW box,
`u ≤ b_j` and `q_j < v`.

The proof uses the four counting identities of `Submission.FoolingSlackLD5.partition`
(`#{J-rows below a_i} = a_i - i`, `#{I-rows below b_j} = b_j - j`,
`#{J-columns above p_i} = D + i - p_i`, `#{I-columns below q_j} = q_j - (D - 1 - j)`)
and the non-vanishing of the `I`-level `a_i + p_i - (D + 2i)` from
`Submission.FoolingSlackLD5.level_seg`.  The two key cross inequalities are

* `i < k`, `m ≤ j`  ⟹  `a_i < b_j`  (so the `k` top `I`-rows lie below `b_j`),
* `k ≤ i`, `m ≤ j`  ⟹  `q_j < p_i`  (so the `L - k` bottom `I`-columns lie right of `q_j`),

and the counting identities then give `b_j = j + #\{i : a_i < b_j\} ≥ m + k = u` and
`q_j = (D - 1 - j) + #\{i : p_i < q_j\} ≤ (D - 1 - m) + k < v`.
-/

open Finset
open Submission.Obl.FoolingSlackLD5__level_seg

namespace Submission.Obl.FoolingSlackCross__boundsJ

variable {n : ℕ}

/-- In `Fin L`, the indices below `k` are counted by `k`, when `k ≤ L`. -/
lemma card_univ_filter_lt_fin {L k : ℕ} (hk : k ≤ L) :
    ((Finset.univ : Finset (Fin L)).filter (fun i => i.val < k)).card = k := by
  rcases lt_or_eq_of_le hk with h | h
  · have hEq : (Finset.univ : Finset (Fin L)).filter (fun i => i.val < k)
        = Finset.Iio (⟨k, h⟩ : Fin L) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
    rw [hEq, Fin.card_Iio]
  · subst h
    simp

end Submission.Obl.FoolingSlackCross__boundsJ

theorem Submission.FoolingSlackCross.boundsJ : ∀ (n : ℕ), 9 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → 5 ≤ L ∧ 5 ≤ D → ∀ (k m u v : ℕ), u = k + m ∧ v = k + (D - m) ∧ 1 ≤ u ∧ u ≤ n ∧ 1 ≤ v ∧ v ≤ n ∧ (∀ i : Fin L, (i.val < k ↔ (row i).val + (col i).val < D + 2 * i.val)) ∧ (∀ j : Fin D, (j.val < m ↔ (row2 j).val + D - 1 < (col2 j).val + 2 * j.val)) ∧ (∀ i : Fin L, (i.val < k ↔ (row i).val < u ∧ (col i).val < v)) ∧ (∀ j : Fin D, (j.val < m ↔ (row2 j).val < u ∧ v ≤ (col2 j).val)) → ∀ j : Fin D, m ≤ j.val → u ≤ (row2 j).val ∧ (col2 j).val < v := by
  intro n hn all_black hcard hrowinj hcolinj L D row col row2 col2
    hmem hrow hcol hmem2 hrow2 hcol2 hmaxL hmaxD hLD hcover h5
  intro k m u v hstruct j hj
  obtain ⟨hu, hv, h1u, hun, h1v, hvn, hD1, hD2, hD3, hD4⟩ := hstruct
  -- ## The counting facts and the non-vanishing of the `I`-level
  have hpart := Submission.FoolingSlackLD5.partition n hn all_black hcard hrowinj hcolinj
    L D row col row2 col2 hmem hrow hcol hmem2 hrow2 hcol2 hmaxL hmaxD hLD hcover h5
  obtain ⟨hdisj, hC1, hC2, hC3, hC4⟩ := hpart
  have hlev := Submission.FoolingSlackLD5.level_seg n hn all_black hcard hrowinj hcolinj
    L D row col row2 col2 hmem hrow hcol hmem2 hrow2 hcol2 hmaxL hmaxD hLD hcover h5
    ⟨hdisj, hC1, hC2, hC3, hC4⟩
  obtain ⟨k', m', hd_ne, he_ne, hsegD, hsegE⟩ := hlev
  -- ## Rows of the two chains, and columns of the two chains, are distinct
  have hrow_ne : ∀ (i : Fin L) (j : Fin D), (row i).val ≠ (row2 j).val := by
    intro i j h
    have h1 : (row2 j, col2 j) = (row i, col i) :=
      hrowinj (row2 j, col2 j) (hmem2 j) (row i, col i) (hmem i) (by simpa using h.symm)
    exact hdisj i j h1.symm
  have hcol_ne : ∀ (i : Fin L) (j : Fin D), (col i).val ≠ (col2 j).val := by
    intro i j h
    have h1 : (row2 j, col2 j) = (row i, col i) :=
      hcolinj (row2 j, col2 j) (hmem2 j) (row i, col i) (hmem i) (by simpa using h.symm)
    exact hdisj i j h1.symm
  -- ## Index bounds for the two chains
  have ha_ge : ∀ i : Fin L, i.val ≤ (row i).val := fun i => val_le_of_strictMono hrow i
  have hp_ge : ∀ i : Fin L, i.val ≤ (col i).val := fun i => val_le_of_strictMono hcol i
  have hp_le : ∀ i : Fin L, (col i).val ≤ D + i.val := by
    intro i
    have h := val_add_le_of_strictMono hcol i
    omega
  have hb_ge : ∀ j : Fin D, j.val ≤ (row2 j).val := fun j => val_le_of_strictMono hrow2 j
  have hq_ge : ∀ j : Fin D, D - 1 - j.val ≤ (col2 j).val :=
    fun j => val_le_of_strictAnti hcol2 j
  have hq_ub : ∀ j : Fin D, (col2 j).val + j.val ≤ n - 1 :=
    fun j => val_add_le_of_strictAnti hcol2 j
  -- ## Two cross inequalities between the chains
  -- (ii) `i < k` and `j ≥ m` force `a_i < b_j`.
  have hii : ∀ (i : Fin L) (j : Fin D), i.val < k → m ≤ j.val →
      (row i).val < (row2 j).val := by
    intro i j hik hjm
    have hd_neg : (row i).val + (col i).val < D + 2 * i.val := (hD1 i).mp hik
    have hf1 := filter_lt_eq (f := fun t : Fin D => (row2 t).val)
      (fun a b h => hrow2 a b h) (hC1 i)
    have hf2 := filter_gt_eq (f := fun t : Fin D => (col2 t).val)
      (fun a b h => hcol2 a b h) (hC3 i)
    have hnotD2 : ¬ ((row2 j).val + D - 1 < (col2 j).val + 2 * j.val) := fun hlt =>
      absurd ((hD2 j).mpr hlt) (not_lt.mpr hjm)
    by_contra hcon
    have hb_lt : (row2 j).val < (row i).val := by
      rcases lt_or_gt_of_ne (hrow_ne i j) with h | h
      · exact absurd h hcon
      · exact h
    have ha_gt : j.val < (row i).val - i.val := (hf1 j).mp hb_lt
    rcases lt_or_gt_of_ne (hcol_ne i j) with hpq | hqp
    · -- `p_i < q_j`: compare the `I`-counts at `b_j` and `q_j`
      have hf3 := filter_lt_eq (f := fun t : Fin L => (col t).val)
        (fun a b h => hcol a b h) (hC4 j)
      have hf4 := filter_lt_eq (f := fun t : Fin L => (row t).val)
        (fun a b h => hrow a b h) (hC2 j)
      have hP' : i.val < (col2 j).val - (D - 1 - j.val) := (hf3 i).mp hpq
      have hA' : (row2 j).val - j.val ≤ i.val := by
        by_contra hlt
        push_neg at hlt
        exact absurd ((hf4 i).mpr hlt) (not_lt.mpr (le_of_lt hb_lt))
      have hbge := hb_ge j
      have hqge := hq_ge j
      omega
    · -- `q_j < p_i`: contradict the negativity of the `I`-level
      have hPle : D + i.val - (col i).val ≤ j.val := by
        by_contra hlt
        push_neg at hlt
        exact absurd ((hf2 j).mpr hlt) (not_lt.mpr (le_of_lt hqp))
      have hage := ha_ge i
      have hple := hp_le i
      omega
  -- (iii) `k ≤ i` and `j ≥ m` force `q_j < p_i`.
  have hiii : ∀ (i : Fin L) (j : Fin D), k ≤ i.val → m ≤ j.val →
      (col2 j).val < (col i).val := by
    intro i j hik hjm
    have hd_ge : D + 2 * i.val ≤ (row i).val + (col i).val := by
      have hnot : ¬ ((row i).val + (col i).val < D + 2 * i.val) := fun h =>
        absurd ((hD1 i).mpr h) (not_lt.mpr hik)
      omega
    have hd_pos : D + 2 * i.val < (row i).val + (col i).val :=
      lt_of_le_of_ne hd_ge (Ne.symm (hd_ne i))
    have hf1 := filter_lt_eq (f := fun t : Fin D => (row2 t).val)
      (fun a b h => hrow2 a b h) (hC1 i)
    have hf2 := filter_gt_eq (f := fun t : Fin D => (col2 t).val)
      (fun a b h => hcol2 a b h) (hC3 i)
    have hf3 := filter_lt_eq (f := fun t : Fin L => (col t).val)
      (fun a b h => hcol a b h) (hC4 j)
    have hf4 := filter_lt_eq (f := fun t : Fin L => (row t).val)
      (fun a b h => hrow a b h) (hC2 j)
    have hnotD2 : ¬ ((row2 j).val + D - 1 < (col2 j).val + 2 * j.val) := fun hlt =>
      absurd ((hD2 j).mpr hlt) (not_lt.mpr hjm)
    by_contra hcon
    have hpq : (col i).val < (col2 j).val :=
      lt_of_le_of_ne (not_lt.mp hcon) (hcol_ne i j)
    have hP' : i.val < (col2 j).val - (D - 1 - j.val) := (hf3 i).mp hpq
    have hPgt : j.val < D + i.val - (col i).val := (hf2 j).mp hpq
    have hple := hp_le i
    have ha_gt : j.val < (row i).val - i.val := by omega
    have hb_lt : (row2 j).val < (row i).val := (hf1 j).mpr ha_gt
    have hA' : (row2 j).val - j.val ≤ i.val := by
      by_contra hlt
      push_neg at hlt
      exact absurd ((hf4 i).mpr hlt) (not_lt.mpr (le_of_lt hb_lt))
    have hbge := hb_ge j
    have hqge := hq_ge j
    omega
  -- ## The conclusion
  by_cases hmD : m ≤ D
  · have hkL : k ≤ L := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · omega
      · have hm1D : m - 1 < D := by omega
        let j0 : Fin D := ⟨m - 1, hm1D⟩
        have hj0lt : j0.val < m := by simp only [j0]; omega
        have hqj0 : v ≤ (col2 j0).val := ((hD4 j0).mp hj0lt).2
        have hub : (col2 j0).val + j0.val ≤ n - 1 := hq_ub j0
        have hj0val : j0.val = m - 1 := rfl
        omega
    have hb_u : u ≤ (row2 j).val := by
      have hsub : (Finset.univ.filter (fun i : Fin L => i.val < k))
          ⊆ (Finset.univ.filter (fun i : Fin L => (row i).val < (row2 j).val)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hii i j hi hj
      have hcard := Finset.card_le_card hsub
      rw [Submission.Obl.FoolingSlackCross__boundsJ.card_univ_filter_lt_fin hkL, hC2 j] at hcard
      have hbge := hb_ge j
      omega
    have hq_v : (col2 j).val < v := by
      have hsub : (Finset.univ.filter (fun i : Fin L => (col i).val < (col2 j).val))
          ⊆ (Finset.univ.filter (fun i : Fin L => i.val < k)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hik
        push_neg at hik
        exact absurd (hiii i j hik hj) (not_lt.mpr (le_of_lt hi))
      have hcard := Finset.card_le_card hsub
      rw [hC4 j, Submission.Obl.FoolingSlackCross__boundsJ.card_univ_filter_lt_fin hkL] at hcard
      have hqge := hq_ge j
      omega
    exact ⟨hb_u, hq_v⟩
  · exfalso
    omega
