import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackLD5__level_seg
import Submission.Obl.FoolingSlackLD5__partition
import Submission.Obl.FoolingSlackCross__boundsJ
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackLD5.strong_st`

Strong quadrant structure.  From the partition counting identities, the four cross inequalities
and `u = k + m`, `v = k + (D - m)`, prove that every chain cell outside the `k` (resp. `m`)
initial segment lies at or beyond the row/column cut:

* `k ≤ i → u ≤ a_i`, `k ≤ i → v ≤ p_i` (proved here);
* `m ≤ j → u ≤ b_j`, `m ≤ j → q_j < v` (the sibling statement
  `Submission.FoolingSlackCross.boundsJ`, imported from lib).

The proof of the `I`-side needs `m ≤ D`: if `m > D` then every `J`-cell would have `b_j < u` and
`q_j ≥ v`, and the level inequality at `j = D - 1` together with the last two counting identities
produces an `I`-cell above `b_{D-1}` and left of `q_{D-1}`; appending it to the `J`-chain gives a
decreasing chain of length `D + 1`, contradicting the maximality of `D`.  With `m ≤ D` the two
`I`-counts are bounded by `m` below/above the cut and the identities give the result.
-/

open Finset
open Submission.Obl.FoolingSlackLD5__level_seg
open Submission.Obl.FoolingSlackLD5__partition
open Submission.Obl.FoolingSlackCross__boundsJ

namespace Submission.Obl.FoolingSlackLD5__strong_st

variable {n : ℕ}

/-- A strictly increasing `Fin L → Fin n` chain with `L + D = n` has `f i ≤ D + i`. -/
lemma le_add_of_strictMono {L D : ℕ} {f : Fin L → Fin n}
    (hf : ∀ i j : Fin L, i < j → f i < f j) (hLD : L + D = n) (i : Fin L) :
    (f i).val ≤ D + i.val := by
  have h := val_add_le_of_strictMono hf i
  have hi : i.val ≤ L - 1 := by have := i.isLt; omega
  omega

end Submission.Obl.FoolingSlackLD5__strong_st

theorem Submission.FoolingSlackLD5.strong_st : ∀ (n : ℕ), 9 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → 5 ≤ L ∧ 5 ≤ D → ∀ (k m u v : ℕ), (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) ∧ (∀ i : Fin L, (Finset.univ.filter (fun j : Fin D => (row2 j).val < (row i).val)).card = (row i).val - i.val) ∧ (∀ j : Fin D, (Finset.univ.filter (fun i : Fin L => (row i).val < (row2 j).val)).card = (row2 j).val - j.val) ∧ (∀ i : Fin L, (Finset.univ.filter (fun j : Fin D => (col i).val < (col2 j).val)).card = D + i.val - (col i).val) ∧ (∀ j : Fin D, (Finset.univ.filter (fun i : Fin L => (col i).val < (col2 j).val)).card = (col2 j).val - (D - 1 - j.val)) → (∀ (i : Fin L) (j : Fin D), k ≤ i.val → j.val < m → (row2 j).val < (row i).val) → (∀ (i : Fin L) (j : Fin D), i.val < k → m ≤ j.val → (row i).val < (row2 j).val) → (∀ (i : Fin L) (j : Fin D), k ≤ i.val → m ≤ j.val → (col2 j).val < (col i).val) → (∀ (i : Fin L) (j : Fin D), i.val < k → j.val < m → (col i).val < (col2 j).val) → u = k + m ∧ v = k + (D - m) ∧ 1 ≤ u ∧ u ≤ n ∧ 1 ≤ v ∧ v ≤ n ∧ (∀ i : Fin L, (i.val < k ↔ (row i).val + (col i).val < D + 2 * i.val)) ∧ (∀ j : Fin D, (j.val < m ↔ (row2 j).val + D - 1 < (col2 j).val + 2 * j.val)) ∧ (∀ i : Fin L, (i.val < k ↔ (row i).val < u ∧ (col i).val < v)) ∧ (∀ j : Fin D, (j.val < m ↔ (row2 j).val < u ∧ v ≤ (col2 j).val)) → (∀ i : Fin L, k ≤ i.val → u ≤ (row i).val) ∧ (∀ i : Fin L, k ≤ i.val → v ≤ (col i).val) ∧ (∀ j : Fin D, m ≤ j.val → u ≤ (row2 j).val) ∧ (∀ j : Fin D, m ≤ j.val → (col2 j).val < v) := by
  intro n hn all_black hcard hrowinj hcolinj L D row col row2 col2
    hmem hrow hcol hmem2 hrow2 hcol2 hmaxL hmaxD hLD hcover h5
  intro k m u v hP hX1 hX2 hX3 hX4 hstruct
  obtain ⟨hdisj, hRa, hRb, hCp, hCq⟩ := hP
  have hstruct' := hstruct
  obtain ⟨hu, hv, h1u, hun, h1v, hvn, hlevI, hlevJ, hQI, hQJ⟩ := hstruct'
  -- ## Rows (columns) of the two chains are distinct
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
  have hp_le : ∀ i : Fin L, (col i).val ≤ D + i.val :=
    fun i => Submission.Obl.FoolingSlackLD5__strong_st.le_add_of_strictMono hcol hLD i
  have hb_ge : ∀ j : Fin D, j.val ≤ (row2 j).val := fun j => val_le_of_strictMono hrow2 j
  have hq_ge : ∀ j : Fin D, D - 1 - j.val ≤ (col2 j).val :=
    fun j => val_le_of_strictAnti hcol2 j
  have hq_ub : ∀ j : Fin D, (col2 j).val + j.val ≤ n - 1 :=
    fun j => val_add_le_of_strictAnti hcol2 j
  -- ## `m ≤ D`
  have hmD : m ≤ D := by
    by_contra hcon
    push_neg at hcon
    -- the last `J`-cell
    let j0 : Fin D := ⟨D - 1, by omega⟩
    have hj0val : j0.val = D - 1 := rfl
    have hj0m : j0.val < m := by omega
    have hlev := (hlevJ j0).mp hj0m
    have hq0 : v ≤ (col2 j0).val := ((hQJ j0).mp hj0m).2
    -- the two sets of `I`-indices
    have hsplit : (univ.filter (fun i : Fin L => (row2 j0).val < (row i).val)).card
        + (univ.filter (fun i : Fin L => (row i).val < (row2 j0).val)).card = L :=
      card_above_add_below (fun i : Fin L => (row i).val) (row2 j0).val
        (fun i => hrow_ne i j0)
    have hS1card : (univ.filter (fun i : Fin L => (row2 j0).val < (row i).val)).card
        = L - ((row2 j0).val - j0.val) := by
      have h := hRb j0
      omega
    have hS2card : (univ.filter (fun i : Fin L => (col i).val < (col2 j0).val)).card
        = (col2 j0).val := by
      have h := hCq j0
      omega
    have hpos : 0 < (univ.filter (fun i : Fin L => (row2 j0).val < (row i).val)
        ∩ univ.filter (fun i : Fin L => (col i).val < (col2 j0).val)).card := by
      have hunion := Finset.card_union_add_card_inter
        (s := univ.filter (fun i : Fin L => (row2 j0).val < (row i).val))
        (t := univ.filter (fun i : Fin L => (col i).val < (col2 j0).val))
      have hle : (univ.filter (fun i : Fin L => (row2 j0).val < (row i).val)
          ∪ univ.filter (fun i : Fin L => (col i).val < (col2 j0).val)).card ≤ L := by
        have hsub : (univ.filter (fun i : Fin L => (row2 j0).val < (row i).val)
            ∪ univ.filter (fun i : Fin L => (col i).val < (col2 j0).val)) ⊆ univ :=
          fun x _ => mem_univ x
        simpa using Finset.card_le_card hsub
      rw [hS1card, hS2card] at hunion
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_inter] at hi
    obtain ⟨hi1, hi2⟩ := hi
    simp only [mem_filter, mem_univ, true_and] at hi1 hi2
    -- the extended decreasing chain
    set R : Fin (D + 1) → Fin n := Fin.snoc (fun t : Fin D => row2 t) (row i) with hRdef
    set C : Fin (D + 1) → Fin n := Fin.snoc (fun t : Fin D => col2 t) (col i) with hCdef
    have hRcast : ∀ t : Fin D, R t.castSucc = row2 t := fun t => by simp [hRdef]
    have hRlast : R (Fin.last D) = row i := by simp [hRdef]
    have hCcast : ∀ t : Fin D, C t.castSucc = col2 t := fun t => by simp [hCdef]
    have hClast : C (Fin.last D) = col i := by simp [hCdef]
    have hmem' : ∀ t : Fin (D + 1), (R t, C t) ∈ all_black := by
      intro t
      induction t using Fin.lastCases with
      | last => rw [hRlast, hClast]; exact hmem i
      | cast t => rw [hRcast, hCcast]; exact hmem2 t
    have hRmono : ∀ s t : Fin (D + 1), s < t → R s < R t := by
      intro s t hst
      induction t using Fin.lastCases with
      | last =>
        induction s using Fin.lastCases with
        | last => exact absurd hst (lt_irrefl _)
        | cast s =>
          rw [hRcast, hRlast]
          have hsle : (s : Fin D) ≤ j0 := by
            rw [Fin.le_def]
            simp only [hj0val]
            have := s.isLt
            omega
          rcases lt_or_eq_of_le hsle with hlt | heq
          · have h1 : row2 s < row2 j0 := hrow2 s j0 hlt
            have h2 : (row2 j0).val < (row i).val := hi1
            exact lt_trans h1 h2
          · rw [heq]
            exact hi1
      | cast t =>
        induction s using Fin.lastCases with
        | last =>
          exfalso
          have h1 : (Fin.last D).val < (t.castSucc).val := hst
          simp only [Fin.val_last, Fin.val_castSucc] at h1
          have := t.isLt
          omega
        | cast s =>
          rw [hRcast, hRcast]
          exact hrow2 s t (by simpa using hst)
    have hCanti : ∀ s t : Fin (D + 1), s < t → C t < C s := by
      intro s t hst
      induction t using Fin.lastCases with
      | last =>
        induction s using Fin.lastCases with
        | last => exact absurd hst (lt_irrefl _)
        | cast s =>
          rw [hCcast, hClast]
          have hsle : (s : Fin D) ≤ j0 := by
            rw [Fin.le_def]
            simp only [hj0val]
            have := s.isLt
            omega
          rcases lt_or_eq_of_le hsle with hlt | heq
          · have h1 : col2 j0 < col2 s := hcol2 s j0 hlt
            have h2 : (col i).val < (col2 j0).val := hi2
            exact lt_trans h2 h1
          · rw [heq]
            exact hi2
      | cast t =>
        induction s using Fin.lastCases with
        | last =>
          exfalso
          have h1 : (Fin.last D).val < (t.castSucc).val := hst
          simp only [Fin.val_last, Fin.val_castSucc] at h1
          have := t.isLt
          omega
        | cast s =>
          rw [hCcast, hCcast]
          exact hcol2 s t (by simpa using hst)
    have hfin := hmaxD (D + 1) R C hmem' hRmono hCanti
    omega
  -- ## The `I`-side
  have hG1 : ∀ i : Fin L, k ≤ i.val → u ≤ (row i).val := by
    intro i hik
    have hsub : (univ.filter (fun j : Fin D => j.val < m))
        ⊆ (univ.filter (fun j : Fin D => (row2 j).val < (row i).val)) := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact hX1 i j hik hj
    have hcard := Finset.card_le_card hsub
    rw [card_univ_filter_lt_fin hmD, hRa i] at hcard
    have hage := ha_ge i
    omega
  have hG2 : ∀ i : Fin L, k ≤ i.val → v ≤ (col i).val := by
    intro i hik
    have hsub : (univ.filter (fun j : Fin D => (col i).val < (col2 j).val))
        ⊆ (univ.filter (fun j : Fin D => j.val < m)) := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_contra hjm
      push_neg at hjm
      exact absurd (hX3 i j hik hjm) (not_lt.mpr (le_of_lt hj))
    have hcard := Finset.card_le_card hsub
    rw [hCp i, card_univ_filter_lt_fin hmD] at hcard
    have hple := hp_le i
    omega
  -- ## The `J`-side, from lib
  have hJ := Submission.FoolingSlackCross.boundsJ n hn all_black hcard hrowinj hcolinj
    L D row col row2 col2 hmem hrow hcol hmem2 hrow2 hcol2 hmaxL hmaxD hLD hcover h5
    k m u v hstruct
  exact ⟨hG1, hG2, fun j hj => (hJ j hj).1, fun j hj => (hJ j hj).2⟩
