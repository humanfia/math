import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackOne__rigid_counts_dec
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackLD5.quadrant`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackLD5__quadrant`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackLD5__quadrant/`
belong to this obligation.
-/

open Finset

namespace Submission.Obl.FoolingSlackLD5__quadrant

open Finset

/-! ## Index bounds in a monotone chain -/

/-- In a strictly increasing chain, an index is at most the value there. -/
lemma index_le_val_of_strictMono {M N : ℕ} {f : Fin M → Fin N}
    (hf : ∀ i j : Fin M, i < j → f i < f j) (i : Fin M) : i.val ≤ (f i).val := by
  cases M with
  | zero => exact i.elim0
  | succ M =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt : (f (Fin.castSucc i)).val < (f i.succ).val :=
        Fin.lt_def.mp (hf _ _ Fin.castSucc_lt_succ)
      have h1 : (i.castSucc).val = i.val := rfl
      have h2 : (i.succ).val = i.val + 1 := rfl
      omega

/-- In a strictly decreasing chain, `M - 1 - j` is at most the value at `j`. -/
lemma sub_index_le_val_of_strictAnti {M N : ℕ} {g : Fin M → Fin N}
    (hg : ∀ i j : Fin M, i < j → g j < g i) (j : Fin M) :
    M - 1 - j.val ≤ (g j).val := by
  cases M with
  | zero => exact j.elim0
  | succ M =>
    induction j using Fin.reverseInduction with
    | last => simp
    | cast j ih =>
      have hlt : (g j.succ).val < (g (Fin.castSucc j)).val :=
        Fin.lt_def.mp (hg _ _ Fin.castSucc_lt_succ)
      have h1 : (j.succ).val = j.val + 1 := rfl
      have h2 : (Fin.castSucc j).val = j.val := rfl
      omega

/-- In a strictly increasing chain of `Fin n` with `L + D = n`, the value at index `i`
is at most `D + i`. -/
lemma val_le_add_of_strictMono {L D n : ℕ} (hLD : L + D = n) {f : Fin L → Fin n}
    (hf : ∀ i j : Fin L, i < j → f i < f j) (i : Fin L) : (f i).val ≤ D + i.val := by
  let g : Fin L → Fin n := fun k => ⟨n - 1 - (f k).val, by have := (f k).isLt; omega⟩
  have hg : ∀ a b : Fin L, a < b → g b < g a := by
    intro a b hab
    rw [Fin.lt_def]
    show n - 1 - (f b).val < n - 1 - (f a).val
    have h := Fin.lt_def.mp (hf a b hab)
    have hb := (f b).isLt
    have ha := (f a).isLt
    omega
  have h := sub_index_le_val_of_strictAnti hg i
  have hgi : (g i).val = n - 1 - (f i).val := rfl
  rw [hgi] at h
  have hi := (f i).isLt
  omega

/-! ## Cardinality bounds from strict monotonicity -/

/-- In a strictly increasing chain, if `x ≤ f j` then only the indices `j' < j` can have
`f j' < x`. -/
lemma card_filter_lt_le_index {M N : ℕ} {f : Fin M → Fin N}
    (hf : ∀ i j : Fin M, i < j → f i < f j) {x : ℕ} {j : Fin M}
    (h : x ≤ (f j).val) :
    (univ.filter (fun j' : Fin M => (f j').val < x)).card ≤ j.val := by
  have hmono : ∀ {a b : Fin M}, a ≤ b → (f a).val ≤ (f b).val := by
    intro a b hab
    rcases lt_or_eq_of_le hab with hlt | heq
    · exact (Fin.lt_def.mp (hf a b hlt)).le
    · subst heq; exact le_refl _
  have hsub : univ.filter (fun j' : Fin M => (f j').val < x)
      ⊆ univ.filter (fun j' : Fin M => j'.val < j.val) := by
    intro j' hj'
    simp only [mem_filter, mem_univ, true_and] at hj' ⊢
    by_contra hcon
    have hle : j.val ≤ j'.val := Nat.le_of_not_lt hcon
    have hmono' : (f j).val ≤ (f j').val := hmono (Fin.le_def.mpr hle)
    omega
  calc (univ.filter (fun j' : Fin M => (f j').val < x)).card
      ≤ (univ.filter (fun j' : Fin M => j'.val < j.val)).card := card_le_card hsub
    _ = j.val :=
        Submission.Obl.FoolingSlackOne__rigid_counts_dec.card_filter_val_lt M j.val
          (Nat.le_of_lt j.isLt)

/-- In a strictly increasing chain, if `f j < x` then the indices `j' ≤ j` all satisfy
`f j' < x`. -/
lemma le_card_filter_lt_of_lt {M N : ℕ} {f : Fin M → Fin N}
    (hf : ∀ i j : Fin M, i < j → f i < f j) {x : ℕ} {j : Fin M}
    (h : (f j).val < x) :
    j.val + 1 ≤ (univ.filter (fun j' : Fin M => (f j').val < x)).card := by
  have hmono : ∀ {a b : Fin M}, a ≤ b → (f a).val ≤ (f b).val := by
    intro a b hab
    rcases lt_or_eq_of_le hab with hlt | heq
    · exact (Fin.lt_def.mp (hf a b hlt)).le
    · subst heq; exact le_refl _
  have hsub : univ.filter (fun j' : Fin M => j'.val ≤ j.val)
      ⊆ univ.filter (fun j' : Fin M => (f j').val < x) := by
    intro j' hj'
    simp only [mem_filter, mem_univ, true_and] at hj' ⊢
    have hmono' : (f j').val ≤ (f j).val := hmono (Fin.le_def.mp hj')
    omega
  have hcard : (univ.filter (fun j' : Fin M => j'.val ≤ j.val)).card = j.val + 1 := by
    have hset : univ.filter (fun j' : Fin M => j'.val ≤ j.val)
        = univ.filter (fun j' : Fin M => j'.val < j.val + 1) := by
      ext j'
      simp [Nat.lt_succ_iff]
    rw [hset, Submission.Obl.FoolingSlackOne__rigid_counts_dec.card_filter_val_lt M
      (j.val + 1) (by omega)]
  calc j.val + 1 = (univ.filter (fun j' : Fin M => j'.val ≤ j.val)).card := hcard.symm
    _ ≤ (univ.filter (fun j' : Fin M => (f j').val < x)).card := card_le_card hsub

/-- In a strictly increasing chain, if `f j ≤ x` then the indices `j' < j` all satisfy
`f j' < x`. -/
lemma le_card_filter_lt_of_le {M N : ℕ} {f : Fin M → Fin N}
    (hf : ∀ i j : Fin M, i < j → f i < f j) {x : ℕ} {j : Fin M}
    (h : (f j).val ≤ x) :
    j.val ≤ (univ.filter (fun j' : Fin M => (f j').val < x)).card := by
  have hsub : univ.filter (fun j' : Fin M => j'.val < j.val)
      ⊆ univ.filter (fun j' : Fin M => (f j').val < x) := by
    intro j' hj'
    simp only [mem_filter, mem_univ, true_and] at hj' ⊢
    have hst : (f j').val < (f j).val := Fin.lt_def.mp (hf j' j hj')
    omega
  calc j.val = (univ.filter (fun j' : Fin M => j'.val < j.val)).card :=
        (Submission.Obl.FoolingSlackOne__rigid_counts_dec.card_filter_val_lt M j.val
          (Nat.le_of_lt j.isLt)).symm
    _ ≤ (univ.filter (fun j' : Fin M => (f j').val < x)).card := card_le_card hsub

/-- In a strictly decreasing chain, if `x ≤ g j` then every index `j' < j` satisfies
`x < g j'`. -/
lemma le_card_filter_gt_of_le {M N : ℕ} {g : Fin M → Fin N}
    (hg : ∀ i j : Fin M, i < j → g j < g i) {x : ℕ} {j : Fin M}
    (h : x ≤ (g j).val) :
    j.val ≤ (univ.filter (fun j' : Fin M => x < (g j').val)).card := by
  have hsub : univ.filter (fun j' : Fin M => j'.val < j.val)
      ⊆ univ.filter (fun j' : Fin M => x < (g j').val) := by
    intro j' hj'
    simp only [mem_filter, mem_univ, true_and] at hj' ⊢
    have hst : (g j).val < (g j').val := Fin.lt_def.mp (hg j' j hj')
    omega
  calc j.val = (univ.filter (fun j' : Fin M => j'.val < j.val)).card :=
        (Submission.Obl.FoolingSlackOne__rigid_counts_dec.card_filter_val_lt M j.val
          (Nat.le_of_lt j.isLt)).symm
    _ ≤ (univ.filter (fun j' : Fin M => x < (g j').val)).card := card_le_card hsub

/-- In a strictly decreasing chain, if `g j < x` then only the indices `j' < j` can have
`x < g j'`. -/
lemma card_filter_gt_le_index {M N : ℕ} {g : Fin M → Fin N}
    (hg : ∀ i j : Fin M, i < j → g j < g i) {x : ℕ} {j : Fin M}
    (h : (g j).val < x) :
    (univ.filter (fun j' : Fin M => x < (g j').val)).card ≤ j.val := by
  have hanti : ∀ {a b : Fin M}, a ≤ b → (g b).val ≤ (g a).val := by
    intro a b hab
    rcases lt_or_eq_of_le hab with hlt | heq
    · exact (Fin.lt_def.mp (hg a b hlt)).le
    · subst heq; exact le_refl _
  have hsub : univ.filter (fun j' : Fin M => x < (g j').val)
      ⊆ univ.filter (fun j' : Fin M => j'.val < j.val) := by
    intro j' hj'
    simp only [mem_filter, mem_univ, true_and] at hj' ⊢
    by_contra hcon
    have hle : j.val ≤ j'.val := Nat.le_of_not_lt hcon
    have hanti' : (g j').val ≤ (g j).val := hanti (Fin.le_def.mpr hle)
    omega
  calc (univ.filter (fun j' : Fin M => x < (g j').val)).card
      ≤ (univ.filter (fun j' : Fin M => j'.val < j.val)).card := card_le_card hsub
    _ = j.val :=
        Submission.Obl.FoolingSlackOne__rigid_counts_dec.card_filter_val_lt M j.val
          (Nat.le_of_lt j.isLt)

end Submission.Obl.FoolingSlackLD5__quadrant
open Submission.Obl.FoolingSlackLD5__quadrant

theorem Submission.FoolingSlackLD5.quadrant : ∀ (n : ℕ), 9 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → 5 ≤ L ∧ 5 ≤ D → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) ∧ (∀ i : Fin L, (Finset.univ.filter (fun j : Fin D => (row2 j).val < (row i).val)).card = (row i).val - i.val) ∧ (∀ j : Fin D, (Finset.univ.filter (fun i : Fin L => (row i).val < (row2 j).val)).card = (row2 j).val - j.val) ∧ (∀ i : Fin L, (Finset.univ.filter (fun j : Fin D => (col i).val < (col2 j).val)).card = D + i.val - (col i).val) ∧ (∀ j : Fin D, (Finset.univ.filter (fun i : Fin L => (col i).val < (col2 j).val)).card = (col2 j).val - (D - 1 - j.val)) → ∀ k m : ℕ, (∀ i : Fin L, (row i).val + (col i).val ≠ D + 2 * i.val) ∧ (∀ j : Fin D, (row2 j).val + D - 1 ≠ (col2 j).val + 2 * j.val) ∧ (∀ i : Fin L, (i.val < k ↔ (row i).val + (col i).val < D + 2 * i.val)) ∧ (∀ j : Fin D, (j.val < m ↔ (row2 j).val + D - 1 < (col2 j).val + 2 * j.val)) → (∀ i : Fin L, ∀ j : Fin D, k ≤ i.val → j.val < m → (row2 j).val < (row i).val) ∧ (∀ i : Fin L, ∀ j : Fin D, i.val < k → m ≤ j.val → (row i).val < (row2 j).val) ∧ (∀ i : Fin L, ∀ j : Fin D, k ≤ i.val → m ≤ j.val → (col2 j).val < (col i).val) ∧ (∀ i : Fin L, ∀ j : Fin D, i.val < k → j.val < m → (col i).val < (col2 j).val) := by
  intro n hn all_black hcard hrow_uniq hcol_uniq L D row col row2 col2
    hmem hrow_mono hcol_mono hmem2 hrow2_mono hcol2_anti
    hmaxL hmaxD hLD hcover h5 hcounts k m hlevel
  obtain ⟨hdisj, hcnt1, hcnt2, hcnt3, hcnt4⟩ := hcounts
  obtain ⟨hd_ne, he_ne, hk_iff, hm_iff⟩ := hlevel
  -- No `I`-cell and `J`-cell share a row or a column: two black cells in one row
  -- (or column) coincide, which the disjointness hypothesis forbids.
  have hrow_ne : ∀ (i : Fin L) (j : Fin D), (row i).val ≠ (row2 j).val := by
    intro i j h
    exact hdisj i j (hrow_uniq (row i, col i) (hmem i) (row2 j, col2 j) (hmem2 j) h)
  have hcol_ne : ∀ (i : Fin L) (j : Fin D), (col i).val ≠ (col2 j).val := by
    intro i j h
    exact hdisj i j (hcol_uniq (row i, col i) (hmem i) (row2 j, col2 j) (hmem2 j) h)
  -- The two level functions, with their signs read off the level hypotheses.
  have hd_pos : ∀ i : Fin L, k ≤ i.val → D + 2 * i.val < (row i).val + (col i).val := by
    intro i hk
    have h1 : ¬ ((row i).val + (col i).val < D + 2 * i.val) :=
      fun hlt => absurd ((hk_iff i).mpr hlt) (not_lt.mpr hk)
    have h2 := hd_ne i
    omega
  have hd_neg : ∀ i : Fin L, i.val < k → (row i).val + (col i).val < D + 2 * i.val :=
    fun i hk => (hk_iff i).mp hk
  have he_pos : ∀ j : Fin D, j.val < m → (row2 j).val + D - 1 < (col2 j).val + 2 * j.val :=
    fun j hj => (hm_iff j).mp hj
  have he_neg : ∀ j : Fin D, m ≤ j.val → (col2 j).val + 2 * j.val < (row2 j).val + D - 1 := by
    intro j hj
    have h1 : ¬ ((row2 j).val + D - 1 < (col2 j).val + 2 * j.val) :=
      fun hlt => absurd ((hm_iff j).mpr hlt) (not_lt.mpr hj)
    have h2 := he_ne j
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (i) `k ≤ i` and `j < m` give `b_j < a_i`.
    intro i j hk hj
    have hd := hd_pos i hk
    have he := he_pos j hj
    by_contra hcon
    have hle : (row i).val ≤ (row2 j).val := Nat.le_of_not_lt hcon
    have hlt : (row i).val < (row2 j).val := lt_of_le_of_ne hle (hrow_ne i j)
    have hc1 : (univ.filter (fun j' : Fin D => (row2 j').val < (row i).val)).card ≤ j.val :=
      card_filter_lt_le_index hrow2_mono hle
    have h1 : (row i).val ≤ i.val + j.val := by
      have hcnt := hcnt1 i
      omega
    have hp : D + i.val + 1 ≤ (col i).val + j.val := by
      have hjD : j.val < D := j.isLt
      omega
    by_cases hpq : (col2 j).val < (col i).val
    · have hqj : D - 1 - j.val ≤ (col2 j).val :=
        sub_index_le_val_of_strictAnti hcol2_anti j
      have hc4 : (univ.filter (fun i' : Fin L => (col i').val < (col2 j).val)).card ≤ i.val :=
        card_filter_lt_le_index hcol_mono (Nat.le_of_lt hpq)
      have hc2 : i.val + 1 ≤
          (univ.filter (fun i' : Fin L => (row i').val < (row2 j).val)).card :=
        le_card_filter_lt_of_lt hrow_mono hlt
      have hbj : j.val ≤ (row2 j).val := index_le_val_of_strictMono hrow2_mono j
      have h2 : i.val + j.val + 1 ≤ (row2 j).val := by
        have hcnt := hcnt2 j
        omega
      have h3 : (col2 j).val + j.val ≤ D - 1 + i.val := by
        have hcnt := hcnt4 j
        omega
      omega
    · have hpi : (col i).val ≤ D + i.val := val_le_add_of_strictMono hLD hcol_mono i
      have hc3 : j.val ≤
          (univ.filter (fun j' : Fin D => (col i).val < (col2 j').val)).card :=
        le_card_filter_gt_of_le hcol2_anti (Nat.le_of_not_lt hpq)
      have h3 : (col i).val + j.val ≤ D + i.val := by
        have hcnt := hcnt3 i
        omega
      omega
  · -- (ii) `i < k` and `m ≤ j` give `a_i < b_j`.
    intro i j hk hj
    have hd := hd_neg i hk
    have he := he_neg j hj
    by_contra hcon
    have hle : (row2 j).val ≤ (row i).val := Nat.le_of_not_lt hcon
    have hlt : (row2 j).val < (row i).val := lt_of_le_of_ne hle (Ne.symm (hrow_ne i j))
    have hc1 : j.val + 1 ≤
        (univ.filter (fun j' : Fin D => (row2 j').val < (row i).val)).card :=
      le_card_filter_lt_of_lt hrow2_mono hlt
    have hai : i.val ≤ (row i).val := index_le_val_of_strictMono hrow_mono i
    have h1 : i.val + j.val + 1 ≤ (row i).val := by
      have hcnt := hcnt1 i
      omega
    have hp : (col i).val + j.val + 1 ≤ D + i.val := by
      have hjD : j.val < D := j.isLt
      omega
    by_cases hpq : (col2 j).val < (col i).val
    · have hpi : (col i).val ≤ D + i.val := val_le_add_of_strictMono hLD hcol_mono i
      have hc3 : (univ.filter (fun j' : Fin D => (col i).val < (col2 j').val)).card ≤ j.val :=
        card_filter_gt_le_index hcol2_anti hpq
      have h3 : D + i.val ≤ (col i).val + j.val := by
        have hcnt := hcnt3 i
        omega
      omega
    · have hci : i.val ≤ (col i).val := index_le_val_of_strictMono hcol_mono i
      have hc4 : i.val ≤
          (univ.filter (fun i' : Fin L => (col i').val < (col2 j).val)).card :=
        le_card_filter_lt_of_le hcol_mono (Nat.le_of_not_lt hpq)
      have hqj : D - 1 - j.val ≤ (col2 j).val :=
        sub_index_le_val_of_strictAnti hcol2_anti j
      have hbj : j.val ≤ (row2 j).val := index_le_val_of_strictMono hrow2_mono j
      have hc2 : (univ.filter (fun i' : Fin L => (row i').val < (row2 j).val)).card ≤ i.val :=
        card_filter_lt_le_index hrow_mono hle
      have h2 : (row2 j).val ≤ i.val + j.val := by
        have hcnt := hcnt2 j
        omega
      have h4 : D - 1 + i.val ≤ (col2 j).val + j.val := by
        have hcnt := hcnt4 j
        omega
      omega
  · -- (iii) `k ≤ i` and `m ≤ j` give `q_j < p_i`.
    intro i j hk hj
    have hd := hd_pos i hk
    have he := he_neg j hj
    by_contra hcon
    have hle : (col i).val ≤ (col2 j).val := Nat.le_of_not_lt hcon
    have hlt : (col i).val < (col2 j).val := lt_of_le_of_ne hle (hcol_ne i j)
    have hc3 : j.val ≤
        (univ.filter (fun j' : Fin D => (col i).val < (col2 j').val)).card :=
      le_card_filter_gt_of_le hcol2_anti hle
    have hpi : (col i).val ≤ D + i.val := val_le_add_of_strictMono hLD hcol_mono i
    have h3 : (col i).val + j.val ≤ D + i.val := by
      have hcnt := hcnt3 i
      omega
    have h1 : i.val + j.val + 1 ≤ (row i).val := by
      have hjD : j.val < D := j.isLt
      omega
    have hb : (row2 j).val < (row i).val := by
      by_contra hbcon
      have hble : (row i).val ≤ (row2 j).val := Nat.le_of_not_lt hbcon
      have hc1 : (univ.filter (fun j' : Fin D => (row2 j').val < (row i).val)).card ≤ j.val :=
        card_filter_lt_le_index hrow2_mono hble
      have hcnt := hcnt1 i
      omega
    have hbj : j.val ≤ (row2 j).val := index_le_val_of_strictMono hrow2_mono j
    have hc2 : (univ.filter (fun i' : Fin L => (row i').val < (row2 j).val)).card ≤ i.val :=
      card_filter_lt_le_index hrow_mono (Nat.le_of_lt hb)
    have h2 : (row2 j).val ≤ i.val + j.val := by
      have hcnt := hcnt2 j
      omega
    have hqj : D - 1 - j.val ≤ (col2 j).val :=
      sub_index_le_val_of_strictAnti hcol2_anti j
    have hc4 : i.val ≤
        (univ.filter (fun i' : Fin L => (col i').val < (col2 j).val)).card :=
      le_card_filter_lt_of_le hcol_mono hle
    have h4 : D - 1 + i.val ≤ (col2 j).val + j.val := by
      have hcnt := hcnt4 j
      omega
    omega
  · -- (iv) `i < k` and `j < m` give `p_i < q_j`.
    intro i j hk hj
    have hd := hd_neg i hk
    have he := he_pos j hj
    by_contra hcon
    have hle : (col2 j).val ≤ (col i).val := Nat.le_of_not_lt hcon
    have hlt : (col2 j).val < (col i).val := lt_of_le_of_ne hle (Ne.symm (hcol_ne i j))
    have hc3 : (univ.filter (fun j' : Fin D => (col i).val < (col2 j').val)).card ≤ j.val :=
      card_filter_gt_le_index hcol2_anti hlt
    have hpi : (col i).val ≤ D + i.val := val_le_add_of_strictMono hLD hcol_mono i
    have h3 : D + i.val ≤ (col i).val + j.val := by
      have hcnt := hcnt3 i
      omega
    have h1 : (row i).val + 1 ≤ i.val + j.val := by
      have hjD : j.val < D := j.isLt
      omega
    have hb : (row i).val < (row2 j).val := by
      by_contra hbcon
      have hble : (row2 j).val ≤ (row i).val := Nat.le_of_not_lt hbcon
      have hblt : (row2 j).val < (row i).val := lt_of_le_of_ne hble (Ne.symm (hrow_ne i j))
      have hc1 : j.val + 1 ≤
          (univ.filter (fun j' : Fin D => (row2 j').val < (row i).val)).card :=
        le_card_filter_lt_of_lt hrow2_mono hblt
      have hcnt := hcnt1 i
      omega
    have hbj : j.val ≤ (row2 j).val := index_le_val_of_strictMono hrow2_mono j
    have hc2 : i.val + 1 ≤
        (univ.filter (fun i' : Fin L => (row i').val < (row2 j).val)).card :=
      le_card_filter_lt_of_lt hrow_mono hb
    have h2 : i.val + j.val + 1 ≤ (row2 j).val := by
      have hcnt := hcnt2 j
      omega
    have hqj : D - 1 - j.val ≤ (col2 j).val :=
      sub_index_le_val_of_strictAnti hcol2_anti j
    have hc4 : (univ.filter (fun i' : Fin L => (col i').val < (col2 j).val)).card ≤ i.val :=
      card_filter_lt_le_index hcol_mono (Nat.le_of_lt hlt)
    have h4 : (col2 j).val + j.val ≤ D - 1 + i.val := by
      have hcnt := hcnt4 j
      omega
    omega
