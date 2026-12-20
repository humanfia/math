import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackOne__rigid_counts_dec
import Submission.Obl.FoolingSlackOne__rigid_base_cond.Counting
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackOne.rigid_base_cond`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackOne__rigid_base_cond`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackOne__rigid_base_cond/`
belong to this obligation.

## The argument

`I = {(row k, col k)}` is an increasing chain of four black cells and
`J = {(row2 l, col2 l)}` a decreasing chain of four black cells; across the two chains all
rows and all columns are distinct, so (with `8 = 4 + 4` rows and columns) the row sets and
the column sets of `I` and `J` partition the board.  Hence

* `row k = k + #{j | row2 j < row k}`,  `col k = k + #{j | col2 j < col k}`,
* `row2 l = l + #{i | row i < row2 l}`, `col2 l = (3 - l) + #{i | col i < col2 l}`.

Fix `k`.  If the first rank condition failed at `k`, then
`u = #{j | row2 j < row k}` and `4 - v = #{j | col2 j > col k}` would differ by at most one,
so there is an index `l` such that replacing the `l`-th cell of `J` by `(row k, col k)`
keeps it a decreasing chain (`dec_chain_update`).  That chain avoids `y_l`, while `I`
avoids `y_l` as well, contradicting essentiality at `y_l`.
The second rank condition is the transpose argument with `inc_chain_update`.
-/

theorem Submission.FoolingSlackOne.rigid_base_cond : ∀ (all_black : Finset (Imo2025P6.Point 8)) (row col row2 col2 : Fin 4 → Fin 8), (∀ i : Fin 4, (row i, col i) ∈ all_black) → (∀ i : Fin 4, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin 4, i < j → row i < row j) → (∀ i j : Fin 4, i < j → col i < col j) → (∀ i j : Fin 4, i < j → row2 i < row2 j) → (∀ i j : Fin 4, i < j → col2 j < col2 i) → (∀ i j : Fin 4, row i ≠ row2 j) → (∀ i j : Fin 4, col i ≠ col2 j) → (∀ x : Imo2025P6.Point 8, x ∈ all_black → ¬ ((∃ (row' : Fin 4 → Fin 8) (col' : Fin 4 → Fin 8), (∀ i : Fin 4, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin 4, i < j → row' i < row' j) ∧ (∀ i j : Fin 4, i < j → col' i < col' j) ∧ (∀ i : Fin 4, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin 4 → Fin 8) (col' : Fin 4 → Fin 8), (∀ i : Fin 4, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin 4, i < j → row' i < row' j) ∧ (∀ i j : Fin 4, i < j → col' j < col' i) ∧ (∀ i : Fin 4, (row' i, col' i) ≠ x)))) → ((∀ k : Fin 4, (row k).val + (col k).val ≤ 2 * k.val + 2 ∨ 2 * k.val + 6 ≤ (row k).val + (col k).val) ∧ (∀ l : Fin 4, (row2 l).val - l.val ≥ (col2 l).val - (3 - l.val) + 2 ∨ (col2 l).val - (3 - l.val) ≥ (row2 l).val - l.val + 2)) := by
  intro all_black row col row2 col2 hI_mem hJ_mem hrow hcol hrow2 hcol2 hrow_disj hcol_disj hess
  classical
  have hrow_inj : Function.Injective row := StrictMono.injective hrow
  have hcol_inj : Function.Injective col := StrictMono.injective hcol
  have hrow2_inj : Function.Injective row2 := StrictMono.injective hrow2
  constructor
  · -- First rank condition at `k`.
    intro k
    set u : ℕ := (Finset.univ.filter (fun j : Fin 4 => row2 j < row k)).card with hu_def
    set v : ℕ := (Finset.univ.filter (fun j : Fin 4 => col2 j < col k)).card with hv_def
    have hrow_eq : (row k).val = k.val + u := by
      rw [hu_def]
      exact Submission.Obl.FoolingSlackOne__rigid_base_cond.row_val_eq hrow hrow2 hrow_disj k
    have hcol_eq : (col k).val = k.val + v := by
      rw [hv_def]
      exact Submission.Obl.FoolingSlackOne__rigid_base_cond.col_val_eq hcol hcol2 hcol_disj k
    have hgoal : ((row k).val + (col k).val ≤ 2 * k.val + 2 ∨
        2 * k.val + 6 ≤ (row k).val + (col k).val) ↔ (u + v ≤ 2 ∨ 6 ≤ u + v) := by
      rw [hrow_eq, hcol_eq]
      constructor <;> intro h <;> omega
    rw [hgoal]
    by_contra hcon
    push_neg at hcon
    have hu4 : u ≤ 4 := by
      rw [hu_def]; simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin 4 => row2 j < row k))
    have hv4 : v ≤ 4 := by
      rw [hv_def]; simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin 4 => col2 j < col k))
    have huv3 : 3 ≤ u + v := by omega
    have huv5 : u + v ≤ 5 := by omega
    -- Prefix/suffix descriptions of the decreasing chain relative to `x_k`.
    have hrow_pref : ∀ i : Fin 4, row2 i < row k ↔ i.val < u := by
      intro i
      rw [hu_def]
      exact Submission.Obl.FoolingSlackOne__rigid_base_cond.row2_lt_iff hrow2 k i
    have hcol_suff : ∀ i : Fin 4, col2 i < col k ↔ 4 - v ≤ i.val := by
      intro i
      rw [hv_def]
      exact Submission.Obl.FoolingSlackOne__rigid_base_cond.col2_lt_iff hcol2 k i
    -- An index whose replacement by `x_k` keeps `J` decreasing.
    obtain ⟨l, hl1, hl2, hl3, hl4⟩ :=
      Submission.Obl.FoolingSlackOne__rigid_base_cond.exists_split_index u (4 - v) hu4
        (by omega) (by omega) (by omega)
    have hr_left : ∀ i : Fin 4, i < l → row2 i < row k := by
      intro i hi
      rw [hrow_pref]
      have hi' : i.val < l.val := hi
      omega
    have hr_right : ∀ i : Fin 4, l < i → row k < row2 i := by
      intro i hi
      have hi' : l.val < i.val := hi
      have hnu : ¬ row2 i < row k := by
        rw [hrow_pref]
        omega
      exact lt_of_le_of_ne (le_of_not_gt hnu) (hrow_disj k i)
    have hc_left : ∀ i : Fin 4, i < l → col k < col2 i := by
      intro i hi
      have hi' : i.val < l.val := hi
      have hnv : ¬ col2 i < col k := by
        rw [hcol_suff]
        omega
      exact lt_of_le_of_ne (le_of_not_gt hnv) (hcol_disj k i)
    have hc_right : ∀ i : Fin 4, l < i → col2 i < col k := by
      intro i hi
      have hi' : l.val < i.val := hi
      rw [hcol_suff]
      omega
    obtain ⟨hrow', hcol'⟩ :=
      Submission.Obl.FoolingSlackOne__rigid_counts_dec.dec_chain_update
        (row := row2) (col := col2) hrow2 hcol2 (k := l) (ry := row k) (cy := col k)
        hr_left hr_right hc_left hc_right
    refine hess (row2 l, col2 l) (hJ_mem l) ⟨?_, ?_⟩
    · exact ⟨row, col, hI_mem, hrow, hcol,
        fun i h => hrow_disj i l (congrArg Prod.fst h)⟩
    · refine ⟨Function.update row2 l (row k), Function.update col2 l (col k),
        ?_, hrow', hcol', ?_⟩
      · intro i
        by_cases hi : i = l
        · simp only [hi, Function.update_self]
          exact hI_mem k
        · simp only [Function.update_of_ne hi]
          exact hJ_mem i
      · intro i
        by_cases hi : i = l
        · simp only [hi, Function.update_self]
          intro h
          exact hrow_disj k l (congrArg Prod.fst h)
        · simp only [Function.update_of_ne hi]
          intro h
          exact hi (hrow2_inj (congrArg Prod.fst h))
  · -- Second rank condition at `l`.
    intro l
    set w : ℕ := (Finset.univ.filter (fun i : Fin 4 => row i < row2 l)).card with hw_def
    set z : ℕ := (Finset.univ.filter (fun i : Fin 4 => col i < col2 l)).card with hz_def
    have hrow2_eq : (row2 l).val = l.val + w := by
      rw [hw_def]
      exact Submission.Obl.FoolingSlackOne__rigid_base_cond.row2_val_eq hrow hrow2 hrow_disj l
    have hcol2_eq : (col2 l).val = (3 - l.val) + z := by
      rw [hz_def]
      exact Submission.Obl.FoolingSlackOne__rigid_base_cond.col2_val_eq hcol hcol2 hcol_disj l
    have hgoal : ((row2 l).val - l.val ≥ (col2 l).val - (3 - l.val) + 2 ∨
        (col2 l).val - (3 - l.val) ≥ (row2 l).val - l.val + 2) ↔
        (w ≥ z + 2 ∨ z ≥ w + 2) := by
      rw [hrow2_eq, hcol2_eq]
      constructor <;> intro h <;> omega
    rw [hgoal]
    by_contra hcon
    push_neg at hcon
    have hw4 : w ≤ 4 := by
      rw [hw_def]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin 4 => row i < row2 l))
    have hz4 : z ≤ 4 := by
      rw [hz_def]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin 4 => col i < col2 l))
    -- Prefix descriptions of the increasing chain relative to `y_l`.
    have hrow_pref : ∀ i : Fin 4, row i < row2 l ↔ i.val < w := by
      intro i
      rw [hw_def]
      exact Submission.Obl.FoolingSlackOne__rigid_base_cond.row_lt_iff hrow l i
    have hcol_pref : ∀ i : Fin 4, col i < col2 l ↔ i.val < z := by
      intro i
      rw [hz_def]
      exact Submission.Obl.FoolingSlackOne__rigid_base_cond.col_lt_iff hcol l i
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ :=
      Submission.Obl.FoolingSlackOne__rigid_base_cond.exists_split_index w z hw4 hz4
        (by omega) (by omega)
    have hr_left : ∀ i : Fin 4, i < k → row i < row2 l := by
      intro i hi
      rw [hrow_pref]
      have hi' : i.val < k.val := hi
      omega
    have hr_right : ∀ i : Fin 4, k < i → row2 l < row i := by
      intro i hi
      have hi' : k.val < i.val := hi
      have hnu : ¬ row i < row2 l := by
        rw [hrow_pref]
        omega
      exact lt_of_le_of_ne (le_of_not_gt hnu) (Ne.symm (hrow_disj i l))
    have hc_left : ∀ i : Fin 4, i < k → col i < col2 l := by
      intro i hi
      rw [hcol_pref]
      have hi' : i.val < k.val := hi
      omega
    have hc_right : ∀ i : Fin 4, k < i → col2 l < col i := by
      intro i hi
      have hi' : k.val < i.val := hi
      have hnv : ¬ col i < col2 l := by
        rw [hcol_pref]
        omega
      exact lt_of_le_of_ne (le_of_not_gt hnv) (Ne.symm (hcol_disj i l))
    obtain ⟨hrow', hcol'⟩ :=
      Submission.Obl.FoolingSlackOne__rigid_counts_dec.inc_chain_update
        (row := row) (col := col) hrow hcol (k := k) (ry := row2 l) (cy := col2 l)
        hr_left hr_right hc_left hc_right
    refine hess (row k, col k) (hI_mem k) ⟨?_, ?_⟩
    · refine ⟨Function.update row k (row2 l), Function.update col k (col2 l),
        ?_, hrow', hcol', ?_⟩
      · intro i
        by_cases hi : i = k
        · simp only [hi, Function.update_self]
          exact hJ_mem l
        · simp only [Function.update_of_ne hi]
          exact hI_mem i
      · intro i
        by_cases hi : i = k
        · simp only [hi, Function.update_self]
          intro h
          exact hrow_disj k l (congrArg Prod.fst h).symm
        · simp only [Function.update_of_ne hi]
          intro h
          exact hi (hrow_inj (congrArg Prod.fst h))
    · exact ⟨row2, col2, hJ_mem, hrow2, hcol2,
        fun j h => hrow_disj k j (congrArg Prod.fst h).symm⟩
