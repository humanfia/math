import Mathlib
import ChallengeDeps
import Submission.Obl.FreeSlack__slot
import Submission.Obl.FreeSlack__classify
import Submission.Obl.FreeSlack__star
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackOne.free_case`

Glue for the split of this obligation into three children.  In the free case the two
maximum chains avoiding the free cell `x` cover every black cell except `x` and meet in
exactly one cell `p = (k, c*)`; the *slot set* of the board relative to `p` is

* the cross flag `(r, σ (r ± 1))` of every row `r ≠ k` (the column of the black cell of the
  neighbouring row towards `k`),
* the own flag of every row `r ≠ k` (the neighbour of the row's black cell on the side away
  from `c*`, dropped at the two boundary columns),
* the two neighbours `(k, c* - 1)`, `(k, c* + 1)` of the black cell of row `k`.

The children prove that this set has `2n - 3` cells or `2n - 2` cells (exactly one less when
the cross flag and the own flag of one row coincide), that every non-separated pair of its
cells is an own/cross pair on the exceptional side, that a coincidence kills every conflict,
and that all conflicts go through one common cell.  The glue below assembles a separated set
of `n - 1 + L + D - 2 = 2n - 3` white cells: if a coincidence occurs the slot set itself is
separated, otherwise it has `2n - 2` cells and deleting the common conflict cell (or, when
there is no conflict, any cell or none) leaves at least `2n - 3` separated cells, of which a
subset of the exact size is taken.
-/

namespace Submission.Obl.FoolingSlackOne__free_case

open Imo2025P6

end Submission.Obl.FoolingSlackOne__free_case

theorem Submission.FoolingSlackOne.free_case : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∃ x : Imo2025P6.Point n, x ∈ all_black ∧ (∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ x))) → ∃ S : Finset (Imo2025P6.Point n), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = n - 1 + L + D - 2 := by
  intro n _ hn all_black hcard hrowB hcolB L D row col row2 col2
    hmem hrow hcol hmem2 hrow2 hcol2 hLmax hDmax hLD hfree
  -- the free cell and the two maximum chains avoiding it
  obtain ⟨x, hxB, ⟨rowI, colI, hmemI, hrowI, hcolI, hneI⟩,
    ⟨rowJ, colJ, hmemJ, hrowJ, hcolJ, hneJ⟩⟩ := hfree
  -- the slot set, its cardinality and its whiteness
  obtain ⟨k, cst, S, hkB, hkI, hkJ, hS, hwhite, hcardC, hcardN⟩ :=
    Submission.FreeSlack.slot n hn all_black hcard hrowB hcolB L D rowI colI rowJ colJ
      hmemI hrowI hcolI hmemJ hrowJ hcolJ hLmax hDmax hLD x hxB hneI hneJ
  -- the pair classification (and the coincidence case)
  have hclass :=
    Submission.FreeSlack.classify n hn all_black hcard hrowB hcolB L D rowI colI rowJ colJ
      hmemI hrowI hcolI hmemJ hrowJ hcolJ hLmax hDmax hLD x hxB hneI hneJ k cst
      ⟨hkB, hkI, hkJ⟩
  by_cases hco : ∃ w : Imo2025P6.Point n,
      (w.1 ≠ k ∧ ∃ q : Fin n, ((w.1.val < k.val ∧ q.val = w.1.val + 1) ∨
        (k.val < w.1.val ∧ q.val + 1 = w.1.val)) ∧ (q, w.2) ∈ all_black) ∧
      (w.1 ≠ k ∧ ∃ c : Fin n, (w.1, c) ∈ all_black ∧
        ((w.2.val + 1 = c.val ∧ c.val < cst.val) ∨
          (c.val + 1 = w.2.val ∧ cst.val < c.val)))
  · -- a coincidence: the slot set is separated and has exactly `2n - 3` cells
    have hsep : ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' →
        ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧
          min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val := by
      intro z hz z' hz' hne
      exact hclass.2 hco z z' ((hS z).1 hz) ((hS z').1 hz') hne
    refine ⟨S, hwhite, hsep, ?_⟩
    rw [hcardC hco]
    omega
  · -- no coincidence: `2n - 2` cells; delete the common conflict cell
    have hScard : S.card = 2 * n - 2 := hcardN hco
    obtain ⟨w, hw⟩ :=
      Submission.FreeSlack.star n hn all_black hcard hrowB hcolB L D rowI colI rowJ colJ
        hmemI hrowI hcolI hmemJ hrowJ hcolJ hLmax hDmax hLD x hxB hneI hneJ
        k cst ⟨hkB, hkI, hkJ⟩
    have hsepT : ∀ z ∈ S.erase w, ∀ z' ∈ S.erase w, z ≠ z' →
        ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧
          min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val := by
      intro z hz z' hz' hne
      have hzS : z ∈ S := (Finset.mem_erase.mp hz).2
      have hz'S : z' ∈ S := (Finset.mem_erase.mp hz').2
      have hzw : z ≠ w := (Finset.mem_erase.mp hz).1
      have hz'w : z' ≠ w := (Finset.mem_erase.mp hz').1
      by_contra hns
      rcases hw z z' ((hS z).1 hzS) ((hS z').1 hz'S) hne hns with h | h
      · exact hzw h
      · exact hz'w h
    have hcardT : 2 * n - 3 ≤ (S.erase w).card := by
      by_cases hwS : w ∈ S
      · rw [Finset.card_erase_of_mem hwS, hScard]
        omega
      · rw [Finset.erase_eq_of_notMem hwS, hScard]
        omega
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcardT
    refine ⟨T, ?_, ?_, ?_⟩
    · intro z hz
      exact hwhite z (Finset.mem_erase.mp (hTS hz)).2
    · intro z hz z' hz' hne
      exact hsepT z (hTS hz) z' (hTS hz') hne
    · rw [hTcard]
      omega
