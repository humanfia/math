import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingStructure
import Submission.Obl.FoolingSlackLD5__sep_cross.Basic
import Submission.Obl.FoolingSlackLD5__sep_cross.Sep

set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackLD5.sep_cross`

Given the quadrant structure, any two distinct cells of the inward-flag set `S` in different rows
have a black cell in their closed bounding box.

The proof is in `Submission.Obl.FoolingSlackLD5__sep_cross.Sep`: the flag predicate of `S` says
that each cell of `S` is a neighbour of a black cell of the increasing chain `I` or the
decreasing chain `J`; the four cross inequalities of the quadrant structure (`PROOF.md` §1)
show that for two cells of `S` in different rows one of those two source black cells lies in
the closed bounding box.

This file only unpacks the frozen hypotheses into the bundled context `SepCtx` and applies
`SepCtx.sep_of_lt`.
-/

theorem Submission.FoolingSlackLD5.sep_cross : ∀ (n : ℕ), 9 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → 5 ≤ L ∧ 5 ≤ D → ∀ (k m u v : ℕ), u = k + m ∧ v = k + (D - m) ∧ 1 ≤ u ∧ u ≤ n ∧ 1 ≤ v ∧ v ≤ n ∧ (∀ i : Fin L, (i.val < k ↔ (row i).val + (col i).val < D + 2 * i.val)) ∧ (∀ j : Fin D, (j.val < m ↔ (row2 j).val + D - 1 < (col2 j).val + 2 * j.val)) ∧ (∀ i : Fin L, (i.val < k ↔ (row i).val < u ∧ (col i).val < v)) ∧ (∀ j : Fin D, (j.val < m ↔ (row2 j).val < u ∧ v ≤ (col2 j).val)) → ∀ S : Finset (Imo2025P6.Point n), (∀ z : Imo2025P6.Point n, z ∈ S ↔ ((∃ i : Fin L, i.val < k ∧ z.1.val + 1 = (row i).val ∧ z.2 = col i) ∨ (∃ i : Fin L, i.val < k ∧ z.1 = row i ∧ z.2.val + 1 = (col i).val) ∨ (∃ i : Fin L, k ≤ i.val ∧ (row i).val + 1 = z.1.val ∧ z.2 = col i) ∨ (∃ i : Fin L, k ≤ i.val ∧ z.1 = row i ∧ (col i).val + 1 = z.2.val) ∨ (∃ j : Fin D, j.val < m ∧ z.1.val + 1 = (row2 j).val ∧ z.2 = col2 j) ∨ (∃ j : Fin D, j.val < m ∧ z.1 = row2 j ∧ (col2 j).val + 1 = z.2.val) ∨ (∃ j : Fin D, m ≤ j.val ∧ (row2 j).val + 1 = z.1.val ∧ z.2 = col2 j) ∨ (∃ j : Fin D, m ≤ j.val ∧ z.1 = row2 j ∧ z.2.val + 1 = (col2 j).val))) → ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1.val ≠ z'.1.val → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val := by
  intro n hn all_black hcard hBrow hBcol L D row col row2 col2 hmem hrow hcol hmem2 hrow2
    hcol2 hLmax hDmax hLD hcover h5 k m u v hquad S hS
  rcases hquad with ⟨hu, hv, hu1, hun, hv1, hvn, hk1, hm1, hk2, hm2⟩
  intro z hz z' hz' hzne hrowne
  classical
  let C : Submission.Obl.FoolingSlackLD5__sep_cross.SepCtx n :=
    { B := all_black
      hcard := hcard
      hBrow := hBrow
      hBcol := hBcol
      L := L
      D := D
      row := row
      col := col
      row2 := row2
      col2 := col2
      hmem := hmem
      hrow := hrow
      hcol := hcol
      hmem2 := hmem2
      hrow2 := hrow2
      hcol2 := hcol2
      hLD := hLD
      hcover := hcover
      k := k
      m := m
      hk1 := hk1
      hm1 := hm1 }
  have hS' : ∀ z : Imo2025P6.Point n, z ∈ S ↔
      Submission.Obl.FoolingSlackLD5__sep_cross.FlagPred C z := hS
  rcases lt_or_gt_of_ne hrowne with hlt | hgt
  · obtain ⟨b, hb, hbox⟩ :=
      Submission.Obl.FoolingSlackLD5__sep_cross.SepCtx.sep_of_lt C S hS' hz hz' hlt
    exact ⟨b, hb, hbox⟩
  · obtain ⟨b, hb, hbox⟩ :=
      Submission.Obl.FoolingSlackLD5__sep_cross.SepCtx.sep_of_lt C S hS' hz' hz hgt
    exact ⟨b, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩
