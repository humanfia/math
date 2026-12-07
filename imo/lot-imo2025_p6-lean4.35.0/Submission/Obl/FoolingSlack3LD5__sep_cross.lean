import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Lib.FoolingStructure
import Submission.Obl.FoolingSlack3LD5__sep_cross.Basic
import Submission.Obl.FoolingSlack3LD5__sep_cross.Sep

set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlack3LD5.sep_cross`

For any admissible cut `(u, v)` of the rigid `L = D = 5` board, two distinct cells of the star
`S` that lie in different rows are separated: some black cell lies in their closed bounding box.

The proof is in `Submission.Obl.FoolingSlack3LD5__sep_cross.Sep`: the star predicate says that
each cell of `S` is a neighbour of a black cell of the increasing chain `I` or the decreasing
chain `J` (or the corner cell `(u - 1, v - 1)`), and the quadrant structure of the cut shows
that for two cells of `S` in different rows one of those black cells lies in the closed
bounding box.

This file only unpacks the frozen hypotheses into the bundled context `Ctx` and applies
`sep_of_star`.
-/

theorem Submission.FoolingSlack3LD5.sep_cross : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D = n - 2 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → (∀ (row' : Fin L → Fin n) (col' : Fin L → Fin n) (row2' : Fin D → Fin n) (col2' : Fin D → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → (∀ i : Fin D, (row2' i, col2' i) ∈ all_black) → (∀ i j : Fin D, i < j → row2' i < row2' j) → (∀ i j : Fin D, i < j → col2' j < col2' i) → (∀ (i : Fin L) (j : Fin D), (row' i, col' i) ≠ (row2' j, col2' j))) → 5 ≤ L → 5 ≤ D → ∀ (u v : ℕ), 1 ≤ u → u ≤ n → 1 ≤ v → v ≤ n → (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → ∀ S : Finset (Imo2025P6.Point n), (∀ z : Imo2025P6.Point n, z ∈ S ↔ ((∃ i : Fin L, (row i).val < u ∧ z.1.val + 1 = (row i).val ∧ z.2 = col i) ∨ (∃ i : Fin L, (row i).val < u ∧ z.1 = row i ∧ z.2.val + 1 = (col i).val) ∨ (∃ i : Fin L, u ≤ (row i).val ∧ (row i).val + 1 = z.1.val ∧ z.2 = col i) ∨ (∃ i : Fin L, u ≤ (row i).val ∧ z.1 = row i ∧ (col i).val + 1 = z.2.val) ∨ (∃ j : Fin D, (row2 j).val < u ∧ z.1.val + 1 = (row2 j).val ∧ z.2 = col2 j) ∨ (∃ j : Fin D, (row2 j).val < u ∧ z.1 = row2 j ∧ (col2 j).val + 1 = z.2.val) ∨ (∃ j : Fin D, u ≤ (row2 j).val ∧ (row2 j).val + 1 = z.1.val ∧ z.2 = col2 j) ∨ (∃ j : Fin D, u ≤ (row2 j).val ∧ z.1 = row2 j ∧ z.2.val + 1 = (col2 j).val) ∨ (z.1.val + 1 = u ∧ z.2.val + 1 = v))) → ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1.val ≠ z'.1.val → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val
:= by
  intro n hnz hn all_black hcard hBrow hBcol L D row col row2 col2 hmem hrow hcol hmem2 hrow2
    hcol2 hLmax hDmax hLDle hLDeq hdisj hrigid h5L h5D u v hu1 hun hv1 hvn hcutI hcutJ S hS
  intro z hz z' hz' hzne hrowne
  let C : Submission.Obl.FoolingSlack3LD5__sep_cross.Ctx n :=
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
      hdisj := hdisj
      u := u
      v := v
      hcutI := hcutI
      hcutJ := hcutJ }
  have hSp : ∀ w : Imo2025P6.Point n,
      w ∈ S ↔ Submission.Obl.FoolingSlack3LD5__sep_cross.StarPred C w := by
    intro w
    rw [hS w]
    dsimp only [C]
    simp only [Submission.Obl.FoolingSlack3LD5__sep_cross.StarPred,
      Submission.Obl.FoolingSlack3LD5__sep_cross.FlagPred, Fin.ext_iff, or_assoc]
  rcases lt_or_gt_of_ne hrowne with hlt | hgt
  · exact Submission.Obl.FoolingSlack3LD5__sep_cross.sep_of_star C
      ((hSp z).mp hz) ((hSp z').mp hz') hlt
  · obtain ⟨b, hb, hbox⟩ := Submission.Obl.FoolingSlack3LD5__sep_cross.sep_of_star C
      ((hSp z').mp hz') ((hSp z).mp hz) hgt
    exact ⟨b, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩
