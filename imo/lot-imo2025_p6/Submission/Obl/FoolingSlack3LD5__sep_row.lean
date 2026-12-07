import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlack3LD5__sep_row.Sep
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlack3LD5.sep_row`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlack3LD5__sep_row`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlack3LD5__sep_row/`
belong to this obligation.
-/

theorem Submission.FoolingSlack3LD5.sep_row : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D = n - 2 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → (∀ (row' : Fin L → Fin n) (col' : Fin L → Fin n) (row2' : Fin D → Fin n) (col2' : Fin D → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → (∀ i : Fin D, (row2' i, col2' i) ∈ all_black) → (∀ i j : Fin D, i < j → row2' i < row2' j) → (∀ i j : Fin D, i < j → col2' j < col2' i) → (∀ (i : Fin L) (j : Fin D), (row' i, col' i) ≠ (row2' j, col2' j))) → 5 ≤ L → 5 ≤ D → ∀ (u v : ℕ), 1 ≤ u → u ≤ n → 1 ≤ v → v ≤ n → (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → ∀ S : Finset (Imo2025P6.Point n), (∀ z : Imo2025P6.Point n, z ∈ S ↔ ((∃ i : Fin L, (row i).val < u ∧ z.1.val + 1 = (row i).val ∧ z.2 = col i) ∨ (∃ i : Fin L, (row i).val < u ∧ z.1 = row i ∧ z.2.val + 1 = (col i).val) ∨ (∃ i : Fin L, u ≤ (row i).val ∧ (row i).val + 1 = z.1.val ∧ z.2 = col i) ∨ (∃ i : Fin L, u ≤ (row i).val ∧ z.1 = row i ∧ (col i).val + 1 = z.2.val) ∨ (∃ j : Fin D, (row2 j).val < u ∧ z.1.val + 1 = (row2 j).val ∧ z.2 = col2 j) ∨ (∃ j : Fin D, (row2 j).val < u ∧ z.1 = row2 j ∧ (col2 j).val + 1 = z.2.val) ∨ (∃ j : Fin D, u ≤ (row2 j).val ∧ (row2 j).val + 1 = z.1.val ∧ z.2 = col2 j) ∨ (∃ j : Fin D, u ≤ (row2 j).val ∧ z.1 = row2 j ∧ z.2.val + 1 = (col2 j).val) ∨ (z.1.val + 1 = u ∧ z.2.val + 1 = v))) → ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1.val = z'.1.val → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val := by
  intro n hn h2n all_black hcard hBrow hBcol L D row col row2 col2 hmem hrow hcol hmem2 hrow2
    hcol2 hLmax hDmax hLDle hLD hdisj hrigid h5L h5D u v hu1 hun hv1 hvn hcut hcut2 S hS z hz z'
    hz' hne hroweq
  let C : Submission.Obl.FoolingSlack3LD5__sep_row.Ctx n :=
    { B := all_black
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
      hBrow := hBrow
      hdisj := hdisj
      u := u
      v := v
      hcut := hcut
      hcut2 := hcut2 }
  have hzP : Submission.Obl.FoolingSlack3LD5__sep_row.FlagVal C z :=
    (Submission.Obl.FoolingSlack3LD5__sep_row.flagP_iff_flagVal C z).mp ((hS z).mp hz)
  have hz'P : Submission.Obl.FoolingSlack3LD5__sep_row.FlagVal C z' :=
    (Submission.Obl.FoolingSlack3LD5__sep_row.flagP_iff_flagVal C z').mp ((hS z').mp hz')
  exact Submission.Obl.FoolingSlack3LD5__sep_row.sep hzP hz'P hne hroweq
