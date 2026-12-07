import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlack3RigidL4__cut.Setup
import Submission.Obl.FoolingSlack3RigidL4__cut.Cut
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlack3RigidL4.cut`

The cut of the rigid slack-3 `L = 4` case, proved by compressing the two free cells out and
applying the public `CutData` machinery of the accepted slack-1 `L = 4` development.
-/

theorem Submission.FoolingSlack3RigidL4.cut : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D = n - 2 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → (∀ (row' : Fin L → Fin n) (col' : Fin L → Fin n) (row2' : Fin D → Fin n) (col2' : Fin D → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → (∀ i : Fin D, (row2' i, col2' i) ∈ all_black) → (∀ i j : Fin D, i < j → row2' i < row2' j) → (∀ i j : Fin D, i < j → col2' j < col2' i) → (∀ (i : Fin L) (j : Fin D), (row' i, col' i) ≠ (row2' j, col2' j))) → L = 4 → ∃ u v : ℕ, 1 ≤ u ∧ u ≤ n - 1 ∧ 1 ≤ v ∧ v ≤ n - 1 ∧ (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) ∧ (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) ∧ (∀ r c : Fin n, r.val + 1 = u → c.val + 1 = v → (r, c) ∉ all_black) := by
  intro n _ hn all_black hcard hrow hcol L D row col row2 col2
    hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hsumLe hsum hdisj hrig hL4
  let c : Submission.Obl.FoolingSlack3RigidL4__cut.Ctx n :=
    { hn := hn
      black := all_black
      hcard := hcard
      hrow := hrow
      hcol := hcol
      L := L
      D := D
      row := row
      col := col
      row2 := row2
      col2 := col2
      hI := hI
      hIrow := hIrow
      hIcol := hIcol
      hJ := hJ
      hJrow := hJrow
      hJcol := hJcol
      hLmax := hLmax
      hDmax := hDmax
      hsum := hsum
      hdisj := hdisj
      hrig := hrig
      hL4 := hL4 }
  exact c.exists_cut
