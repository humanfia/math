import Mathlib
import ChallengeDeps
import Submission.Lib.TightStructure
import Submission.Obl.ColLt__vert_above_I
import Submission.Obl.ColLt__vert_above_J
set_option linter.unusedVariables false

/-!
# `Submission.ColLt.vert_above`

Glue: `tight_row_cover` says every row of a tight board is a row of the increasing chain or of
the decreasing chain; the two children prove Claim A in the two cases.
-/

theorem Submission.ColLt.vert_above : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ (rstar cstar : Fin n), (rstar, cstar) ∈ all_black → (∃ i : Fin L, row i = rstar ∧ col i = cstar) → (∃ j : Fin D, row2 j = rstar ∧ col2 j = cstar) → ∀ (s : Fin n), 1 ≤ s.val → s.val ≤ rstar.val → ∀ (c : Fin n), (s, c) ∈ all_black → ∃ (r : Fin n), r.val + 1 = s.val ∧ (r, c) ∈ S := by
  intro n inst h2 all_black hcard hrowB hcolB L D row col row2 col2
    hmem hrow hcol hmem2 hrow2 hcol2 hLmax hDmax hLD
    S hScard hSdisj hleft hright habove hbelow
    rstar cstar hstar hstarI hstarJ s hs1 hsr c hc
  rcases Submission.Lib.TightStructure.tight_row_cover (n := n) (B := all_black)
      (row := row) (col := col) (row2 := row2) (col2 := col2)
      hcard hrowB hrow hcol hmem hrow2 hcol2 hmem2 hLD s with hs | hs
  · exact @Submission.ColLt.vert_above_I n inst h2 all_black hcard hrowB hcolB L D row col
      row2 col2 hmem hrow hcol hmem2 hrow2 hcol2 hLmax hDmax hLD S hScard hSdisj
      hleft hright habove hbelow rstar cstar hstar hstarI hstarJ s hs1 hsr
      (Submission.Lib.TightStructure.mem_chainRows.mp hs) c hc
  · exact @Submission.ColLt.vert_above_J n inst h2 all_black hcard hrowB hcolB L D row col
      row2 col2 hmem hrow hcol hmem2 hrow2 hcol2 hLmax hDmax hLD S hScard hSdisj
      hleft hright habove hbelow rstar cstar hstar hstarI hstarJ s hs1 hsr
      (Submission.Lib.TightStructure.mem_chainRows.mp hs) c hc
