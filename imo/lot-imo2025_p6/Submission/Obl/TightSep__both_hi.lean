import Mathlib
import ChallengeDeps
import Submission.Obl.BothHi__col_lt
import Submission.Obl.BothHi__col_gt
set_option linter.unusedVariables false

/-!
# `Submission.TightSep.both_hi`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.TightSep__both_hi`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/TightSep__both_hi/`
belong to this obligation.
-/

theorem Submission.TightSep.both_hi : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1.val < z'.1.val → z.2.val ≠ z'.2.val → ∀ brow : Imo2025P6.Point n, brow ∈ all_black → brow.1 = z.1 → ∀ brow2 : Imo2025P6.Point n, brow2 ∈ all_black → brow2.1 = z'.1 → max z.2.val z'.2.val < brow.2.val → max z.2.val z'.2.val < brow2.2.val → ((∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z.2 ∧ z.1.val ≤ b.1.val ∧ b.1.val ≤ z'.1.val) ∨ (∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z'.2 ∧ z.1.val ≤ b.1.val ∧ b.1.val ≤ z'.1.val)) := by
  intro n inst hn all_black hcard hrowinj hcolinj L D row col row2 col2
    hmem hrowmono hcolmono hmem2 hrow2mono hcol2mono hLmax hDmax hLD
    S hScard hSwhite deg1 deg2 deg3 deg4
    z hzS z' hz'S hne hlt hc brow hbrow hbrow1 brow2 hbrow2 hbrow2_1 hmax1 hmax2
  rcases lt_or_gt_of_ne hc with hclt | hcgt
  · obtain ⟨r1, hr1mem, hr1val⟩ :=
      Submission.BothHi.col_lt n hn all_black hcard hrowinj hcolinj L D row col row2 col2
        hmem hrowmono hcolmono hmem2 hrow2mono hcol2mono hLmax hDmax hLD
        S hScard hSwhite deg1 deg2 deg3 deg4
        z hzS z' hz'S hne hlt hc brow hbrow hbrow1 brow2 hbrow2 hbrow2_1 hmax1 hmax2 hclt
    refine Or.inl ⟨(r1, z.2), hr1mem, rfl, ?_, ?_⟩
    · have h1 : z.1.val ≤ r1.val := by omega
      exact h1
    · have h2 : r1.val ≤ z'.1.val := by omega
      exact h2
  · obtain ⟨r1, hr1mem, hr1val⟩ :=
      Submission.BothHi.col_gt n hn all_black hcard hrowinj hcolinj L D row col row2 col2
        hmem hrowmono hcolmono hmem2 hrow2mono hcol2mono hLmax hDmax hLD
        S hScard hSwhite deg1 deg2 deg3 deg4
        z hzS z' hz'S hne hlt hc brow hbrow hbrow1 brow2 hbrow2 hbrow2_1 hmax1 hmax2 hcgt
    refine Or.inr ⟨(r1, z'.2), hr1mem, rfl, ?_, ?_⟩
    · have h1 : z.1.val ≤ r1.val := by omega
      exact h1
    · have h2 : r1.val ≤ z'.1.val := by omega
      exact h2
