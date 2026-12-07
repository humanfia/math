import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Lib.FoolingStructure

set_option linter.unusedVariables false

/-!
# Infrastructure for `Submission.FoolingSlack3LD5.sep_cross`

The frozen statement is about a permutation board `B` of `n` cells (at most one per row and
per column), an increasing chain `I = (row i, col i)` of length `L`, a decreasing chain
`J = (row2 j, col2 j)` of length `D`, disjoint from `I`, and an admissible cut `(u, v)`:

* every `I`-cell is north-west of the cut iff its column is left of `v`
  (`(row i).val < u ↔ (col i).val < v`),
* every `J`-cell is north of the cut iff its column is right of `v`
  (`(row2 j).val < u ↔ v ≤ (col2 j).val`).

The star `S` consists of the flags of the chain cells pointing away from the cut together
with the corner cell `(u - 1, v - 1)`.

This file bundles the hypotheses into `Ctx` and proves the structural facts about the two
chains that the separation proof uses: the two chains are strictly monotone in the same
(resp. opposite) direction in rows and columns, so the row order of two cells of one chain
determines their column order.
-/

namespace Submission.Obl.FoolingSlack3LD5__sep_cross

open Imo2025P6

/-- The part of the hypotheses of the frozen statement `Submission.FoolingSlack3LD5.sep_cross`
that the separation proof uses.  (The maximality hypotheses of the chains, `L + D = n - 2`,
`L + D ≤ n - 1`, `5 ≤ L`, `5 ≤ D` and the rigidity hypothesis are not used.) -/
structure Ctx (n : ℕ) where
  /-- the black cells -/
  B : Finset (Point n)
  hcard : B.card = n
  hBrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q
  hBcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q
  /-- the increasing chain `I` -/
  L : ℕ
  D : ℕ
  row : Fin L → Fin n
  col : Fin L → Fin n
  row2 : Fin D → Fin n
  col2 : Fin D → Fin n
  hmem : ∀ i : Fin L, (row i, col i) ∈ B
  hrow : ∀ i j : Fin L, i < j → row i < row j
  hcol : ∀ i j : Fin L, i < j → col i < col j
  hmem2 : ∀ j : Fin D, (row2 j, col2 j) ∈ B
  hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j
  hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i
  /-- the two chains are disjoint -/
  hdisj : ∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)
  /-- the cut -/
  u : ℕ
  v : ℕ
  hcutI : ∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)
  hcutJ : ∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)

variable {n : ℕ}

namespace Ctx

variable (C : Ctx n)

/-! ### The two chains are strictly comparable -/

/-- Two cells of the increasing chain: the row order and the column order agree. -/
lemma col_lt_of_row_lt {i i' : Fin C.L} (h : (C.row i).val < (C.row i').val) :
    (C.col i).val < (C.col i').val := by
  have hij : i < i' := by
    rcases lt_trichotomy i i' with h' | h' | h'
    · exact h'
    · rw [h'] at h; exact absurd h (lt_irrefl _)
    · have h'' := C.hrow i' i h'
      omega
  exact Fin.lt_def.mp (C.hcol i i' hij)

/-- Two cells of the decreasing chain: the row order and the column order are opposite. -/
lemma col2_gt_of_row_lt {j j' : Fin C.D} (h : (C.row2 j).val < (C.row2 j').val) :
    (C.col2 j').val < (C.col2 j).val := by
  have hjj : j < j' := by
    rcases lt_trichotomy j j' with h' | h' | h'
    · exact h'
    · rw [h'] at h; exact absurd h (lt_irrefl _)
    · have h'' := C.hrow2 j' j h'
      omega
  exact Fin.lt_def.mp (C.hcol2 j j' hjj)

/-- For `I`-cells the column order also determines the row order. -/
lemma row_lt_of_col_lt {i i' : Fin C.L} (h : (C.col i).val < (C.col i').val) :
    (C.row i).val < (C.row i').val := by
  have hii : i < i' := by
    rcases lt_trichotomy i i' with h' | h' | h'
    · exact h'
    · rw [h'] at h; exact absurd h (lt_irrefl _)
    · have h'' := C.hcol i' i h'
      omega
  exact Fin.lt_def.mp (C.hrow i i' hii)

/-- For `J`-cells the column order also determines the row order (oppositely). -/
lemma row2_lt_of_col2_gt {j j' : Fin C.D} (h : (C.col2 j').val < (C.col2 j).val) :
    (C.row2 j).val < (C.row2 j').val := by
  have hjj : j < j' := by
    rcases lt_trichotomy j j' with h' | h' | h'
    · exact h'
    · rw [h'] at h; exact absurd h (lt_irrefl _)
    · have h'' := C.hcol2 j' j h'
      omega
  exact Fin.lt_def.mp (C.hrow2 j j' hjj)

/-- Two `I`-cells in the same column are the same cell. -/
lemma eq_of_col_eq {i i' : Fin C.L} (h : (C.col i).val = (C.col i').val) : i = i' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · have := C.col_lt_of_row_lt (i := i) (i' := i') (Fin.lt_def.mp (C.hrow i i' h'))
    omega
  · have := C.col_lt_of_row_lt (i := i') (i' := i) (Fin.lt_def.mp (C.hrow i' i h'))
    omega

/-- Two `J`-cells in the same column are the same cell. -/
lemma eq_of_col2_eq {j j' : Fin C.D} (h : (C.col2 j).val = (C.col2 j').val) : j = j' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · have := C.col2_gt_of_row_lt (j := j) (j' := j') (Fin.lt_def.mp (C.hrow2 j j' h'))
    omega
  · have := C.col2_gt_of_row_lt (j := j') (j' := j) (Fin.lt_def.mp (C.hrow2 j' j h'))
    omega

end Ctx

end Submission.Obl.FoolingSlack3LD5__sep_cross
