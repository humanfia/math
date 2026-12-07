import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Lib.FoolingStructure
import Submission.Obl.FoolingSlack3LD5__sep_cross.Basic

set_option linter.unusedVariables false

/-!
# `sep_cross`: separation of two star cells in different rows

The star `S` of the frozen statement consists of the flags of the chain cells pointing away
from the cut, together with the corner cell `(u - 1, v - 1)`.  This file proves that two cells
of the star in different rows have a black cell in their closed bounding box.

Every flag is adjacent to a black cell of one of the two chains (its *source*).  The
quadrant hypotheses of the cut place the flags:

* `I`-flags north-west of the cut above/left of their source, south-east below/right;
* `J`-flags north-east above/right, south-west below/left.

For two flags in different rows, the source of the upper cell is in the box unless the upper
flag points up (away from the box) or the columns are on the wrong side; then the source of
the lower cell works.  The few remaining configurations are excluded by the strict monotonicity
of the chains (rows and columns agree, resp. are opposite) or by the uniqueness of the black
cell in a row/column.  The corner cell is handled separately: the source of the other cell
always lies in the box.
-/

namespace Submission.Obl.FoolingSlack3LD5__sep_cross

open Imo2025P6
open Submission.Lib.Fooling

variable {n : ℕ}

/-- The flag predicate of the frozen statement: the eight ways a cell can be a neighbour of a
black cell of one of the two chains, pointing away from the cut.  (Value-level equalities,
which is what the arithmetic works with.) -/
def FlagPred (C : Ctx n) (z : Point n) : Prop :=
  (∃ i : Fin C.L, (C.row i).val < C.u ∧ z.1.val + 1 = (C.row i).val ∧
    z.2.val = (C.col i).val) ∨
  (∃ i : Fin C.L, (C.row i).val < C.u ∧ z.1.val = (C.row i).val ∧
    z.2.val + 1 = (C.col i).val) ∨
  (∃ i : Fin C.L, C.u ≤ (C.row i).val ∧ (C.row i).val + 1 = z.1.val ∧
    z.2.val = (C.col i).val) ∨
  (∃ i : Fin C.L, C.u ≤ (C.row i).val ∧ z.1.val = (C.row i).val ∧
    (C.col i).val + 1 = z.2.val) ∨
  (∃ j : Fin C.D, (C.row2 j).val < C.u ∧ z.1.val + 1 = (C.row2 j).val ∧
    z.2.val = (C.col2 j).val) ∨
  (∃ j : Fin C.D, (C.row2 j).val < C.u ∧ z.1.val = (C.row2 j).val ∧
    (C.col2 j).val + 1 = z.2.val) ∨
  (∃ j : Fin C.D, C.u ≤ (C.row2 j).val ∧ (C.row2 j).val + 1 = z.1.val ∧
    z.2.val = (C.col2 j).val) ∨
  (∃ j : Fin C.D, C.u ≤ (C.row2 j).val ∧ z.1.val = (C.row2 j).val ∧
    z.2.val + 1 = (C.col2 j).val)

/-- The star predicate: a flag of one of the chains, or the corner cell `(u - 1, v - 1)`. -/
def StarPred (C : Ctx n) (z : Point n) : Prop :=
  FlagPred C z ∨ (z.1.val + 1 = C.u ∧ z.2.val + 1 = C.v)

/-! ### The six box lemmas

Each says that the source `b` of one of the two flags lies in the closed bounding box of the
two cells, from the shape of the flag (the source is one step from the flag) and the side
condition on the columns.  All are pure linear arithmetic on the coordinates.
-/

/-- The source of an up-flag of the upper cell is always in the box. -/
lemma boxUp {z z' b : Point n} (h1 : z.1.val + 1 = b.1.val) (h2 : z.2.val = b.2.val)
    (hr : z.1.val < z'.1.val) : BetweenBox z z' b := by
  simp only [BetweenBox]; omega

/-- The source of a left-flag of the upper cell is in the box when `z` is left of `z'`. -/
lemma boxLeft {z z' b : Point n} (h1 : z.1.val = b.1.val) (h2 : z.2.val + 1 = b.2.val)
    (hr : z.1.val < z'.1.val) (hc : z.2.val < z'.2.val) : BetweenBox z z' b := by
  simp only [BetweenBox]; omega

/-- The source of a right-flag of the upper cell is in the box when `z` is right of `z'`. -/
lemma boxRightU {z z' b : Point n} (h1 : z.1.val = b.1.val) (h2 : b.2.val + 1 = z.2.val)
    (hr : z.1.val < z'.1.val) (hc : z'.2.val < z.2.val) : BetweenBox z z' b := by
  simp only [BetweenBox]; omega

/-- The source of a down-flag of the lower cell is always in the box. -/
lemma boxDown {z z' b : Point n} (h1 : b.1.val + 1 = z'.1.val) (h2 : z'.2.val = b.2.val)
    (hr : z.1.val < z'.1.val) : BetweenBox z z' b := by
  simp only [BetweenBox]; omega

/-- The source of a left-flag of the lower cell is in the box when `z'` is left of `z`. -/
lemma boxLeftL {z z' b : Point n} (h1 : z'.1.val = b.1.val) (h2 : z'.2.val + 1 = b.2.val)
    (hr : z.1.val < z'.1.val) (hc : z'.2.val < z.2.val) : BetweenBox z z' b := by
  simp only [BetweenBox]; omega

/-- The source of a right-flag of the lower cell is in the box when `z` is left of `z'`. -/
lemma boxRightL {z z' b : Point n} (h1 : z'.1.val = b.1.val) (h2 : b.2.val + 1 = z'.2.val)
    (hr : z.1.val < z'.1.val) (hc : z.2.val < z'.2.val) : BetweenBox z z' b := by
  simp only [BetweenBox]; omega

/-! ### Two flags in different rows -/

/-- **Two flags of the two chains in different rows are separated.** -/
theorem sep_of_flags (C : Ctx n) {z z' : Point n} (hz : FlagPred C z) (hz' : FlagPred C z')
    (hlt : z.1.val < z'.1.val) : ∃ b ∈ C.B, BetweenBox z z' b := by
  simp only [FlagPred] at hz hz'
  rcases hz with ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩ |
    ⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩
  · -- `z` is an up-flag of an `I`-cell (north-west): its source is always in the box
    rcases hz' with ⟨i', hi', h1', h2'⟩ | ⟨i', hi', h1', h2'⟩ | ⟨i', hi', h1', h2'⟩ |
      ⟨i', hi', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩ |
      ⟨j', hj', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩
    all_goals exact ⟨(C.row i, C.col i), C.hmem i, boxUp h1 h2 hlt⟩
  · -- `z` is a left-flag of an `I`-cell (north-west)
    have hcv : (C.col i).val < C.v := (C.hcutI i).mp hi
    rcases hz' with ⟨i', hi', h1', h2'⟩ | ⟨i', hi', h1', h2'⟩ | ⟨i', hi', h1', h2'⟩ |
      ⟨i', hi', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩ |
      ⟨j', hj', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩
    · -- `z'` up, `I`: the chains are ordered alike
      have hcmp : (C.col i).val < (C.col i').val := C.col_lt_of_row_lt (by omega)
      exact ⟨(C.row i, C.col i), C.hmem i, boxLeft h1 h2 hlt (by omega)⟩
    · -- `z'` left, `I`
      rcases lt_trichotomy z.2.val z'.2.val with hc | hc | hc
      · exact ⟨(C.row i, C.col i), C.hmem i, boxLeft h1 h2 hlt hc⟩
      · exfalso
        have heq : i = i' := C.eq_of_col_eq (by omega)
        rw [← heq] at h1'
        omega
      · exact ⟨(C.row i', C.col i'), C.hmem i', boxLeftL h1' h2' hlt hc⟩
    · -- `z'` down, `I`: its source is always in the box
      exact ⟨(C.row i', C.col i'), C.hmem i', boxDown h1' h2' hlt⟩
    · -- `z'` right, `I`: `z` is left of the cut, `z'` right of it
      exact ⟨(C.row i, C.col i), C.hmem i,
        boxLeft h1 h2 hlt (by
          have := (C.hcutI i').not.mp (by omega : ¬ (C.row i').val < C.u); omega)⟩
    · -- `z'` up, `J`: `z` is left of the cut, `z'` right of it
      exact ⟨(C.row i, C.col i), C.hmem i,
        boxLeft h1 h2 hlt (by have := (C.hcutJ j').mp hj'; omega)⟩
    · -- `z'` right, `J`
      exact ⟨(C.row i, C.col i), C.hmem i,
        boxLeft h1 h2 hlt (by have := (C.hcutJ j').mp hj'; omega)⟩
    · -- `z'` down, `J`: its source is always in the box
      exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j', boxDown h1' h2' hlt⟩
    · -- `z'` left, `J`
      rcases lt_trichotomy z.2.val z'.2.val with hc | hc | hc
      · exact ⟨(C.row i, C.col i), C.hmem i, boxLeft h1 h2 hlt hc⟩
      · exfalso
        have hbcol : (C.col i).val = (C.col2 j').val := by omega
        have hbc : ((C.row i, C.col i) : Point n) = (C.row2 j', C.col2 j') :=
          C.hBcol _ (C.hmem i) _ (C.hmem2 j') hbcol
        exact absurd hbc (C.hdisj i j')
      · exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j', boxLeftL h1' h2' hlt hc⟩
  · -- `z` is a down-flag of an `I`-cell (south-east): its source lies above it
    have hcv : C.v ≤ (C.col i).val := by
      have := (C.hcutI i).not.mp (by omega : ¬ (C.row i).val < C.u); omega
    rcases hz' with ⟨i', hi', h1', h2'⟩ | ⟨i', hi', h1', h2'⟩ | ⟨i', hi', h1', h2'⟩ |
      ⟨i', hi', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩ |
      ⟨j', hj', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩
    · exfalso; omega
    · exfalso; omega
    · exact ⟨(C.row i', C.col i'), C.hmem i', boxDown h1' h2' hlt⟩
    · rcases lt_trichotomy z.2.val z'.2.val with hc | hc | hc
      · exact ⟨(C.row i', C.col i'), C.hmem i', boxRightL h1' h2' hlt hc⟩
      · exfalso
        have hcmp : (C.col i).val < (C.col i').val := C.col_lt_of_row_lt (by omega)
        omega
      · exfalso
        have hcmp : (C.col i).val < (C.col i').val := C.col_lt_of_row_lt (by omega)
        omega
    · exfalso; omega
    · exfalso; omega
    · exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j', boxDown h1' h2' hlt⟩
    · have hcv' : (C.col2 j').val < C.v := by
        have := (C.hcutJ j').not.mp (by omega : ¬ (C.row2 j').val < C.u); omega
      exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j', boxLeftL h1' h2' hlt (by omega)⟩
  · -- `z` is a right-flag of an `I`-cell (south-east)
    have hcv : C.v ≤ (C.col i).val := by
      have := (C.hcutI i).not.mp (by omega : ¬ (C.row i).val < C.u); omega
    rcases hz' with ⟨i', hi', h1', h2'⟩ | ⟨i', hi', h1', h2'⟩ | ⟨i', hi', h1', h2'⟩ |
      ⟨i', hi', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩ |
      ⟨j', hj', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩
    · exfalso; omega
    · exfalso; omega
    · exact ⟨(C.row i', C.col i'), C.hmem i', boxDown h1' h2' hlt⟩
    · rcases lt_trichotomy z.2.val z'.2.val with hc | hc | hc
      · exact ⟨(C.row i', C.col i'), C.hmem i', boxRightL h1' h2' hlt hc⟩
      · exfalso
        have heq : i = i' := C.eq_of_col_eq (by omega)
        rw [← heq] at h1'
        omega
      · exact ⟨(C.row i, C.col i), C.hmem i, boxRightU h1 h2 hlt hc⟩
    · exfalso; omega
    · exfalso; omega
    · exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j', boxDown h1' h2' hlt⟩
    · have hcv' : (C.col2 j').val < C.v := by
        have := (C.hcutJ j').not.mp (by omega : ¬ (C.row2 j').val < C.u); omega
      exact ⟨(C.row i, C.col i), C.hmem i, boxRightU h1 h2 hlt (by omega)⟩
  · -- `z` is an up-flag of a `J`-cell (north-east): its source is always in the box
    rcases hz' with ⟨i', hi', h1', h2'⟩ | ⟨i', hi', h1', h2'⟩ | ⟨i', hi', h1', h2'⟩ |
      ⟨i', hi', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩ |
      ⟨j', hj', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩
    all_goals exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, boxUp h1 h2 hlt⟩
  · -- `z` is a right-flag of a `J`-cell (north-east)
    have hcv : C.v ≤ (C.col2 j).val := (C.hcutJ j).mp hj
    rcases hz' with ⟨i', hi', h1', h2'⟩ | ⟨i', hi', h1', h2'⟩ | ⟨i', hi', h1', h2'⟩ |
      ⟨i', hi', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩ |
      ⟨j', hj', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩
    · -- `z'` up, `I`: `z'` is left of the cut
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, boxRightU h1 h2 hlt (by
        have := (C.hcutI i').mp hi'; omega)⟩
    · -- `z'` left, `I`
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, boxRightU h1 h2 hlt (by
        have := (C.hcutI i').mp hi'; omega)⟩
    · exact ⟨(C.row i', C.col i'), C.hmem i', boxDown h1' h2' hlt⟩
    · rcases lt_trichotomy z.2.val z'.2.val with hc | hc | hc
      · exact ⟨(C.row i', C.col i'), C.hmem i', boxRightL h1' h2' hlt hc⟩
      · exfalso
        have hbcol : (C.col2 j).val = (C.col i').val := by omega
        have hbc : ((C.row2 j, C.col2 j) : Point n) = (C.row i', C.col i') :=
          C.hBcol _ (C.hmem2 j) _ (C.hmem i') hbcol
        exact absurd hbc.symm (C.hdisj i' j)
      · exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, boxRightU h1 h2 hlt hc⟩
    · -- `z'` up, `J`
      rcases lt_trichotomy z.2.val z'.2.val with hc | hc | hc
      · exfalso
        have hcmp : (C.col2 j').val < (C.col2 j).val :=
          C.col2_gt_of_row_lt (by omega : (C.row2 j).val < (C.row2 j').val)
        omega
      · exfalso
        have hcmp : (C.col2 j').val < (C.col2 j).val :=
          C.col2_gt_of_row_lt (by omega : (C.row2 j).val < (C.row2 j').val)
        omega
      · exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, boxRightU h1 h2 hlt hc⟩
    · -- `z'` right, `J`
      rcases lt_trichotomy z.2.val z'.2.val with hc | hc | hc
      · exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j', boxRightL h1' h2' hlt hc⟩
      · exfalso
        have heq : j = j' := C.eq_of_col2_eq (by omega)
        rw [← heq] at h1'
        omega
      · exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, boxRightU h1 h2 hlt hc⟩
    · exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j', boxDown h1' h2' hlt⟩
    · -- `z'` left, `J`
      have hcv' : (C.col2 j').val < C.v := by
        have := (C.hcutJ j').not.mp (by omega : ¬ (C.row2 j').val < C.u); omega
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, boxRightU h1 h2 hlt (by omega)⟩
  · -- `z` is a down-flag of a `J`-cell (south-west): its source lies above it
    have hcv : (C.col2 j).val < C.v := by
      have := (C.hcutJ j).not.mp (by omega : ¬ (C.row2 j).val < C.u); omega
    rcases hz' with ⟨i', hi', h1', h2'⟩ | ⟨i', hi', h1', h2'⟩ | ⟨i', hi', h1', h2'⟩ |
      ⟨i', hi', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩ |
      ⟨j', hj', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩
    · exfalso; omega
    · exfalso; omega
    · exact ⟨(C.row i', C.col i'), C.hmem i', boxDown h1' h2' hlt⟩
    · exact ⟨(C.row i', C.col i'), C.hmem i', boxRightL h1' h2' hlt (by
        have := (C.hcutI i').not.mp (by omega : ¬ (C.row i').val < C.u); omega)⟩
    · exfalso; omega
    · exfalso; omega
    · exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j', boxDown h1' h2' hlt⟩
    · have hcmp : (C.col2 j').val < (C.col2 j).val :=
        C.col2_gt_of_row_lt (by omega : (C.row2 j).val < (C.row2 j').val)
      exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j', boxLeftL h1' h2' hlt (by omega)⟩
  · -- `z` is a left-flag of a `J`-cell (south-west)
    have hcv : (C.col2 j).val < C.v := by
      have := (C.hcutJ j).not.mp (by omega : ¬ (C.row2 j).val < C.u); omega
    rcases hz' with ⟨i', hi', h1', h2'⟩ | ⟨i', hi', h1', h2'⟩ | ⟨i', hi', h1', h2'⟩ |
      ⟨i', hi', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩ |
      ⟨j', hj', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩
    · exfalso; omega
    · exfalso; omega
    · exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, boxLeft h1 h2 hlt (by
        have := (C.hcutI i').not.mp (by omega : ¬ (C.row i').val < C.u); omega)⟩
    · exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, boxLeft h1 h2 hlt (by
        have := (C.hcutI i').not.mp (by omega : ¬ (C.row i').val < C.u); omega)⟩
    · exfalso; omega
    · exfalso; omega
    · exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j', boxDown h1' h2' hlt⟩
    · rcases lt_trichotomy z.2.val z'.2.val with hc | hc | hc
      · exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, boxLeft h1 h2 hlt hc⟩
      · exfalso
        have heq : j = j' := C.eq_of_col2_eq (by omega)
        rw [← heq] at h1'
        omega
      · exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j', boxLeftL h1' h2' hlt hc⟩

/-! ### The corner cell -/

/-- **The corner cell and any flag in a different row are separated.** -/
theorem sep_of_corner (C : Ctx n) {z z' : Point n}
    (hz : z.1.val + 1 = C.u ∧ z.2.val + 1 = C.v) (hz' : FlagPred C z')
    (hlt : z.1.val < z'.1.val) : ∃ b ∈ C.B, BetweenBox z z' b := by
  obtain ⟨hcu, hcvv⟩ := hz
  simp only [FlagPred] at hz'
  rcases hz' with ⟨i', hi', h1', h2'⟩ | ⟨i', hi', h1', h2'⟩ | ⟨i', hi', h1', h2'⟩ |
    ⟨i', hi', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩ |
    ⟨j', hj', h1', h2'⟩ | ⟨j', hj', h1', h2'⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨(C.row i', C.col i'), C.hmem i', boxDown h1' h2' hlt⟩
  · exact ⟨(C.row i', C.col i'), C.hmem i', boxRightL h1' h2' hlt (by
      have := (C.hcutI i').not.mp (by omega : ¬ (C.row i').val < C.u); omega)⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j', boxDown h1' h2' hlt⟩
  · exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j', boxLeftL h1' h2' hlt (by
      have := (C.hcutJ j').not.mp (by omega : ¬ (C.row2 j').val < C.u); omega)⟩

/-- **A flag and the corner cell in a different row are separated.** -/
theorem sep_of_corner' (C : Ctx n) {z z' : Point n} (hz : FlagPred C z)
    (hz' : z'.1.val + 1 = C.u ∧ z'.2.val + 1 = C.v)
    (hlt : z.1.val < z'.1.val) : ∃ b ∈ C.B, BetweenBox z z' b := by
  obtain ⟨hcu, hcvv⟩ := hz'
  simp only [FlagPred] at hz
  rcases hz with ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩ |
    ⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩
  · exact ⟨(C.row i, C.col i), C.hmem i, boxUp h1 h2 hlt⟩
  · exact ⟨(C.row i, C.col i), C.hmem i,
      boxLeft h1 h2 hlt (by have := (C.hcutI i).mp hi; omega)⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, boxUp h1 h2 hlt⟩
  · exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, boxRightU h1 h2 hlt (by
      have := (C.hcutJ j).mp hj; omega)⟩
  · exfalso; omega
  · exact ⟨(C.row2 j, C.col2 j), C.hmem2 j,
      boxLeft h1 h2 hlt (by
        have := (C.hcutJ j).not.mp (by omega : ¬ (C.row2 j).val < C.u); omega)⟩

/-- **Any two cells of the star in different rows are separated.** -/
theorem sep_of_star (C : Ctx n) {z z' : Point n} (hz : StarPred C z) (hz' : StarPred C z')
    (hlt : z.1.val < z'.1.val) : ∃ b ∈ C.B, BetweenBox z z' b := by
  rcases hz with hzf | hzc
  · rcases hz' with hzf' | hzc'
    · exact sep_of_flags C hzf hzf' hlt
    · exact sep_of_corner' C hzf hzc' hlt
  · rcases hz' with hzf' | hzc'
    · exact sep_of_corner C hzc hzf' hlt
    · exfalso; omega

end Submission.Obl.FoolingSlack3LD5__sep_cross
