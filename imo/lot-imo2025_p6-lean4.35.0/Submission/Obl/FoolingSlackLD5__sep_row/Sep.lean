import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Obl.FoolingSlackLD5__sep_cross

set_option linter.unusedVariables false

/-!
# Same-row separation of the inward flag set

`Submission.FoolingSlackLD5.sep_row` says that two distinct cells `z`, `z'` of the inward flag
set `S` that lie in the same row have a black cell in their closed bounding box.  For a
same-row pair the bounding box is the horizontal segment of that row, and the only black cell
that can serve is the black cell of that row (every row carries exactly one black cell).

The flag predicate is the eight-disjunct predicate of the frozen statement: every cell of `S`
is a neighbour of a black cell of the increasing chain `I` (`d1`-`d4`) or of the decreasing
chain `J` (`d5`-`d8`), pointing away from the centre (see
`Submission.Obl.FoolingSlackLD5__sep_cross`).

The proof is a case analysis over the two disjuncts, as in `sep_cross`'s `sep_of_lt`, with the
extra hypothesis that the two rows coincide.  In every non-contradictory case exactly one of the
two cells is a *horizontal* flag (its row is the row of its source black cell) and that source
black cell lies between the two columns: the other flag is vertically above or below it, and
either the two sources are cells of the same chain whose order fixes the columns, or the cross
inequalities of the quadrant structure place the columns on the correct sides.  The remaining
cases are contradictory: the two sources would be two cells of one chain in the wrong order, or
an `I`-cell and a `J`-cell in the same row (the two chains partition the rows), or one of the
four cross inequalities (`cross_row`, `cross_row'`, `cross_col`, `cross_col'`) would fail.
-/

namespace Submission.Obl.FoolingSlackLD5__sep_row

open Imo2025P6

variable {n : ℕ}

/-- **Two flags in the same row are separated.**  If `z` and `z'` are two distinct cells of the
inward flag set `S` with `z.1 = z'.1`, then the black cell in that row lies between their two
columns, hence in their closed bounding box. -/
theorem sep_of_row_eq (C : Submission.Obl.FoolingSlackLD5__sep_cross.SepCtx n)
    (S : Finset (Point n))
    (hS : ∀ z : Point n, z ∈ S ↔ Submission.Obl.FoolingSlackLD5__sep_cross.FlagPred C z)
    {z z' : Point n} (hz : z ∈ S) (hz' : z' ∈ S) (hne : z ≠ z')
    (hrow : z.1.val = z'.1.val) :
    ∃ b ∈ C.B, Submission.Lib.Fooling.BetweenBox z z' b := by
  have hzP : Submission.Obl.FoolingSlackLD5__sep_cross.FlagPredV C z :=
    (Submission.Obl.FoolingSlackLD5__sep_cross.flagPred_iff_flagPredV C z).mp ((hS z).mp hz)
  have hz'P : Submission.Obl.FoolingSlackLD5__sep_cross.FlagPredV C z' :=
    (Submission.Obl.FoolingSlackLD5__sep_cross.flagPred_iff_flagPredV C z').mp ((hS z').mp hz')
  simp only [Submission.Obl.FoolingSlackLD5__sep_cross.FlagPredV] at hzP hz'P
  rcases hzP with
    ⟨i, hik, h1, h2⟩ | ⟨i, hik, h1, h2⟩ | ⟨i, hki, h1, h2⟩ | ⟨i, hki, h1, h2⟩ |
    ⟨j, hjm, h1, h2⟩ | ⟨j, hjm, h1, h2⟩ | ⟨j, hmj, h1, h2⟩ | ⟨j, hmj, h1, h2⟩
  · -- z = d1 : `z` sits above the `NW` `I`-cell `x i`
    rcases hz'P with
      ⟨i', hik', h1', h2'⟩ | ⟨i', hik', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ |
      ⟨j', hjm', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩
    · -- (d1, d1) : `z = z'`
      exfalso
      have hii : i = i' := C.row_injective (Fin.ext (by omega))
      have hz2 : z.2 = z'.2 := by rw [h2, h2', hii]
      exact hne (Prod.ext (Fin.ext hrow) hz2)
    · -- (d1, d2) : the source `x i'` of `z'` is in the box
      have hi' : i'.val < i.val := (C.row_val_lt_iff i' i).mp (by omega)
      have hp : (C.col i').val < (C.col i).val := (C.col_val_lt_iff i' i).mpr hi'
      exact ⟨(C.row i', C.col i'), C.hmem i', by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (d1, d3) : `i' < i` against `i < k ≤ i'`
      exfalso
      have hi' : i'.val < i.val := (C.row_val_lt_iff i' i).mp (by omega)
      omega
    · -- (d1, d4) : `i' < i` against `i < k ≤ i'`
      exfalso
      have hi' : i'.val < i.val := (C.row_val_lt_iff i' i).mp (by omega)
      omega
    · -- (d1, d5) : an `I`-row and a `J`-row coincide
      exfalso
      exact C.row_I_ne_J i j' (Fin.ext (by omega))
    · -- (d1, d6) : the source `y j'` of `z'` is in the box
      have hp : (C.col i).val < (C.col2 j').val :=
        C.cross_col' (i := i) (j := j') hik hjm'
      exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j', by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (d1, d7) : cross (ii)
      exfalso
      have hb : (C.row i).val < (C.row2 j').val :=
        C.cross_row' (i := i) (j := j') hik hmj'
      omega
    · -- (d1, d8) : cross (ii)
      exfalso
      have hb : (C.row i).val < (C.row2 j').val :=
        C.cross_row' (i := i) (j := j') hik hmj'
      omega
  · -- z = d2 : `z` sits left of the `NW` `I`-cell `x i`
    rcases hz'P with
      ⟨i', hik', h1', h2'⟩ | ⟨i', hik', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ |
      ⟨j', hjm', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩
    · -- (d2, d1) : the source `x i` of `z` is in the box
      have hi : i.val < i'.val := (C.row_val_lt_iff i i').mp (by omega)
      have hp : (C.col i).val < (C.col i').val := (C.col_val_lt_iff i i').mpr hi
      exact ⟨(C.row i, C.col i), C.hmem i, by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (d2, d2) : `z = z'`
      exfalso
      have hii : i = i' := C.row_injective (Fin.ext (by omega))
      subst hii
      exact hne (Prod.ext (Fin.ext hrow) (Fin.ext (by omega)))
    · -- (d2, d3) : `i' < i` against `i < k ≤ i'`
      exfalso
      have hi' : i'.val < i.val := (C.row_val_lt_iff i' i).mp (by omega)
      omega
    · -- (d2, d4) : `i = i'` against `i < k ≤ i'`
      exfalso
      have hii : i = i' := C.row_injective (Fin.ext (by omega))
      subst hii
      omega
    · -- (d2, d5) : the source `x i` of `z` is in the box
      have hp : (C.col i).val < (C.col2 j').val :=
        C.cross_col' (i := i) (j := j') hik hjm'
      exact ⟨(C.row i, C.col i), C.hmem i, by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (d2, d6) : an `I`-row and a `J`-row coincide
      exfalso
      exact C.row_I_ne_J i j' (Fin.ext (by omega))
    · -- (d2, d7) : cross (ii)
      exfalso
      have hb : (C.row i).val < (C.row2 j').val :=
        C.cross_row' (i := i) (j := j') hik hmj'
      omega
    · -- (d2, d8) : an `I`-row and a `J`-row coincide
      exfalso
      exact C.row_I_ne_J i j' (Fin.ext (by omega))
  · -- z = d3 : `z` sits below the `SE` `I`-cell `x i`
    rcases hz'P with
      ⟨i', hik', h1', h2'⟩ | ⟨i', hik', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ |
      ⟨j', hjm', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩
    · -- (d3, d1) : `i < i'` against `i' < k ≤ i`
      exfalso
      have hi : i.val < i'.val := (C.row_val_lt_iff i i').mp (by omega)
      omega
    · -- (d3, d2) : `i < i'` against `i' < k ≤ i`
      exfalso
      have hi : i.val < i'.val := (C.row_val_lt_iff i i').mp (by omega)
      omega
    · -- (d3, d3) : `z = z'`
      exfalso
      have hii : i = i' := C.row_injective (Fin.ext (by omega))
      have hz2 : z.2 = z'.2 := by rw [h2, h2', hii]
      exact hne (Prod.ext (Fin.ext hrow) hz2)
    · -- (d3, d4) : the source `x i'` of `z'` is in the box
      have hi : i.val < i'.val := (C.row_val_lt_iff i i').mp (by omega)
      have hp : (C.col i).val < (C.col i').val := (C.col_val_lt_iff i i').mpr hi
      exact ⟨(C.row i', C.col i'), C.hmem i', by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (d3, d5) : cross (i)
      exfalso
      have hb : (C.row2 j').val < (C.row i).val :=
        C.cross_row (i := i) (j := j') hki hjm'
      omega
    · -- (d3, d6) : cross (i)
      exfalso
      have hb : (C.row2 j').val < (C.row i).val :=
        C.cross_row (i := i) (j := j') hki hjm'
      omega
    · -- (d3, d7) : an `I`-row and a `J`-row coincide
      exfalso
      exact C.row_I_ne_J i j' (Fin.ext (by omega))
    · -- (d3, d8) : the source `y j'` of `z'` is in the box
      have hq : (C.col2 j').val < (C.col i).val :=
        C.cross_col (i := i) (j := j') hki hmj'
      exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j', by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
  · -- z = d4 : `z` sits right of the `SE` `I`-cell `x i`
    rcases hz'P with
      ⟨i', hik', h1', h2'⟩ | ⟨i', hik', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ |
      ⟨j', hjm', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩
    · -- (d4, d1) : `i < i'` against `i' < k ≤ i`
      exfalso
      have hi : i.val < i'.val := (C.row_val_lt_iff i i').mp (by omega)
      omega
    · -- (d4, d2) : `i = i'` against `i' < k ≤ i`
      exfalso
      have hii : i = i' := C.row_injective (Fin.ext (by omega))
      subst hii
      omega
    · -- (d4, d3) : the source `x i` of `z` is in the box
      have hi' : i'.val < i.val := (C.row_val_lt_iff i' i).mp (by omega)
      have hp : (C.col i').val < (C.col i).val := (C.col_val_lt_iff i' i).mpr hi'
      exact ⟨(C.row i, C.col i), C.hmem i, by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (d4, d4) : `z = z'`
      exfalso
      have hii : i = i' := C.row_injective (Fin.ext (by omega))
      subst hii
      exact hne (Prod.ext (Fin.ext hrow) (Fin.ext (by omega)))
    · -- (d4, d5) : cross (i)
      exfalso
      have hb : (C.row2 j').val < (C.row i).val :=
        C.cross_row (i := i) (j := j') hki hjm'
      omega
    · -- (d4, d6) : an `I`-row and a `J`-row coincide
      exfalso
      exact C.row_I_ne_J i j' (Fin.ext (by omega))
    · -- (d4, d7) : the source `x i` of `z` is in the box
      have hq : (C.col2 j').val < (C.col i).val :=
        C.cross_col (i := i) (j := j') hki hmj'
      exact ⟨(C.row i, C.col i), C.hmem i, by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (d4, d8) : an `I`-row and a `J`-row coincide
      exfalso
      exact C.row_I_ne_J i j' (Fin.ext (by omega))
  · -- z = d5 : `z` sits above the `NE` `J`-cell `y j`
    rcases hz'P with
      ⟨i', hik', h1', h2'⟩ | ⟨i', hik', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ |
      ⟨j', hjm', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩
    · -- (d5, d1) : an `I`-row and a `J`-row coincide
      exfalso
      exact C.row_I_ne_J i' j (Fin.ext (by omega))
    · -- (d5, d2) : the source `x i'` of `z'` is in the box
      have hp : (C.col i').val < (C.col2 j).val :=
        C.cross_col' (i := i') (j := j) hik' hjm
      exact ⟨(C.row i', C.col i'), C.hmem i', by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (d5, d3) : cross (i)
      exfalso
      have hb : (C.row2 j).val < (C.row i').val :=
        C.cross_row (i := i') (j := j) hki' hjm
      omega
    · -- (d5, d4) : cross (i)
      exfalso
      have hb : (C.row2 j).val < (C.row i').val :=
        C.cross_row (i := i') (j := j) hki' hjm
      omega
    · -- (d5, d5) : `z = z'`
      exfalso
      have hjj : j = j' := C.row2_injective (Fin.ext (by omega))
      have hz2 : z.2 = z'.2 := by rw [h2, h2', hjj]
      exact hne (Prod.ext (Fin.ext hrow) hz2)
    · -- (d5, d6) : the source `y j'` of `z'` is in the box
      have hj' : j'.val < j.val := (C.row2_val_lt_iff j' j).mp (by omega)
      have hq : (C.col2 j).val < (C.col2 j').val := (C.col2_val_lt_iff j' j).mpr hj'
      exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j', by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (d5, d7) : `j' < j` against `j < m ≤ j'`
      exfalso
      have hj' : j'.val < j.val := (C.row2_val_lt_iff j' j).mp (by omega)
      omega
    · -- (d5, d8) : `j' < j` against `j < m ≤ j'`
      exfalso
      have hj' : j'.val < j.val := (C.row2_val_lt_iff j' j).mp (by omega)
      omega
  · -- z = d6 : `z` sits right of the `NE` `J`-cell `y j`
    rcases hz'P with
      ⟨i', hik', h1', h2'⟩ | ⟨i', hik', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ |
      ⟨j', hjm', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩
    · -- (d6, d1) : the source `y j` of `z` is in the box
      have hp : (C.col i').val < (C.col2 j).val :=
        C.cross_col' (i := i') (j := j) hik' hjm
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (d6, d2) : an `I`-row and a `J`-row coincide
      exfalso
      exact C.row_I_ne_J i' j (Fin.ext (by omega))
    · -- (d6, d3) : cross (i)
      exfalso
      have hb : (C.row2 j).val < (C.row i').val :=
        C.cross_row (i := i') (j := j) hki' hjm
      omega
    · -- (d6, d4) : an `I`-row and a `J`-row coincide
      exfalso
      exact C.row_I_ne_J i' j (Fin.ext (by omega))
    · -- (d6, d5) : the source `y j` of `z` is in the box
      have hj : j.val < j'.val := (C.row2_val_lt_iff j j').mp (by omega)
      have hq : (C.col2 j').val < (C.col2 j).val := (C.col2_val_lt_iff j j').mpr hj
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (d6, d6) : `z = z'`
      exfalso
      have hjj : j = j' := C.row2_injective (Fin.ext (by omega))
      subst hjj
      exact hne (Prod.ext (Fin.ext hrow) (Fin.ext (by omega)))
    · -- (d6, d7) : `j' < j` against `j < m ≤ j'`
      exfalso
      have hj' : j'.val < j.val := (C.row2_val_lt_iff j' j).mp (by omega)
      omega
    · -- (d6, d8) : `j = j'` against `j < m ≤ j'`
      exfalso
      have hjj : j = j' := C.row2_injective (Fin.ext (by omega))
      subst hjj
      omega
  · -- z = d7 : `z` sits below the `SW` `J`-cell `y j`
    rcases hz'P with
      ⟨i', hik', h1', h2'⟩ | ⟨i', hik', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ |
      ⟨j', hjm', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩
    · -- (d7, d1) : cross (ii)
      exfalso
      have hb : (C.row i').val < (C.row2 j).val :=
        C.cross_row' (i := i') (j := j) hik' hmj
      omega
    · -- (d7, d2) : cross (ii)
      exfalso
      have hb : (C.row i').val < (C.row2 j).val :=
        C.cross_row' (i := i') (j := j) hik' hmj
      omega
    · -- (d7, d3) : an `I`-row and a `J`-row coincide
      exfalso
      exact C.row_I_ne_J i' j (Fin.ext (by omega))
    · -- (d7, d4) : the source `x i'` of `z'` is in the box
      have hq : (C.col2 j).val < (C.col i').val :=
        C.cross_col (i := i') (j := j) hki' hmj
      exact ⟨(C.row i', C.col i'), C.hmem i', by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (d7, d5) : `j < j'` against `j' < m ≤ j`
      exfalso
      have hj : j.val < j'.val := (C.row2_val_lt_iff j j').mp (by omega)
      omega
    · -- (d7, d6) : `j < j'` against `j' < m ≤ j`
      exfalso
      have hj : j.val < j'.val := (C.row2_val_lt_iff j j').mp (by omega)
      omega
    · -- (d7, d7) : `z = z'`
      exfalso
      have hjj : j = j' := C.row2_injective (Fin.ext (by omega))
      have hz2 : z.2 = z'.2 := by rw [h2, h2', hjj]
      exact hne (Prod.ext (Fin.ext hrow) hz2)
    · -- (d7, d8) : the source `y j'` of `z'` is in the box
      have hj : j.val < j'.val := (C.row2_val_lt_iff j j').mp (by omega)
      have hq : (C.col2 j').val < (C.col2 j).val := (C.col2_val_lt_iff j j').mpr hj
      exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j', by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
  · -- z = d8 : `z` sits left of the `SW` `J`-cell `y j`
    rcases hz'P with
      ⟨i', hik', h1', h2'⟩ | ⟨i', hik', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ |
      ⟨j', hjm', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩
    · -- (d8, d1) : cross (ii)
      exfalso
      have hb : (C.row i').val < (C.row2 j).val :=
        C.cross_row' (i := i') (j := j) hik' hmj
      omega
    · -- (d8, d2) : an `I`-row and a `J`-row coincide
      exfalso
      exact C.row_I_ne_J i' j (Fin.ext (by omega))
    · -- (d8, d3) : the source `y j` of `z` is in the box
      have hq : (C.col2 j).val < (C.col i').val :=
        C.cross_col (i := i') (j := j) hki' hmj
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (d8, d4) : an `I`-row and a `J`-row coincide
      exfalso
      exact C.row_I_ne_J i' j (Fin.ext (by omega))
    · -- (d8, d5) : `j < j'` against `j' < m ≤ j`
      exfalso
      have hj : j.val < j'.val := (C.row2_val_lt_iff j j').mp (by omega)
      omega
    · -- (d8, d6) : `j = j'` against `j' < m ≤ j`
      exfalso
      have hjj : j = j' := C.row2_injective (Fin.ext (by omega))
      subst hjj
      omega
    · -- (d8, d7) : the source `y j` of `z` is in the box
      have hj' : j'.val < j.val := (C.row2_val_lt_iff j' j).mp (by omega)
      have hq : (C.col2 j).val < (C.col2 j').val := (C.col2_val_lt_iff j' j).mpr hj'
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (d8, d8) : `z = z'`
      exfalso
      have hjj : j = j' := C.row2_injective (Fin.ext (by omega))
      subst hjj
      exact hne (Prod.ext (Fin.ext hrow) (Fin.ext (by omega)))

end Submission.Obl.FoolingSlackLD5__sep_row
