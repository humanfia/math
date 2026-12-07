import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingStructure
import Submission.Obl.FoolingSlackLD5__sep_cross.Basic

set_option linter.unusedVariables false

/-!
# `sep_cross`: separation of two flags in different rows

The flag predicate `FlagPred` of the frozen statement (the eight disjuncts) and the proof that
two of its cells in different rows have a black cell in their closed bounding box.

The proof uses only the four cross inequalities of `PROOF.md` §1 and the strict monotonicity of
the two chains, so it applies to every choice of `k, m, u, v` satisfying the frozen hypotheses.

Every disjunct says that the cell `z` is the neighbour of a black cell of one of the chains:

* d1 (`i < k`, `z.1 + 1 = a i`): `z` sits above `x i`;
* d2 (`i < k`, `z.2 + 1 = p i`): `z` sits left of `x i`;
* d3 (`k ≤ i`, `a i + 1 = z.1`): `z` sits below `x i`;
* d4 (`k ≤ i`, `p i + 1 = z.2`): `z` sits right of `x i`;
* d5 (`j < m`, `z.1 + 1 = b j`): `z` sits above `y j`;
* d6 (`j < m`, `q j + 1 = z.2`): `z` sits right of `y j`;
* d7 (`m ≤ j`, `b j + 1 = z.1`): `z` sits below `y j`;
* d8 (`m ≤ j`, `z.2 + 1 = q j`): `z` sits left of `y j`.

If `z` is of type U (d1, d5) its source (below it) lies in the box of `z` and any lower cell; if
`z'` is of type D (d3, d7) its source (above it) does.  What remains is a small table: in every
one of the remaining cases either a source of `z` or of `z'` lies in the box, or the pair of
disjuncts contradicts the strict order of the chains or one of the cross inequalities.
-/

namespace Submission.Obl.FoolingSlackLD5__sep_cross

open Imo2025P6

variable {n : ℕ}

namespace SepCtx

variable (C : SepCtx n)

/-! ### The remaining transfer lemmas -/

lemma Ac_le_of_row_gt {i : Fin C.L} {j : Fin C.D} (h : (C.row2 j).val < (C.row i).val) :
    C.Ac j ≤ i.val := by
  have hsub : (Finset.univ.filter (fun i' : Fin C.L => (C.row i').val < (C.row2 j).val)) ⊆
      Finset.Iio i := by
    intro i' hi'
    rw [Finset.mem_filter] at hi'
    rw [Finset.mem_Iio]
    exact Fin.lt_def.mpr ((row_val_lt_iff C i' i).mp (by omega))
  calc C.Ac j
      = (Finset.univ.filter (fun i' : Fin C.L =>
          (C.row i').val < (C.row2 j).val)).card := rfl
    _ ≤ (Finset.Iio i).card := Finset.card_le_card hsub
    _ = i.val := Fin.card_Iio i

lemma Ac_ge_of_row_lt {i : Fin C.L} {j : Fin C.D} (h : (C.row i).val < (C.row2 j).val) :
    i.val < C.Ac j := by
  have hsub : Finset.Iic i ⊆
      (Finset.univ.filter (fun i' : Fin C.L => (C.row i').val < (C.row2 j).val)) := by
    intro i' hi'
    rw [Finset.mem_Iic] at hi'
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hle : (C.row i').val ≤ (C.row i).val := by
      rcases lt_or_eq_of_le (Fin.le_def.mp hi') with hlt | heq
      · exact le_of_lt (Fin.lt_def.mp (C.hrow i' i (Fin.lt_def.mpr hlt)))
      · have hieq : i' = i := Fin.ext heq
        rw [hieq]
    omega
  have hcard := Finset.card_le_card hsub
  rw [Fin.card_Iic] at hcard
  exact_mod_cast hcard

lemma Pb_le_of_col_gt {i : Fin C.L} {j : Fin C.D} (h : (C.col2 j).val < (C.col i).val) :
    C.Pb i ≤ j.val := by
  have hsub : (Finset.univ.filter (fun j' : Fin C.D => (C.col i).val < (C.col2 j').val)) ⊆
      Finset.Iio j := by
    intro j' hj'
    rw [Finset.mem_filter] at hj'
    rw [Finset.mem_Iio]
    exact Fin.lt_def.mpr ((col2_val_lt_iff C j' j).mp (by omega))
  calc C.Pb i
      = (Finset.univ.filter (fun j' : Fin C.D =>
          (C.col i).val < (C.col2 j').val)).card := rfl
    _ ≤ (Finset.Iio j).card := Finset.card_le_card hsub
    _ = j.val := Fin.card_Iio j

lemma Pb_ge_of_col_lt {i : Fin C.L} {j : Fin C.D} (h : (C.col i).val < (C.col2 j).val) :
    j.val < C.Pb i := by
  have hsub : Finset.Iic j ⊆
      (Finset.univ.filter (fun j' : Fin C.D => (C.col i).val < (C.col2 j').val)) := by
    intro j' hj'
    rw [Finset.mem_Iic] at hj'
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hle : (C.col2 j).val ≤ (C.col2 j').val := by
      rcases lt_or_eq_of_le (Fin.le_def.mp hj') with hlt | heq
      · exact le_of_lt (Fin.lt_def.mp (C.hcol2 j' j (Fin.lt_def.mpr hlt)))
      · have hjeq : j' = j := Fin.ext heq
        rw [hjeq]
    omega
  have hcard := Finset.card_le_card hsub
  rw [Fin.card_Iic] at hcard
  exact_mod_cast hcard

lemma Pc_le_of_col_gt {i : Fin C.L} {j : Fin C.D} (h : (C.col2 j).val < (C.col i).val) :
    C.Pc j ≤ i.val := by
  have hsub : (Finset.univ.filter (fun i' : Fin C.L => (C.col i').val < (C.col2 j).val)) ⊆
      Finset.Iio i := by
    intro i' hi'
    rw [Finset.mem_filter] at hi'
    rw [Finset.mem_Iio]
    exact Fin.lt_def.mpr ((col_val_lt_iff C i' i).mp (by omega))
  calc C.Pc j
      = (Finset.univ.filter (fun i' : Fin C.L =>
          (C.col i').val < (C.col2 j).val)).card := rfl
    _ ≤ (Finset.Iio i).card := Finset.card_le_card hsub
    _ = i.val := Fin.card_Iio i

lemma Pc_ge_of_col_lt {i : Fin C.L} {j : Fin C.D} (h : (C.col i).val < (C.col2 j).val) :
    i.val < C.Pc j := by
  have hsub : Finset.Iic i ⊆
      (Finset.univ.filter (fun i' : Fin C.L => (C.col i').val < (C.col2 j).val)) := by
    intro i' hi'
    rw [Finset.mem_Iic] at hi'
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hle : (C.col i').val ≤ (C.col i).val := by
      rcases lt_or_eq_of_le (Fin.le_def.mp hi') with hlt | heq
      · exact le_of_lt (Fin.lt_def.mp (C.hcol i' i (Fin.lt_def.mpr hlt)))
      · have hieq : i' = i := Fin.ext heq
        rw [hieq]
    omega
  have hcard := Finset.card_le_card hsub
  rw [Fin.card_Iic] at hcard
  exact_mod_cast hcard

/-- From `j` below `A i` read back the row order. -/
lemma row_lt_of_Ab_gt {i : Fin C.L} {j : Fin C.D} (h : j.val < C.Ab i) :
    (C.row2 j).val < (C.row i).val := by
  by_contra hcon
  have hle : (C.row i).val ≤ (C.row2 j).val := by omega
  rcases lt_or_eq_of_le hle with hlt | heq
  · have := C.Ab_le_of_row_lt hlt; omega
  · exact C.row_I_ne_J i j (Fin.ext heq)

/-- From `i` below `A' j` read back the row order. -/
lemma row_gt_of_Ac_gt {i : Fin C.L} {j : Fin C.D} (h : i.val < C.Ac j) :
    (C.row i).val < (C.row2 j).val := by
  by_contra hcon
  have hle : (C.row2 j).val ≤ (C.row i).val := by omega
  rcases lt_or_eq_of_le hle with hlt | heq
  · have := C.Ac_le_of_row_gt hlt; omega
  · exact C.row_I_ne_J i j (Fin.ext heq.symm)

/-! ### The four cross inequalities of `PROOF.md` §1 -/

/-- (i) an `SE` `I`-row lies below every `NE` `J`-row. -/
theorem cross_row {i : Fin C.L} {j : Fin C.D} (hki : C.k ≤ i.val) (hjm : j.val < C.m) :
    (C.row2 j).val < (C.row i).val := by
  by_contra h
  have hle : (C.row i).val ≤ (C.row2 j).val := by omega
  have hlt : (C.row i).val < (C.row2 j).val := by
    rcases lt_or_eq_of_le hle with h' | h'
    · exact h'
    · exact absurd (C.row_I_ne_J i j (Fin.ext h')) (by simp)
  have hAb : C.Ab i ≤ j.val := C.Ab_le_of_row_lt hlt
  have hPb : C.Pb i ≤ C.Ab i := by
    have hnk : ¬ i.val < C.k := by omega
    have := (C.lt_k_iff i).not.mp hnk
    omega
  rcases lt_trichotomy (C.col i).val (C.col2 j).val with hpq | heq | hqp
  · have := C.Pb_ge_of_col_lt hpq
    omega
  · exact absurd (C.col_I_ne_J i j (Fin.ext heq)) (by simp)
  · have hPc : C.Pc j ≤ i.val := C.Pc_le_of_col_gt hqp
    have hAc : i.val < C.Ac j := C.Ac_ge_of_row_lt hlt
    have := (C.lt_m_iff j).mp hjm
    omega

/-- (ii) a `NW` `I`-row lies above every `SW` `J`-row. -/
theorem cross_row' {i : Fin C.L} {j : Fin C.D} (hik : i.val < C.k) (hmj : C.m ≤ j.val) :
    (C.row i).val < (C.row2 j).val := by
  by_contra h
  have hle : (C.row2 j).val ≤ (C.row i).val := by omega
  have hlt : (C.row2 j).val < (C.row i).val := by
    rcases lt_or_eq_of_le hle with h' | h'
    · exact h'
    · exact absurd (C.row_I_ne_J i j (Fin.ext h'.symm)) (by simp)
  have hk : C.Ab i < C.Pb i := (C.lt_k_iff i).mp hik
  have hAb : j.val < C.Ab i := C.Ab_ge_of_row_gt hlt
  have hnotm : ¬ j.val < C.m := by omega
  rcases lt_trichotomy (C.col2 j).val (C.col i).val with hqp | heq | hpq
  · have := C.Pb_le_of_col_gt hqp
    omega
  · exact absurd (C.col_I_ne_J i j (Fin.ext heq.symm)) (by simp)
  · have hPc : i.val < C.Pc j := C.Pc_ge_of_col_lt hpq
    have hAc : C.Ac j ≤ i.val := C.Ac_le_of_row_gt hlt
    have := (C.lt_m_iff j).not.mp hnotm
    omega

/-- (iii) a `SW` `J`-column lies left of every `SE` `I`-column. -/
theorem cross_col {i : Fin C.L} {j : Fin C.D} (hki : C.k ≤ i.val) (hmj : C.m ≤ j.val) :
    (C.col2 j).val < (C.col i).val := by
  by_contra h
  have hle : (C.col i).val ≤ (C.col2 j).val := by omega
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hPb : C.Pb i ≤ C.Ab i := by
      have hnk : ¬ i.val < C.k := by omega
      have := (C.lt_k_iff i).not.mp hnk
      omega
    have hpb : j.val < C.Pb i := C.Pb_ge_of_col_lt hlt
    have hPc : i.val < C.Pc j := C.Pc_ge_of_col_lt hlt
    have hrow : (C.row2 j).val < (C.row i).val := C.row_lt_of_Ab_gt (by omega)
    have hAc : C.Ac j ≤ i.val := C.Ac_le_of_row_gt hrow
    have hnotm : ¬ j.val < C.m := by omega
    have := (C.lt_m_iff j).not.mp hnotm
    omega
  · exact absurd (C.col_I_ne_J i j (Fin.ext heq)) (by simp)

/-- (iv) a `NW` `I`-column lies left of every `NE` `J`-column. -/
theorem cross_col' {i : Fin C.L} {j : Fin C.D} (hik : i.val < C.k) (hjm : j.val < C.m) :
    (C.col i).val < (C.col2 j).val := by
  by_contra h
  have hle : (C.col2 j).val ≤ (C.col i).val := by omega
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hk : C.Ab i < C.Pb i := (C.lt_k_iff i).mp hik
    have hPb : C.Pb i ≤ j.val := C.Pb_le_of_col_gt hlt
    have hrow : (C.row i).val < (C.row2 j).val := by
      by_contra hcon
      have hle2 : (C.row2 j).val ≤ (C.row i).val := by omega
      rcases lt_or_eq_of_le hle2 with h' | h'
      · have := C.Ab_ge_of_row_gt h'; omega
      · exact C.row_I_ne_J i j (Fin.ext h'.symm)
    have hPc : C.Pc j ≤ i.val := C.Pc_le_of_col_gt hlt
    have hAc : i.val < C.Ac j := C.Ac_ge_of_row_lt hrow
    have := (C.lt_m_iff j).mp hjm
    omega
  · exact absurd (C.col_I_ne_J i j (Fin.ext heq.symm)) (by simp)

end SepCtx

/-- The flag predicate of the frozen statement: the eight ways a cell can be a neighbour of a
black cell of one of the two chains, pointing away from the centre. -/
def FlagPred {n : ℕ} (C : SepCtx n) (z : Point n) : Prop :=
  (∃ i : Fin C.L, i.val < C.k ∧ z.1.val + 1 = (C.row i).val ∧ z.2 = C.col i) ∨
  (∃ i : Fin C.L, i.val < C.k ∧ z.1 = C.row i ∧ z.2.val + 1 = (C.col i).val) ∨
  (∃ i : Fin C.L, C.k ≤ i.val ∧ (C.row i).val + 1 = z.1.val ∧ z.2 = C.col i) ∨
  (∃ i : Fin C.L, C.k ≤ i.val ∧ z.1 = C.row i ∧ (C.col i).val + 1 = z.2.val) ∨
  (∃ j : Fin C.D, j.val < C.m ∧ z.1.val + 1 = (C.row2 j).val ∧ z.2 = C.col2 j) ∨
  (∃ j : Fin C.D, j.val < C.m ∧ z.1 = C.row2 j ∧ (C.col2 j).val + 1 = z.2.val) ∨
  (∃ j : Fin C.D, C.m ≤ j.val ∧ (C.row2 j).val + 1 = z.1.val ∧ z.2 = C.col2 j) ∨
  (∃ j : Fin C.D, C.m ≤ j.val ∧ z.1 = C.row2 j ∧ z.2.val + 1 = (C.col2 j).val)

/-- The same predicate with the two `Fin`-equalities replaced by equalities of the values (what
the arithmetic needs).  It is equivalent to `FlagPred`, and all the case work is done on it. -/
def FlagPredV {n : ℕ} (C : SepCtx n) (z : Point n) : Prop :=
  (∃ i : Fin C.L, i.val < C.k ∧ z.1.val + 1 = (C.row i).val ∧ z.2 = C.col i) ∨
  (∃ i : Fin C.L, i.val < C.k ∧ z.1.val = (C.row i).val ∧ z.2.val + 1 = (C.col i).val) ∨
  (∃ i : Fin C.L, C.k ≤ i.val ∧ (C.row i).val + 1 = z.1.val ∧ z.2 = C.col i) ∨
  (∃ i : Fin C.L, C.k ≤ i.val ∧ z.1.val = (C.row i).val ∧ (C.col i).val + 1 = z.2.val) ∨
  (∃ j : Fin C.D, j.val < C.m ∧ z.1.val + 1 = (C.row2 j).val ∧ z.2 = C.col2 j) ∨
  (∃ j : Fin C.D, j.val < C.m ∧ z.1.val = (C.row2 j).val ∧ (C.col2 j).val + 1 = z.2.val) ∨
  (∃ j : Fin C.D, C.m ≤ j.val ∧ (C.row2 j).val + 1 = z.1.val ∧ z.2 = C.col2 j) ∨
  (∃ j : Fin C.D, C.m ≤ j.val ∧ z.1.val = (C.row2 j).val ∧ z.2.val + 1 = (C.col2 j).val)

/-- `FlagPred` and `FlagPredV` differ only in `Fin`-equality versus value equality. -/
lemma flagPred_iff_flagPredV {n : ℕ} (C : SepCtx n) (z : Point n) :
    FlagPred C z ↔ FlagPredV C z := by
  unfold FlagPred FlagPredV
  simp only [Fin.ext_iff]

namespace SepCtx

variable (C : SepCtx n)

/-- **Two flags in different rows are separated.**  If `z.1 < z'.1`, a black cell of one of the
two chains (the source of `z` or of `z'`) lies in the closed bounding box. -/
theorem sep_of_lt (S : Finset (Point n)) (hS : ∀ z : Point n, z ∈ S ↔ FlagPred C z)
    {z z' : Point n} (hz : z ∈ S) (hz' : z' ∈ S) (hlt : z.1.val < z'.1.val) :
    ∃ b ∈ C.B, Submission.Lib.Fooling.BetweenBox z z' b := by
  have hzP : FlagPredV C z := (flagPred_iff_flagPredV C z).mp ((hS z).mp hz)
  have hz'P : FlagPredV C z' := (flagPred_iff_flagPredV C z').mp ((hS z').mp hz')
  simp only [FlagPredV] at hzP hz'P
  -- `z` of type U (d1, d5): its source is below it, so it separates from every cell below.
  rcases hzP with ⟨i, hik, h1, h2⟩ | ⟨i, hik, h1, h2⟩ | ⟨i, hki, h1, h2⟩ | ⟨i, hki, h1, h2⟩ |
    ⟨j, hjm, h1, h2⟩ | ⟨j, hjm, h1, h2⟩ | ⟨j, hmj, h1, h2⟩ | ⟨j, hmj, h1, h2⟩
  · -- d = 1
    rcases hz'P with _ | _ | _ | _ | _ | _ | _ | _ <;>
      exact ⟨(C.row i, C.col i), C.hmem i,
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
  · -- d = 2
    rcases hz'P with ⟨i', hik', h1', h2'⟩ | ⟨i', hik', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ |
      ⟨i', hki', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ |
      ⟨j', hmj', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩
    · -- (2,1)
      have hp : (C.col i).val < (C.col i').val :=
        (C.col_val_lt_iff i i').mpr ((C.row_val_lt_iff i i').mp (by omega))
      exact ⟨(C.row i, C.col i), C.hmem i,
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (2,2)
      have hp : (C.col i).val < (C.col i').val :=
        (C.col_val_lt_iff i i').mpr ((C.row_val_lt_iff i i').mp (by omega))
      exact ⟨(C.row i, C.col i), C.hmem i,
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (2,3) : source of z' is above z'
      exact ⟨(C.row i', C.col i'), C.hmem i',
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (2,4)
      have hp : (C.col i).val < (C.col i').val :=
        (C.col_val_lt_iff i i').mpr ((C.row_val_lt_iff i i').mp (by omega))
      exact ⟨(C.row i, C.col i), C.hmem i,
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (2,5) : cross (iv)
      have hp := C.cross_col' (i := i) (j := j') hik hjm'
      exact ⟨(C.row i, C.col i), C.hmem i,
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (2,6) : cross (iv)
      have hp := C.cross_col' (i := i) (j := j') hik hjm'
      exact ⟨(C.row i, C.col i), C.hmem i,
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (2,7) : source of z' is above z'
      exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j',
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (2,8) : split on `p i` against `q j'`
      have hne : (C.col i).val ≠ (C.col2 j').val :=
        fun h => C.col_I_ne_J i j' (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hpq | hqp
      · exact ⟨(C.row i, C.col i), C.hmem i,
          by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
      · exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j',
          by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
  · -- d = 3
    rcases hz'P with ⟨i', hik', h1', h2'⟩ | ⟨i', hik', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ |
      ⟨i', hki', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ |
      ⟨j', hmj', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩
    · -- (3,1) : impossible
      exfalso
      have hi : i.val < i'.val := (C.row_val_lt_iff i i').mp (by omega)
      omega
    · -- (3,2) : impossible
      exfalso
      have hi : i.val < i'.val := (C.row_val_lt_iff i i').mp (by omega)
      omega
    · -- (3,3) : source of z' is above z'
      exact ⟨(C.row i', C.col i'), C.hmem i',
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (3,4)
      have hp : (C.col i).val < (C.col i').val :=
        (C.col_val_lt_iff i i').mpr ((C.row_val_lt_iff i i').mp (by omega))
      exact ⟨(C.row i', C.col i'), C.hmem i',
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (3,5) : impossible, cross (i)
      exfalso
      have hb := C.cross_row hki hjm'
      omega
    · -- (3,6) : impossible, cross (i)
      exfalso
      have hb := C.cross_row hki hjm'
      omega
    · -- (3,7) : source of z' is above z'
      exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j',
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (3,8) : cross (iii)
      have hq := C.cross_col hki hmj'
      exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j',
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
  · -- d = 4
    rcases hz'P with ⟨i', hik', h1', h2'⟩ | ⟨i', hik', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ |
      ⟨i', hki', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ |
      ⟨j', hmj', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩
    · -- (4,1) : impossible
      exfalso
      have hi : i.val < i'.val := (C.row_val_lt_iff i i').mp (by omega)
      omega
    · -- (4,2) : impossible
      exfalso
      have hi : i.val < i'.val := (C.row_val_lt_iff i i').mp (by omega)
      omega
    · -- (4,3) : source of z' is above z'
      exact ⟨(C.row i', C.col i'), C.hmem i',
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (4,4)
      have hp : (C.col i).val < (C.col i').val :=
        (C.col_val_lt_iff i i').mpr ((C.row_val_lt_iff i i').mp (by omega))
      exact ⟨(C.row i', C.col i'), C.hmem i',
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (4,5) : impossible, cross (i)
      exfalso
      have hb := C.cross_row hki hjm'
      omega
    · -- (4,6) : impossible, cross (i)
      exfalso
      have hb := C.cross_row hki hjm'
      omega
    · -- (4,7) : source of z' is above z'
      exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j',
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (4,8) : cross (iii)
      have hq := C.cross_col hki hmj'
      exact ⟨(C.row i, C.col i), C.hmem i,
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
  · -- d = 5
    rcases hz'P with _ | _ | _ | _ | _ | _ | _ | _ <;>
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j,
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
  · -- d = 6
    rcases hz'P with ⟨i', hik', h1', h2'⟩ | ⟨i', hik', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ |
      ⟨i', hki', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ |
      ⟨j', hmj', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩
    · -- (6,1) : cross (iv)
      have hp := C.cross_col' (i := i') (j := j) hik' hjm
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j,
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (6,2) : cross (iv)
      have hp := C.cross_col' (i := i') (j := j) hik' hjm
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j,
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (6,3) : source of z' is above z'
      exact ⟨(C.row i', C.col i'), C.hmem i',
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (6,4) : split on `q j` against `p i'`
      have hne : (C.col2 j).val ≠ (C.col i').val :=
        fun h => C.col_I_ne_J i' j (Fin.ext h.symm)
      rcases lt_or_gt_of_ne hne with hqp | hpq
      · exact ⟨(C.row i', C.col i'), C.hmem i',
          by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
      · exact ⟨(C.row2 j, C.col2 j), C.hmem2 j,
          by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (6,5)
      have hq : (C.col2 j').val < (C.col2 j).val :=
        (C.col2_val_lt_iff j j').mpr ((C.row2_val_lt_iff j j').mp (by omega))
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j,
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (6,6)
      have hq : (C.col2 j').val < (C.col2 j).val :=
        (C.col2_val_lt_iff j j').mpr ((C.row2_val_lt_iff j j').mp (by omega))
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j,
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (6,7) : source of z' is above z'
      exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j',
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (6,8)
      have hq : (C.col2 j').val < (C.col2 j).val :=
        (C.col2_val_lt_iff j j').mpr ((C.row2_val_lt_iff j j').mp (by omega))
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j,
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
  · -- d = 7
    rcases hz'P with ⟨i', hik', h1', h2'⟩ | ⟨i', hik', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ |
      ⟨i', hki', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ |
      ⟨j', hmj', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩
    · -- (7,1) : impossible, cross (ii)
      exfalso
      have hb := C.cross_row' hik' hmj
      omega
    · -- (7,2) : impossible, cross (ii)
      exfalso
      have hb := C.cross_row' hik' hmj
      omega
    · -- (7,3) : source of z' is above z'
      exact ⟨(C.row i', C.col i'), C.hmem i',
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (7,4) : cross (iii)
      have hq := C.cross_col hki' hmj
      exact ⟨(C.row i', C.col i'), C.hmem i',
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (7,5) : impossible
      exfalso
      have hj : j.val < j'.val := (C.row2_val_lt_iff j j').mp (by omega)
      omega
    · -- (7,6) : impossible
      exfalso
      have hj : j.val < j'.val := (C.row2_val_lt_iff j j').mp (by omega)
      omega
    · -- (7,7) : source of z' is above z'
      exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j',
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (7,8)
      have hq : (C.col2 j').val < (C.col2 j).val :=
        (C.col2_val_lt_iff j j').mpr ((C.row2_val_lt_iff j j').mp (by omega))
      exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j',
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
  · -- d = 8
    rcases hz'P with ⟨i', hik', h1', h2'⟩ | ⟨i', hik', h1', h2'⟩ | ⟨i', hki', h1', h2'⟩ |
      ⟨i', hki', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ | ⟨j', hjm', h1', h2'⟩ |
      ⟨j', hmj', h1', h2'⟩ | ⟨j', hmj', h1', h2'⟩
    · -- (8,1) : impossible, cross (ii)
      exfalso
      have hb := C.cross_row' hik' hmj
      omega
    · -- (8,2) : split on `q j` against `p i'`
      have hne : (C.col2 j).val ≠ (C.col i').val :=
        fun h => C.col_I_ne_J i' j (Fin.ext h.symm)
      rcases lt_or_gt_of_ne hne with hqp | hpq
      · exact ⟨(C.row2 j, C.col2 j), C.hmem2 j,
          by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
      · exact ⟨(C.row i', C.col i'), C.hmem i',
          by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (8,3) : source of z' is above z'
      exact ⟨(C.row i', C.col i'), C.hmem i',
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (8,4) : cross (iii)
      have hq := C.cross_col hki' hmj
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j,
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (8,5) : impossible
      exfalso
      have hj : j.val < j'.val := (C.row2_val_lt_iff j j').mp (by omega)
      omega
    · -- (8,6)
      have hq : (C.col2 j).val < (C.col2 j').val :=
        (C.col2_val_lt_iff j' j).mpr (by omega)
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j,
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (8,7) : source of z' is above z'
      exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j',
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- (8,8)
      have hq : (C.col2 j').val < (C.col2 j).val :=
        (C.col2_val_lt_iff j j').mpr ((C.row2_val_lt_iff j j').mp (by omega))
      exact ⟨(C.row2 j', C.col2 j'), C.hmem2 j',
        by simp [Submission.Lib.Fooling.BetweenBox]; omega⟩

end SepCtx

end Submission.Obl.FoolingSlackLD5__sep_cross
