import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling

set_option linter.unusedVariables false

/-!
# Same-row separation of the star (`Submission.FoolingSlack3LD5.sep_row`)

The star of a cut `(u, v)` consists of the two flags pointing away from the cut of every cell of
the increasing chain `I = (row i, col i)` and of the decreasing chain `J = (row2 j, col2 j)`,
together with the corner `(u-1, v-1)`.

Two distinct star cells in one row have a black cell in their closed bounding box: for a
same-row pair the box is the horizontal segment of that row, and every row carries at most one
black cell, so the only possible witness is the black cell of that row.

The proof is a case analysis on the nine disjuncts of the frozen flag predicate.

* Two horizontal flags in one row are impossible: a horizontal flag of a chain cell sits in the
  row of its source, and two sources would be two black cells in one row (same chain) or an
  `I`-cell and a `J`-cell in one row (different chains, the chains being disjoint).
* Two vertical flags in one row are the same cell, or would place two cells of one chain in one
  row, or would put a north-west cell above a south-east cell of the cut (or the mirror image).
* The corner `(u-1, v-1)` is same-row only with a horizontal flag of the chain cell of row
  `u-1`; a vertical flag in row `u-1` would need a source in row `u` or `u-2` on the wrong side
  of the cut.

Thus every non-contradictory pair consists of a horizontal flag, whose source black cell is the
black cell of the row, and a vertical flag or the corner.  The source then lies between the two
columns: by the monotonicity of the chain when the two source cells lie on the same chain, and
by the side of the cut otherwise.

Only the following hypotheses of the frozen statement are used: at most one black cell per row
(`hBrow`), the disjointness of the two chains, their strict monotonicity, and the two cut
conditions.  `L + D`, the rigidity hypothesis, `5 ≤ L`, `5 ≤ D` and the bounds on `u`, `v` are
not needed.
-/

namespace Submission.Obl.FoolingSlack3LD5__sep_row

open Imo2025P6

/-- The hypotheses of `Submission.FoolingSlack3LD5.sep_row` that the same-row separation uses. -/
structure Ctx (n : ℕ) where
  B : Finset (Point n)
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
  hBrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q
  hdisj : ∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)
  u : ℕ
  v : ℕ
  hcut : ∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)
  hcut2 : ∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)

namespace Ctx

variable {n : ℕ} (C : Ctx n)

/-! ### Injectivity and value-level monotonicity of the two chains -/

lemma row_injective : Function.Injective C.row := by
  intro i j h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have h' := C.hrow i j hlt
    rw [h] at h'
    exact absurd h' (lt_irrefl _)
  · exact heq
  · have h' := C.hrow j i hgt
    rw [h] at h'
    exact absurd h' (lt_irrefl _)

lemma col_injective : Function.Injective C.col := by
  intro i j h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have h' := C.hcol i j hlt
    rw [h] at h'
    exact absurd h' (lt_irrefl _)
  · exact heq
  · have h' := C.hcol j i hgt
    rw [h] at h'
    exact absurd h' (lt_irrefl _)

lemma row2_injective : Function.Injective C.row2 := by
  intro i j h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have h' := C.hrow2 i j hlt
    rw [h] at h'
    exact absurd h' (lt_irrefl _)
  · exact heq
  · have h' := C.hrow2 j i hgt
    rw [h] at h'
    exact absurd h' (lt_irrefl _)

lemma col2_injective : Function.Injective C.col2 := by
  intro i j h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have h' := C.hcol2 i j hlt
    rw [h] at h'
    exact absurd h' (lt_irrefl _)
  · exact heq
  · have h' := C.hcol2 j i hgt
    rw [h] at h'
    exact absurd h' (lt_irrefl _)

lemma row_val_lt_iff (i j : Fin C.L) : (C.row i).val < (C.row j).val ↔ i.val < j.val := by
  constructor
  · intro h
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact hlt
    · rw [heq] at h
      exact absurd h (lt_irrefl _)
    · have h' := C.hrow j i hgt
      rw [Fin.lt_def] at h'
      omega
  · intro h
    exact Fin.lt_def.mp (C.hrow i j (Fin.lt_def.mpr h))

lemma col_val_lt_iff (i j : Fin C.L) : (C.col i).val < (C.col j).val ↔ i.val < j.val := by
  constructor
  · intro h
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact hlt
    · rw [heq] at h
      exact absurd h (lt_irrefl _)
    · have h' := C.hcol j i hgt
      rw [Fin.lt_def] at h'
      omega
  · intro h
    exact Fin.lt_def.mp (C.hcol i j (Fin.lt_def.mpr h))

lemma row2_val_lt_iff (i j : Fin C.D) : (C.row2 i).val < (C.row2 j).val ↔ i.val < j.val := by
  constructor
  · intro h
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact hlt
    · rw [heq] at h
      exact absurd h (lt_irrefl _)
    · have h' := C.hrow2 j i hgt
      rw [Fin.lt_def] at h'
      omega
  · intro h
    exact Fin.lt_def.mp (C.hrow2 i j (Fin.lt_def.mpr h))

lemma col2_val_lt_iff (j j' : Fin C.D) : (C.col2 j').val < (C.col2 j).val ↔ j.val < j'.val := by
  constructor
  · intro h
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · exact hlt
    · rw [heq] at h
      exact absurd h (lt_irrefl _)
    · have h' := C.hcol2 j' j hgt
      rw [Fin.lt_def] at h'
      omega
  · intro h
    exact Fin.lt_def.mp (C.hcol2 j j' (Fin.lt_def.mpr h))

/-! ### The two chains are disjoint in rows and in columns -/

lemma row_I_ne_J (i : Fin C.L) (j : Fin C.D) : C.row i ≠ C.row2 j := by
  intro h
  exact C.hdisj i j
    (C.hBrow (C.row i, C.col i) (C.hmem i) (C.row2 j, C.col2 j) (C.hmem2 j) (by simp [h]))

/-! ### Quadrant bounds coming from the cut conditions -/

lemma col_lt_v_of_row_lt {i : Fin C.L} (h : (C.row i).val < C.u) :
    (C.col i).val < C.v := (C.hcut i).mp h

lemma v_le_col_of_u_le_row {i : Fin C.L} (h : C.u ≤ (C.row i).val) :
    C.v ≤ (C.col i).val := by
  have h' : ¬ (C.col i).val < C.v := (C.hcut i).not.mp (by omega)
  omega

lemma v_le_col2_of_row2_lt {j : Fin C.D} (h : (C.row2 j).val < C.u) :
    C.v ≤ (C.col2 j).val := (C.hcut2 j).mp h

lemma col2_lt_v_of_u_le_row2 {j : Fin C.D} (h : C.u ≤ (C.row2 j).val) :
    (C.col2 j).val < C.v := by
  have h' : ¬ C.v ≤ (C.col2 j).val := (C.hcut2 j).not.mp (by omega)
  omega

end Ctx

variable {n : ℕ}

/-! ### The nine disjuncts of the star predicate, at the level of values -/

/-- First flag of an `I`-cell north-west of the cut (above it). -/
def D1 (C : Ctx n) (z : Point n) : Prop :=
  ∃ i : Fin C.L, (C.row i).val < C.u ∧ z.1.val + 1 = (C.row i).val ∧ z.2.val = (C.col i).val

/-- Second flag of an `I`-cell north-west of the cut (left of it). -/
def D2 (C : Ctx n) (z : Point n) : Prop :=
  ∃ i : Fin C.L, (C.row i).val < C.u ∧ z.1.val = (C.row i).val ∧ z.2.val + 1 = (C.col i).val

/-- First flag of an `I`-cell south-east of the cut (below it). -/
def D3 (C : Ctx n) (z : Point n) : Prop :=
  ∃ i : Fin C.L, C.u ≤ (C.row i).val ∧ (C.row i).val + 1 = z.1.val ∧ z.2.val = (C.col i).val

/-- Second flag of an `I`-cell south-east of the cut (right of it). -/
def D4 (C : Ctx n) (z : Point n) : Prop :=
  ∃ i : Fin C.L, C.u ≤ (C.row i).val ∧ z.1.val = (C.row i).val ∧ (C.col i).val + 1 = z.2.val

/-- First flag of a `J`-cell north-east of the cut (above it). -/
def D5 (C : Ctx n) (z : Point n) : Prop :=
  ∃ j : Fin C.D, (C.row2 j).val < C.u ∧ z.1.val + 1 = (C.row2 j).val ∧ z.2.val = (C.col2 j).val

/-- Second flag of a `J`-cell north-east of the cut (right of it). -/
def D6 (C : Ctx n) (z : Point n) : Prop :=
  ∃ j : Fin C.D, (C.row2 j).val < C.u ∧ z.1.val = (C.row2 j).val ∧ (C.col2 j).val + 1 = z.2.val

/-- First flag of a `J`-cell south-west of the cut (below it). -/
def D7 (C : Ctx n) (z : Point n) : Prop :=
  ∃ j : Fin C.D, C.u ≤ (C.row2 j).val ∧ (C.row2 j).val + 1 = z.1.val ∧ z.2.val = (C.col2 j).val

/-- Second flag of a `J`-cell south-west of the cut (left of it). -/
def D8 (C : Ctx n) (z : Point n) : Prop :=
  ∃ j : Fin C.D, C.u ≤ (C.row2 j).val ∧ z.1.val = (C.row2 j).val ∧ z.2.val + 1 = (C.col2 j).val

/-- The corner cell `(u-1, v-1)`. -/
def D9 (C : Ctx n) (z : Point n) : Prop :=
  z.1.val + 1 = C.u ∧ z.2.val + 1 = C.v

/-- The star predicate with all equalities between cells read at the level of their values. -/
def FlagVal (C : Ctx n) (z : Point n) : Prop :=
  D1 C z ∨ D2 C z ∨ D3 C z ∨ D4 C z ∨ D5 C z ∨ D6 C z ∨ D7 C z ∨ D8 C z ∨ D9 C z

/-- The four horizontal (left/right) flags. -/
def Horiz (C : Ctx n) (z : Point n) : Prop := D2 C z ∨ D4 C z ∨ D6 C z ∨ D8 C z

/-- The four vertical (up/down) flags. -/
def Vert (C : Ctx n) (z : Point n) : Prop := D1 C z ∨ D3 C z ∨ D5 C z ∨ D7 C z

/-- The corner cell. -/
def Corner (C : Ctx n) (z : Point n) : Prop := D9 C z

/-- The star predicate of the frozen statement (with `Fin`-equalities between cells). -/
def FlagP (C : Ctx n) (z : Point n) : Prop :=
  (∃ i : Fin C.L, (C.row i).val < C.u ∧ z.1.val + 1 = (C.row i).val ∧ z.2 = C.col i) ∨
  (∃ i : Fin C.L, (C.row i).val < C.u ∧ z.1 = C.row i ∧ z.2.val + 1 = (C.col i).val) ∨
  (∃ i : Fin C.L, C.u ≤ (C.row i).val ∧ (C.row i).val + 1 = z.1.val ∧ z.2 = C.col i) ∨
  (∃ i : Fin C.L, C.u ≤ (C.row i).val ∧ z.1 = C.row i ∧ (C.col i).val + 1 = z.2.val) ∨
  (∃ j : Fin C.D, (C.row2 j).val < C.u ∧ z.1.val + 1 = (C.row2 j).val ∧ z.2 = C.col2 j) ∨
  (∃ j : Fin C.D, (C.row2 j).val < C.u ∧ z.1 = C.row2 j ∧ (C.col2 j).val + 1 = z.2.val) ∨
  (∃ j : Fin C.D, C.u ≤ (C.row2 j).val ∧ (C.row2 j).val + 1 = z.1.val ∧ z.2 = C.col2 j) ∨
  (∃ j : Fin C.D, C.u ≤ (C.row2 j).val ∧ z.1 = C.row2 j ∧ z.2.val + 1 = (C.col2 j).val) ∨
  (z.1.val + 1 = C.u ∧ z.2.val + 1 = C.v)

/-- `FlagP` and `FlagVal` differ only in `Fin`-equality versus equality of values. -/
lemma flagP_iff_flagVal (C : Ctx n) (z : Point n) : FlagP C z ↔ FlagVal C z := by
  simp only [FlagP, FlagVal, D1, D2, D3, D4, D5, D6, D7, D8, D9, Fin.ext_iff]

/-- Every star cell is horizontal, vertical, or the corner. -/
lemma flag_cases {C : Ctx n} {z : Point n} (hz : FlagVal C z) :
    Horiz C z ∨ Vert C z ∨ Corner C z := by
  simp only [FlagVal, Horiz, Vert, Corner] at hz ⊢
  rcases hz with h | h | h | h | h | h | h | h | h
  · exact Or.inr (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr h)

/-! ### Two vertical flags in one row are the same cell -/

lemma vert_vert_eq {C : Ctx n} {z z' : Point n} (hz : Vert C z) (hz' : Vert C z')
    (hrow : z.1.val = z'.1.val) : z = z' := by
  simp only [Vert, D1, D3, D5, D7] at hz hz'
  rcases hz with ⟨i, hiu, h1, h2⟩ | ⟨i, hge, h1, h2⟩ | ⟨j, hju, h1, h2⟩ | ⟨j, hge, h1, h2⟩
  · rcases hz' with ⟨i', hiu', h1', h2'⟩ | ⟨i', hge', h1', h2'⟩ | ⟨j', hju', h1', h2'⟩ |
      ⟨j', hge', h1', h2'⟩
    · -- D1, D1
      have hii : i = i' := C.row_injective (Fin.ext (by omega))
      subst hii
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · -- D1, D3 : the cut would have to lie both above and below itself
      exfalso
      omega
    · -- D1, D5 : two cells of the two chains in one row
      exfalso
      exact C.row_I_ne_J i j' (Fin.ext (by omega))
    · -- D1, D7 : the cut would have to lie both above and below itself
      exfalso
      omega
  · rcases hz' with ⟨i', hiu', h1', h2'⟩ | ⟨i', hge', h1', h2'⟩ | ⟨j', hju', h1', h2'⟩ |
      ⟨j', hge', h1', h2'⟩
    · -- D3, D1
      exfalso
      omega
    · -- D3, D3
      have hii : i = i' := C.row_injective (Fin.ext (by omega))
      subst hii
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · -- D3, D5
      exfalso
      omega
    · -- D3, D7 : two cells of the two chains in one row
      exfalso
      exact C.row_I_ne_J i j' (Fin.ext (by omega))
  · rcases hz' with ⟨i', hiu', h1', h2'⟩ | ⟨i', hge', h1', h2'⟩ | ⟨j', hju', h1', h2'⟩ |
      ⟨j', hge', h1', h2'⟩
    · -- D5, D1 : two cells of the two chains in one row
      exfalso
      exact C.row_I_ne_J i' j (Fin.ext (by omega))
    · -- D5, D3
      exfalso
      omega
    · -- D5, D5
      have hjj : j = j' := C.row2_injective (Fin.ext (by omega))
      subst hjj
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · -- D5, D7
      exfalso
      omega
  · rcases hz' with ⟨i', hiu', h1', h2'⟩ | ⟨i', hge', h1', h2'⟩ | ⟨j', hju', h1', h2'⟩ |
      ⟨j', hge', h1', h2'⟩
    · -- D7, D1
      exfalso
      omega
    · -- D7, D3 : two cells of the two chains in one row
      exfalso
      exact C.row_I_ne_J i' j (Fin.ext (by omega))
    · -- D7, D5
      exfalso
      omega
    · -- D7, D7
      have hjj : j = j' := C.row2_injective (Fin.ext (by omega))
      subst hjj
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-! ### The corner cannot share its row with a vertical flag, and is alone in its row -/

lemma corner_corner {C : Ctx n} {z z' : Point n} (hz : Corner C z) (hz' : Corner C z')
    (hrow : z.1.val = z'.1.val) : z = z' := by
  simp only [Corner, D9] at hz hz'
  obtain ⟨h1, h2⟩ := hz
  obtain ⟨h1', h2'⟩ := hz'
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

lemma corner_vert_false {C : Ctx n} {z z' : Point n} (hz : Corner C z) (hz' : Vert C z')
    (hrow : z.1.val = z'.1.val) : False := by
  simp only [Corner, D9] at hz
  simp only [Vert, D1, D3, D5, D7] at hz'
  obtain ⟨h1, h2⟩ := hz
  rcases hz' with ⟨i', hiu', h1', h2'⟩ | ⟨i', hge', h1', h2'⟩ | ⟨j', hju', h1', h2'⟩ |
    ⟨j', hge', h1', h2'⟩
  · omega
  · omega
  · omega
  · omega

/-! ### A horizontal flag and any other star cell in its row are separated -/

lemma horiz_sep {C : Ctx n} {z z' : Point n} (hz : Horiz C z) (hz' : FlagVal C z')
    (hne : z ≠ z') (hrow : z.1.val = z'.1.val) :
    ∃ b ∈ C.B, Submission.Lib.Fooling.BetweenBox z z' b := by
  simp only [Horiz, D2, D4, D6, D8] at hz
  simp only [FlagVal, D1, D2, D3, D4, D5, D6, D7, D8, D9] at hz'
  rcases hz with ⟨i, hiu, h1, h2⟩ | ⟨i, hge, h1, h2⟩ | ⟨j, hju, h1, h2⟩ | ⟨j, hge, h1, h2⟩
  · -- `z` is the left flag of an `I`-cell north-west of the cut
    have hiv : (C.col i).val < C.v := C.col_lt_v_of_row_lt hiu
    rcases hz' with ⟨i', hiu', h1', h2'⟩ | ⟨i', hiu', h1', h2'⟩ | ⟨i', hge', h1', h2'⟩ |
      ⟨i', hge', h1', h2'⟩ | ⟨j', hju', h1', h2'⟩ | ⟨j', hju', h1', h2'⟩ |
      ⟨j', hge', h1', h2'⟩ | ⟨j', hge', h1', h2'⟩ | ⟨h1', h2'⟩
    · -- D1 : same chain, the next cell of the chain is the witness
      have hrowlt : (C.row i).val < (C.row i').val := by omega
      have hcol : (C.col i).val < (C.col i').val :=
        (C.col_val_lt_iff i i').mpr ((C.row_val_lt_iff i i').mp hrowlt)
      exact ⟨(C.row i, C.col i), C.hmem i, by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- D2 : both cells are the left flag of two `I`-cells in the same row
      exfalso
      have hii : i = i' := C.row_injective (Fin.ext (by omega))
      subst hii
      exact hne (Prod.ext (Fin.ext hrow) (Fin.ext (by omega)))
    · -- D3 : the cut is above `row i` and below `row i' = row i`
      exfalso
      omega
    · -- D4 : an `I`-cell would be both north-west and south-east of the cut
      exfalso
      omega
    · -- D5 : a `J`-cell lies on the same row as `z'`'s source and between the columns
      have hvj : C.v ≤ (C.col2 j').val := C.v_le_col2_of_row2_lt (by omega)
      exact ⟨(C.row i, C.col i), C.hmem i, by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- D6 : two cells of the two chains in one row
      exfalso
      exact C.row_I_ne_J i j' (Fin.ext (by omega))
    · -- D7 : the cut is above `row i` and below `row2 j' = row i - 1`
      exfalso
      omega
    · -- D8 : two cells of the two chains in one row
      exfalso
      exact C.row_I_ne_J i j' (Fin.ext (by omega))
    · -- D9 : the corner is right of `z` and left of the cut
      exact ⟨(C.row i, C.col i), C.hmem i, by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
  · -- `z` is the right flag of an `I`-cell south-east of the cut
    have hiv : C.v ≤ (C.col i).val := C.v_le_col_of_u_le_row hge
    rcases hz' with ⟨i', hiu', h1', h2'⟩ | ⟨i', hiu', h1', h2'⟩ | ⟨i', hge', h1', h2'⟩ |
      ⟨i', hge', h1', h2'⟩ | ⟨j', hju', h1', h2'⟩ | ⟨j', hju', h1', h2'⟩ |
      ⟨j', hge', h1', h2'⟩ | ⟨j', hge', h1', h2'⟩ | ⟨h1', h2'⟩
    · -- D1 : an `I`-cell would be both south-east and north-west of the cut
      exfalso
      omega
    · -- D2 : an `I`-cell would be both south-east and north-west of the cut
      exfalso
      omega
    · -- D3 : same chain, the previous cell of the chain is the witness
      have hrowlt : (C.row i').val < (C.row i).val := by omega
      have hcol : (C.col i').val < (C.col i).val :=
        (C.col_val_lt_iff i' i).mpr ((C.row_val_lt_iff i' i).mp hrowlt)
      exact ⟨(C.row i, C.col i), C.hmem i, by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- D4 : both cells are the right flag of two `I`-cells in the same row
      exfalso
      have hii : i = i' := C.row_injective (Fin.ext (by omega))
      subst hii
      exact hne (Prod.ext (Fin.ext hrow) (Fin.ext (by omega)))
    · -- D5 : an `I`-cell would be both south-east and north-west of the cut
      exfalso
      omega
    · -- D6 : two cells of the two chains in one row
      exfalso
      exact C.row_I_ne_J i j' (Fin.ext (by omega))
    · -- D7 : the `J`-cell left of the cut lies left of `z`'s source
      have hjv : (C.col2 j').val < C.v := C.col2_lt_v_of_u_le_row2 hge'
      exact ⟨(C.row i, C.col i), C.hmem i, by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- D8 : two cells of the two chains in one row
      exfalso
      exact C.row_I_ne_J i j' (Fin.ext (by omega))
    · -- D9 : the corner is left of the cut, below `row i`
      exfalso
      omega
  · -- `z` is the right flag of a `J`-cell north-east of the cut
    have hvj : C.v ≤ (C.col2 j).val := C.v_le_col2_of_row2_lt hju
    rcases hz' with ⟨i', hiu', h1', h2'⟩ | ⟨i', hiu', h1', h2'⟩ | ⟨i', hge', h1', h2'⟩ |
      ⟨i', hge', h1', h2'⟩ | ⟨j', hju', h1', h2'⟩ | ⟨j', hju', h1', h2'⟩ |
      ⟨j', hge', h1', h2'⟩ | ⟨j', hge', h1', h2'⟩ | ⟨h1', h2'⟩
    · -- D1 : the `I`-cell left of the cut lies left of `z`'s source
      have hiv' : (C.col i').val < C.v := C.col_lt_v_of_row_lt hiu'
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- D2 : two cells of the two chains in one row
      exfalso
      exact C.row_I_ne_J i' j (Fin.ext (by omega))
    · -- D3 : the cut is above `row2 j` and below `row i' = row2 j - 1`
      exfalso
      omega
    · -- D4 : two cells of the two chains in one row
      exfalso
      exact C.row_I_ne_J i' j (Fin.ext (by omega))
    · -- D5 : same chain, the next cell of the chain is the witness
      have hjlt : j.val < j'.val := (C.row2_val_lt_iff j j').mp (by omega)
      have hcol2 : (C.col2 j').val < (C.col2 j).val := (C.col2_val_lt_iff j j').mpr hjlt
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- D6 : both cells are the right flag of two `J`-cells in the same row
      exfalso
      have hjj : j = j' := C.row2_injective (Fin.ext (by omega))
      subst hjj
      exact hne (Prod.ext (Fin.ext hrow) (Fin.ext (by omega)))
    · -- D7 : the cut is above `row2 j` and below `row2 j' = row2 j - 1`
      exfalso
      omega
    · -- D8 : a `J`-cell would be both north-east and south-west of the cut
      exfalso
      omega
    · -- D9 : the corner is left of the cut, below `row2 j`
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
  · -- `z` is the left flag of a `J`-cell south-west of the cut
    have hjv : (C.col2 j).val < C.v := C.col2_lt_v_of_u_le_row2 hge
    rcases hz' with ⟨i', hiu', h1', h2'⟩ | ⟨i', hiu', h1', h2'⟩ | ⟨i', hge', h1', h2'⟩ |
      ⟨i', hge', h1', h2'⟩ | ⟨j', hju', h1', h2'⟩ | ⟨j', hju', h1', h2'⟩ |
      ⟨j', hge', h1', h2'⟩ | ⟨j', hge', h1', h2'⟩ | ⟨h1', h2'⟩
    · -- D1 : an `I`-cell would be both north-west and south-east of the cut
      exfalso
      omega
    · -- D2 : two cells of the two chains in one row
      exfalso
      exact C.row_I_ne_J i' j (Fin.ext (by omega))
    · -- D3 : the `I`-cell right of the cut lies right of `z`'s source
      have hiv' : C.v ≤ (C.col i').val := C.v_le_col_of_u_le_row hge'
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- D4 : two cells of the two chains in one row
      exfalso
      exact C.row_I_ne_J i' j (Fin.ext (by omega))
    · -- D5 : a `J`-cell would be both south-west and north-east of the cut
      exfalso
      omega
    · -- D6 : a `J`-cell would be both south-west and north-east of the cut
      exfalso
      omega
    · -- D7 : same chain, the previous cell of the chain is the witness
      have hjlt : j'.val < j.val := (C.row2_val_lt_iff j' j).mp (by omega)
      have hcol2 : (C.col2 j).val < (C.col2 j').val := (C.col2_val_lt_iff j' j).mpr hjlt
      exact ⟨(C.row2 j, C.col2 j), C.hmem2 j, by
        simp only [Submission.Lib.Fooling.BetweenBox]; omega⟩
    · -- D8 : both cells are the left flag of two `J`-cells in the same row
      exfalso
      have hjj : j = j' := C.row2_injective (Fin.ext (by omega))
      subst hjj
      exact hne (Prod.ext (Fin.ext hrow) (Fin.ext (by omega)))
    · -- D9 : the cut is below `row2 j` and above `row2 j + 1 = u`
      exfalso
      omega

/-! ### Same-row separation of the star -/

lemma sep {C : Ctx n} {z z' : Point n} (hz : FlagVal C z) (hz' : FlagVal C z')
    (hne : z ≠ z') (hrow : z.1.val = z'.1.val) :
    ∃ b ∈ C.B, Submission.Lib.Fooling.BetweenBox z z' b := by
  have hzc : Horiz C z ∨ Vert C z ∨ Corner C z := flag_cases hz
  have hz'c : Horiz C z' ∨ Vert C z' ∨ Corner C z' := flag_cases hz'
  rcases hzc with hzh | hzv | hzk
  · exact horiz_sep hzh hz' hne hrow
  · rcases hz'c with hz'h | hz'v | hz'k
    · obtain ⟨b, hb, hbox⟩ := horiz_sep hz'h hz hne.symm hrow.symm
      exact ⟨b, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩
    · exact absurd (vert_vert_eq hzv hz'v hrow) hne
    · exact absurd (corner_vert_false hz'k hzv hrow.symm) (not_false)
  · rcases hz'c with hz'h | hz'v | hz'k
    · obtain ⟨b, hb, hbox⟩ := horiz_sep hz'h hz hne.symm hrow.symm
      exact ⟨b, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩
    · exact absurd (corner_vert_false hzk hz'v hrow) (not_false)
    · exact absurd (corner_corner hzk hz'k hrow) hne

end Submission.Obl.FoolingSlack3LD5__sep_row
