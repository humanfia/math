import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackOne__rigid_counts_dec.Insert
import Submission.Obl.SlackTwo__meet.Insert
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

/-!
# `Submission.FoolingSlackMore.rigid_top_dec_cut`

Admissible cut for two disjoint chains: given a permutation board, an increasing chain `I` of
length `L`, a decreasing chain `J` of length `D`, both of maximal length and disjoint, with
`L + D < n - 2`, there are `1 ≤ u, v ≤ n - 1` such that every `I`-cell satisfies
`row < u ↔ col < v` and every `J`-cell satisfies `row < u ↔ v ≤ col`.

The construction is the counting argument of the parent's proof.  With

* `A i = #{j : row2 j < row i}` (J-cells above `x_i`),
* `B i = #{j : col i < col2 j}` (J-cells right of `x_i`),
* `C j = #{i : row i < row2 j}` (I-cells above `y_j`),
* `Dc j = #{i : col i < col2 j}` (I-cells left of `y_j`),

and the signed quantities `d i = A i - B i`, `e j = Dc j - C j`, one takes
`u = 1 + max` of the rows of the cells with `d i < 0` (I) or `e j > 0` (J), and
`v = 1 + max` of the columns of the cells with `d i < 0` (I) or `e j < 0` (J).
The four quadrant comparisons (a positive cell is above a negative one, the left set is
left of the rest) make `(u,v)` an admissible cut.
-/

namespace Submission.Obl.FoolingSlackMore__rigid_top_dec_cut

open Finset

/-- The hypotheses of the cut lemma, packaged: a permutation board, a maximal increasing
chain, a maximal decreasing chain, disjoint from it. -/
structure CutSetup (n : ℕ) where
  hn : 2 ≤ n
  black : Finset (Imo2025P6.Point n)
  L : ℕ
  D : ℕ
  row : Fin L → Fin n
  col : Fin L → Fin n
  row2 : Fin D → Fin n
  col2 : Fin D → Fin n
  hcard : black.card = n
  hrow : ∀ p ∈ black, ∀ q ∈ black, p.1.val = q.1.val → p = q
  hcol : ∀ p ∈ black, ∀ q ∈ black, p.2.val = q.2.val → p = q
  hI : ∀ i : Fin L, (row i, col i) ∈ black
  hIrow : ∀ i j : Fin L, i < j → row i < row j
  hIcol : ∀ i j : Fin L, i < j → col i < col j
  hJ : ∀ j : Fin D, (row2 j, col2 j) ∈ black
  hJrow : ∀ i j : Fin D, i < j → row2 i < row2 j
  hJcol : ∀ i j : Fin D, i < j → col2 j < col2 i
  hLmax : ∀ (L' : ℕ) (row' col' : Fin L' → Fin n),
      (∀ i : Fin L', (row' i, col' i) ∈ black) →
      (∀ i j : Fin L', i < j → row' i < row' j) →
      (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L
  hDmax : ∀ (D' : ℕ) (row' col' : Fin D' → Fin n),
      (∀ i : Fin D', (row' i, col' i) ∈ black) →
      (∀ i j : Fin D', i < j → row' i < row' j) →
      (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D
  hdisj : ∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)

namespace CutSetup

variable {n : ℕ} (c : CutSetup n)

/-! ## Basic separation of the two chains -/

lemma row_ne (i : Fin c.L) (j : Fin c.D) : c.row i ≠ c.row2 j := by
  intro h
  exact c.hdisj i j (c.hrow (c.row i, c.col i) (c.hI i) (c.row2 j, c.col2 j) (c.hJ j)
    (by simpa using congrArg Fin.val h))

lemma col_ne (i : Fin c.L) (j : Fin c.D) : c.col i ≠ c.col2 j := by
  intro h
  exact c.hdisj i j (c.hcol (c.row i, c.col i) (c.hI i) (c.row2 j, c.col2 j) (c.hJ j)
    (by simpa using congrArg Fin.val h))

/-! ## Monotonicity of the chain functions -/

lemma row_mono {i j : Fin c.L} (h : i ≤ j) : c.row i ≤ c.row j := by
  rcases lt_or_eq_of_le h with h' | rfl
  · exact le_of_lt (c.hIrow i j h')
  · exact le_rfl

lemma col_mono {i j : Fin c.L} (h : i ≤ j) : c.col i ≤ c.col j := by
  rcases lt_or_eq_of_le h with h' | rfl
  · exact le_of_lt (c.hIcol i j h')
  · exact le_rfl

lemma row2_mono {i j : Fin c.D} (h : i ≤ j) : c.row2 i ≤ c.row2 j := by
  rcases lt_or_eq_of_le h with h' | rfl
  · exact le_of_lt (c.hJrow i j h')
  · exact le_rfl

lemma col2_anti {i j : Fin c.D} (h : i ≤ j) : c.col2 j ≤ c.col2 i := by
  rcases lt_or_eq_of_le h with h' | rfl
  · exact le_of_lt (c.hJcol i j h')
  · exact le_rfl

/-! ## The four counting functions -/

/-- `A i = #{j : row2 j < row i}`: the number of `J`-cells above `x_i`. -/
def A (i : Fin c.L) : ℕ :=
  (univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val)).card

/-- `B i = #{j : col i < col2 j}`: the number of `J`-cells right of `x_i`. -/
def B (i : Fin c.L) : ℕ :=
  (univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val)).card

/-- `C j = #{i : row i < row2 j}`: the number of `I`-cells above `y_j`. -/
def C (j : Fin c.D) : ℕ :=
  (univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val)).card

/-- `Dc j = #{i : col i < col2 j}`: the number of `I`-cells left of `y_j`. -/
def Dc (j : Fin c.D) : ℕ :=
  (univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val)).card

/-- `d i = A i - B i`. -/
def d (i : Fin c.L) : ℤ := (c.A i : ℤ) - (c.B i : ℤ)

/-- `e j = Dc j - C j`. -/
def e (j : Fin c.D) : ℤ := (c.Dc j : ℤ) - (c.C j : ℤ)

lemma A_le (i : Fin c.L) : c.A i ≤ c.D := by
  rw [A]
  simpa using Finset.card_le_univ
    (univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val))

lemma B_le (i : Fin c.L) : c.B i ≤ c.D := by
  rw [B]
  simpa using Finset.card_le_univ
    (univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val))

lemma C_le (j : Fin c.D) : c.C j ≤ c.L := by
  rw [C]
  simpa using Finset.card_le_univ
    (univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val))

lemma Dc_le (j : Fin c.D) : c.Dc j ≤ c.L := by
  rw [Dc]
  simpa using Finset.card_le_univ
    (univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val))

/-! ## The counting sets are initial segments, and the index characterisations -/

lemma filter_row2_lt_row (i : Fin c.L) :
    (univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val))
      = univ.filter (fun j : Fin c.D => j.val < c.A i) := by
  apply Submission.Obl.SlackTwo__meet.downward_closed_eq_prefix
  intro j hj j' hj'
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact lt_trans (c.hJrow j' j hj') hj

/-- `row2 j < row i ↔ j < A i`. -/
lemma row2_lt_iff (i : Fin c.L) (j : Fin c.D) : c.row2 j < c.row i ↔ j.val < c.A i := by
  have h := congrArg (fun s : Finset (Fin c.D) => j ∈ s) (c.filter_row2_lt_row i)
  simpa using h

lemma filter_col_lt_col2 (i : Fin c.L) :
    (univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val))
      = univ.filter (fun j : Fin c.D => j.val < c.B i) := by
  apply Submission.Obl.SlackTwo__meet.downward_closed_eq_prefix
  intro j hj j' hj'
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact lt_trans hj (c.hJcol j' j hj')

/-- `col i < col2 j ↔ j < B i`. -/
lemma col_lt_iff_J (i : Fin c.L) (j : Fin c.D) : c.col i < c.col2 j ↔ j.val < c.B i := by
  have h := congrArg (fun s : Finset (Fin c.D) => j ∈ s) (c.filter_col_lt_col2 i)
  simpa using h

lemma filter_row_lt_row2 (j : Fin c.D) :
    (univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val))
      = univ.filter (fun i : Fin c.L => i.val < c.C j) := by
  apply Submission.Obl.SlackTwo__meet.downward_closed_eq_prefix
  intro i hi i' hi'
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact lt_trans (c.hIrow i' i hi') hi

/-- `row i < row2 j ↔ i < C j`. -/
lemma row_lt_iff_I (i : Fin c.L) (j : Fin c.D) : c.row i < c.row2 j ↔ i.val < c.C j := by
  have h := congrArg (fun s : Finset (Fin c.L) => i ∈ s) (c.filter_row_lt_row2 j)
  simpa using h

lemma filter_col_lt_col2_I (j : Fin c.D) :
    (univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val))
      = univ.filter (fun i : Fin c.L => i.val < c.Dc j) := by
  apply Submission.Obl.SlackTwo__meet.downward_closed_eq_prefix
  intro i hi i' hi'
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact lt_trans (c.hIcol i' i hi') hi

/-- `col i < col2 j ↔ i < Dc j`. -/
lemma col_lt_iff_I (i : Fin c.L) (j : Fin c.D) : c.col i < c.col2 j ↔ i.val < c.Dc j := by
  have h := congrArg (fun s : Finset (Fin c.L) => i ∈ s) (c.filter_col_lt_col2_I j)
  simpa using h

/-! ## Monotonicity of `d` and `e` -/

lemma A_mono {i j : Fin c.L} (h : i ≤ j) : c.A i ≤ c.A j := by
  rw [A, A]
  apply Finset.card_le_card
  intro x
  simp only [mem_filter, mem_univ, true_and]
  intro hx
  exact lt_of_lt_of_le hx (c.row_mono h)

lemma B_anti {i j : Fin c.L} (h : i ≤ j) : c.B j ≤ c.B i := by
  rw [B, B]
  apply Finset.card_le_card
  intro x
  simp only [mem_filter, mem_univ, true_and]
  intro hx
  exact lt_of_le_of_lt (c.col_mono h) hx

lemma C_mono {i j : Fin c.D} (h : i ≤ j) : c.C i ≤ c.C j := by
  rw [C, C]
  apply Finset.card_le_card
  intro x
  simp only [mem_filter, mem_univ, true_and]
  intro hx
  exact lt_of_lt_of_le hx (c.row2_mono h)

lemma Dc_anti {i j : Fin c.D} (h : i ≤ j) : c.Dc j ≤ c.Dc i := by
  rw [Dc, Dc]
  apply Finset.card_le_card
  intro x
  simp only [mem_filter, mem_univ, true_and]
  intro hx
  exact lt_of_lt_of_le hx (c.col2_anti h)

lemma d_mono {i j : Fin c.L} (h : i ≤ j) : c.d i ≤ c.d j := by
  have hA : (c.A i : ℤ) ≤ (c.A j : ℤ) := by exact_mod_cast c.A_mono h
  have hB : (c.B j : ℤ) ≤ (c.B i : ℤ) := by exact_mod_cast c.B_anti h
  simp only [d]
  omega

lemma e_anti {i j : Fin c.D} (h : i ≤ j) : c.e j ≤ c.e i := by
  have hD : (c.Dc j : ℤ) ≤ (c.Dc i : ℤ) := by exact_mod_cast c.Dc_anti h
  have hC : (c.C i : ℤ) ≤ (c.C j : ℤ) := by exact_mod_cast c.C_mono h
  simp only [e]
  omega

/-! ## Non-vanishing of `d` and `e` (insertion of a cell into the other chain) -/

/-- If `d i = 0`, the cell `x_i` can be inserted into the decreasing chain `J`, making it
longer; this contradicts the maximality of `D`. -/
lemma d_ne_zero (i : Fin c.L) : c.d i ≠ 0 := by
  intro hd
  have hAB : c.A i = c.B i := by
    have hz : (c.A i : ℤ) = (c.B i : ℤ) := by
      simp only [d] at hd
      omega
    exact_mod_cast hz
  have hAlt : c.A i < c.D + 1 := by have := c.A_le i; omega
  obtain ⟨hrowmono, hcolmono⟩ :=
    Submission.Obl.FoolingSlackOne__rigid_counts_dec.dec_chain_insertNth
      (row := c.row2) (col := c.col2) c.hJrow c.hJcol
      (k := ⟨c.A i, hAlt⟩) (ry := c.row i) (cy := c.col i)
      (by
        intro j hj
        exact (c.row2_lt_iff i j).mpr (by simpa using hj))
      (by
        intro j hj
        have hnot : ¬ (c.row2 j < c.row i) := fun hlt => by
          have hjA : j.val < c.A i := (c.row2_lt_iff i j).mp hlt
          have hAj : c.A i ≤ j.val := by simpa using hj
          omega
        exact lt_of_le_of_ne (le_of_not_gt hnot) (c.row_ne i j))
      (by
        intro j hj
        have hjA : j.val < c.A i := by simpa using hj
        have : j.val < c.B i := by omega
        exact (c.col_lt_iff_J i j).mpr this)
      (by
        intro j hj
        have hnot : ¬ (c.col i < c.col2 j) := fun hlt => by
          have hjB : j.val < c.B i := (c.col_lt_iff_J i j).mp hlt
          have hAj : c.A i ≤ j.val := by simpa using hj
          omega
        exact lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm (c.col_ne i j)))
  have hmem : ∀ t : Fin (c.D + 1),
      (Fin.insertNth (α := fun _ => Fin n) ⟨c.A i, hAlt⟩ (c.row i) c.row2 t,
       Fin.insertNth (α := fun _ => Fin n) ⟨c.A i, hAlt⟩ (c.col i) c.col2 t) ∈ c.black := by
    intro t
    rcases Fin.eq_self_or_eq_succAbove (⟨c.A i, hAlt⟩ : Fin (c.D + 1)) t with rfl | ⟨j, rfl⟩
    · simpa using c.hI i
    · simpa using c.hJ j
  have hres := c.hDmax (c.D + 1)
    (fun t => Fin.insertNth (α := fun _ => Fin n) ⟨c.A i, hAlt⟩ (c.row i) c.row2 t)
    (fun t => Fin.insertNth (α := fun _ => Fin n) ⟨c.A i, hAlt⟩ (c.col i) c.col2 t)
    hmem hrowmono hcolmono
  omega

/-- If `e j = 0`, the cell `y_j` can be inserted into the increasing chain `I`, making it
longer; this contradicts the maximality of `L`. -/
lemma e_ne_zero (j : Fin c.D) : c.e j ≠ 0 := by
  intro he
  have hCD : c.C j = c.Dc j := by
    have hz : (c.Dc j : ℤ) = (c.C j : ℤ) := by
      simp only [e] at he
      omega
    exact_mod_cast hz.symm
  have hClt : c.C j < c.L + 1 := by have := c.C_le j; omega
  obtain ⟨hrowmono, hcolmono⟩ :=
    Submission.Obl.FoolingSlackOne__rigid_counts_dec.inc_chain_insertNth
      (row := c.row) (col := c.col) c.hIrow c.hIcol
      (k := ⟨c.C j, hClt⟩) (ry := c.row2 j) (cy := c.col2 j)
      (by
        intro i hi
        exact (c.row_lt_iff_I i j).mpr (by simpa using hi))
      (by
        intro i hi
        have hnot : ¬ (c.row i < c.row2 j) := fun hlt => by
          have hiC : i.val < c.C j := (c.row_lt_iff_I i j).mp hlt
          have hCi : c.C j ≤ i.val := by simpa using hi
          omega
        exact lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm (c.row_ne i j)))
      (by
        intro i hi
        have hiC : i.val < c.C j := by simpa using hi
        have : i.val < c.Dc j := by omega
        exact (c.col_lt_iff_I i j).mpr this)
      (by
        intro i hi
        have hnot : ¬ (c.col i < c.col2 j) := fun hlt => by
          have hiDc : i.val < c.Dc j := (c.col_lt_iff_I i j).mp hlt
          have hCi : c.C j ≤ i.val := by simpa using hi
          omega
        exact lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm (c.col_ne i j)))
  have hmem : ∀ t : Fin (c.L + 1),
      (Fin.insertNth (α := fun _ => Fin n) ⟨c.C j, hClt⟩ (c.row2 j) c.row t,
       Fin.insertNth (α := fun _ => Fin n) ⟨c.C j, hClt⟩ (c.col2 j) c.col t) ∈ c.black := by
    intro t
    rcases Fin.eq_self_or_eq_succAbove (⟨c.C j, hClt⟩ : Fin (c.L + 1)) t with rfl | ⟨i, rfl⟩
    · simpa using c.hJ j
    · simpa using c.hI i
  have hres := c.hLmax (c.L + 1)
    (fun t => Fin.insertNth (α := fun _ => Fin n) ⟨c.C j, hClt⟩ (c.row2 j) c.row t)
    (fun t => Fin.insertNth (α := fun _ => Fin n) ⟨c.C j, hClt⟩ (c.col2 j) c.col t)
    hmem hrowmono hcolmono
  omega

/-! ## The four quadrant comparisons -/

/-- A `d i > 0` cell and an `e j > 0` cell: the `J`-cell is above the `I`-cell. -/
lemma cmp_pp {i : Fin c.L} {j : Fin c.D} (hi : 0 < c.d i) (hj : 0 < c.e j) :
    c.row2 j < c.row i := by
  by_contra h
  have hrow : c.row i < c.row2 j := lt_of_le_of_ne (le_of_not_gt h) (c.row_ne i j)
  have hiC : i.val < c.C j := (c.row_lt_iff_I i j).mp hrow
  have hCD : c.C j < c.Dc j := by
    simp only [e] at hj
    omega
  have hiDc : i.val < c.Dc j := lt_trans hiC hCD
  have hcol : c.col i < c.col2 j := (c.col_lt_iff_I i j).mpr hiDc
  have hjB : j.val < c.B i := (c.col_lt_iff_J i j).mp hcol
  have hA : c.A i ≤ j.val := by
    by_contra hlt
    push_neg at hlt
    exact absurd ((c.row2_lt_iff i j).mpr hlt) (not_lt.mpr (le_of_lt hrow))
  have hAB : c.A i < c.B i := lt_of_le_of_lt hA hjB
  have : c.d i < 0 := by
    simp only [d]
    omega
  omega

/-- A `d i < 0` cell and an `e j < 0` cell: the `I`-cell is above the `J`-cell. -/
lemma cmp_nn {i : Fin c.L} {j : Fin c.D} (hi : c.d i < 0) (hj : c.e j < 0) :
    c.row i < c.row2 j := by
  by_contra h
  have hrow : c.row2 j < c.row i := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (c.row_ne i j))
  have hjA : j.val < c.A i := (c.row2_lt_iff i j).mp hrow
  have hAB : c.A i < c.B i := by
    simp only [d] at hi
    omega
  have hjB : j.val < c.B i := lt_trans hjA hAB
  have hcol : c.col i < c.col2 j := (c.col_lt_iff_J i j).mpr hjB
  have hiDc : i.val < c.Dc j := (c.col_lt_iff_I i j).mp hcol
  have hDC : c.Dc j < c.C j := by
    simp only [e] at hj
    omega
  have hiC : i.val < c.C j := lt_trans hiDc hDC
  exact absurd ((c.row_lt_iff_I i j).mpr hiC) (not_lt.mpr (le_of_lt hrow))

/-- A `d i < 0` cell and an `e j > 0` cell: the `I`-cell is left of the `J`-cell. -/
lemma cmp_np {i : Fin c.L} {j : Fin c.D} (hi : c.d i < 0) (hj : 0 < c.e j) :
    c.col i < c.col2 j := by
  by_contra h
  have hcol : c.col2 j < c.col i := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (c.col_ne i j))
  have hBj : ¬ (j.val < c.B i) := fun hlt =>
    absurd ((c.col_lt_iff_J i j).mpr hlt) (not_lt.mpr (le_of_lt hcol))
  have hAB : c.A i < c.B i := by
    simp only [d] at hi
    omega
  have hAj : ¬ (j.val < c.A i) := fun hlt => hBj (lt_trans hlt hAB)
  have hrow : c.row i < c.row2 j := by
    have hnot : ¬ (c.row2 j < c.row i) := fun hlt => hAj ((c.row2_lt_iff i j).mp hlt)
    exact lt_of_le_of_ne (le_of_not_gt hnot) (c.row_ne i j)
  have hiC : i.val < c.C j := (c.row_lt_iff_I i j).mp hrow
  have hCD : c.C j < c.Dc j := by
    simp only [e] at hj
    omega
  have hiDc : i.val < c.Dc j := lt_trans hiC hCD
  exact absurd ((c.col_lt_iff_I i j).mpr hiDc) (not_lt.mpr (le_of_lt hcol))

/-- A `d i > 0` cell and an `e j < 0` cell: the `J`-cell is left of the `I`-cell. -/
lemma cmp_pn {i : Fin c.L} {j : Fin c.D} (hi : 0 < c.d i) (hj : c.e j < 0) :
    c.col2 j < c.col i := by
  by_contra h
  have hcol : c.col i < c.col2 j := lt_of_le_of_ne (le_of_not_gt h) (c.col_ne i j)
  have hjB : j.val < c.B i := (c.col_lt_iff_J i j).mp hcol
  have hBA : c.B i < c.A i := by
    simp only [d] at hi
    omega
  have hjA : j.val < c.A i := lt_trans hjB hBA
  have hrow : c.row2 j < c.row i := (c.row2_lt_iff i j).mpr hjA
  have hiDc : i.val < c.Dc j := (c.col_lt_iff_I i j).mp hcol
  have hDC : c.Dc j < c.C j := by
    simp only [e] at hj
    omega
  have hiC : i.val < c.C j := lt_trans hiDc hDC
  exact absurd ((c.row_lt_iff_I i j).mpr hiC) (not_lt.mpr (le_of_lt hrow))

/-! ## The sets defining the cut -/

/-- The `I`-cells with `d i < 0`. -/
def posI : Finset (Fin c.L) := univ.filter (fun i => c.d i < 0)

/-- The `J`-cells with `0 < e j`. -/
def posJ : Finset (Fin c.D) := univ.filter (fun j => 0 < c.e j)

/-- The `J`-cells with `e j < 0`. -/
def negJ : Finset (Fin c.D) := univ.filter (fun j => c.e j < 0)

/-- The rows of the positive cells (`d i < 0` on `I`, `e j > 0` on `J`). -/
def posRows : Finset ℕ :=
  c.posI.image (fun i => (c.row i).val) ∪ c.posJ.image (fun j => (c.row2 j).val)

/-- The columns of the left cells (`d i < 0` on `I`, `e j < 0` on `J`). -/
def leftCols : Finset ℕ :=
  c.posI.image (fun i => (c.col i).val) ∪ c.negJ.image (fun j => (c.col2 j).val)

/-- The cut row: one more than the largest row of a positive cell. -/
def u : ℕ := c.posRows.sup id + 1

/-- The cut column: one more than the largest column of a left cell. -/
def v : ℕ := c.leftCols.sup id + 1

lemma mem_posRows {r : ℕ} :
    r ∈ c.posRows ↔
      (∃ i : Fin c.L, c.d i < 0 ∧ (c.row i).val = r) ∨
      (∃ j : Fin c.D, 0 < c.e j ∧ (c.row2 j).val = r) := by
  simp [posRows, posI, posJ]

lemma mem_leftCols {r : ℕ} :
    r ∈ c.leftCols ↔
      (∃ i : Fin c.L, c.d i < 0 ∧ (c.col i).val = r) ∨
      (∃ j : Fin c.D, c.e j < 0 ∧ (c.col2 j).val = r) := by
  simp [leftCols, posI, negJ]

lemma posRow_mem {i : Fin c.L} (hi : c.d i < 0) : (c.row i).val ∈ c.posRows :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, by simp [posI, hi], rfl⟩)

lemma posRowJ_mem {j : Fin c.D} (hj : 0 < c.e j) : (c.row2 j).val ∈ c.posRows :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, by simp [posJ, hj], rfl⟩)

lemma leftCol_mem {i : Fin c.L} (hi : c.d i < 0) : (c.col i).val ∈ c.leftCols :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, by simp [posI, hi], rfl⟩)

lemma leftColJ_mem {j : Fin c.D} (hj : c.e j < 0) : (c.col2 j).val ∈ c.leftCols :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, by simp [negJ, hj], rfl⟩)

/-! ## Range of the cut -/

/-- A positive `I`-cell cannot be in the last row. -/
lemma pos_row_lt_last {i : Fin c.L} (hi : c.d i < 0) : (c.row i).val < n - 1 := by
  have hAB : c.A i < c.B i := by
    simp only [d] at hi
    omega
  have hAlt : c.A i < c.D := lt_of_lt_of_le hAB (c.B_le i)
  let j : Fin c.D := ⟨c.A i, hAlt⟩
  have hjB : j.val < c.B i := hAB
  have hcol : c.col i < c.col2 j := (c.col_lt_iff_J i j).mpr hjB
  have hjA : ¬ (j.val < c.A i) := by
    show ¬ (c.A i < c.A i)
    omega
  have hnot : ¬ (c.row2 j < c.row i) := fun hlt => hjA ((c.row2_lt_iff i j).mp hlt)
  have hrow : c.row i < c.row2 j := lt_of_le_of_ne (le_of_not_gt hnot) (c.row_ne i j)
  have hlt : (c.row i).val < (c.row2 j).val := hrow
  have := (c.row2 j).isLt
  omega

/-- A positive `J`-cell cannot be in the last row. -/
lemma pos_row2_lt_last {j : Fin c.D} (hj : 0 < c.e j) : (c.row2 j).val < n - 1 := by
  have hCD : c.C j < c.Dc j := by
    simp only [e] at hj
    omega
  have hClt : c.C j < c.L := lt_of_lt_of_le hCD (c.Dc_le j)
  let i : Fin c.L := ⟨c.C j, hClt⟩
  have hiDc : i.val < c.Dc j := hCD
  have hcol : c.col i < c.col2 j := (c.col_lt_iff_I i j).mpr hiDc
  have hiC : ¬ (i.val < c.C j) := by
    show ¬ (c.C j < c.C j)
    omega
  have hnot : ¬ (c.row i < c.row2 j) := fun hlt => hiC ((c.row_lt_iff_I i j).mp hlt)
  have hrow : c.row2 j < c.row i := lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm (c.row_ne i j))
  have hlt : (c.row2 j).val < (c.row i).val := hrow
  have := (c.row i).isLt
  omega

/-- A left `I`-cell cannot be in the last column. -/
lemma left_col_lt_last {i : Fin c.L} (hi : c.d i < 0) : (c.col i).val < n - 1 := by
  have hAB : c.A i < c.B i := by
    simp only [d] at hi
    omega
  have hAlt : c.A i < c.D := lt_of_lt_of_le hAB (c.B_le i)
  let j : Fin c.D := ⟨c.A i, hAlt⟩
  have hjB : j.val < c.B i := hAB
  have hcol : c.col i < c.col2 j := (c.col_lt_iff_J i j).mpr hjB
  have hlt : (c.col i).val < (c.col2 j).val := hcol
  have := (c.col2 j).isLt
  omega

/-- A left `J`-cell cannot be in the last column. -/
lemma left_col2_lt_last {j : Fin c.D} (hj : c.e j < 0) : (c.col2 j).val < n - 1 := by
  have hDC : c.Dc j < c.C j := by
    simp only [e] at hj
    omega
  have hDlt : c.Dc j < c.L := lt_of_lt_of_le hDC (c.C_le j)
  let i : Fin c.L := ⟨c.Dc j, hDlt⟩
  have hiC : i.val < c.C j := hDC
  have hrow : c.row i < c.row2 j := (c.row_lt_iff_I i j).mpr hiC
  have hiDc : ¬ (i.val < c.Dc j) := by
    show ¬ (c.Dc j < c.Dc j)
    omega
  have hnot : ¬ (c.col i < c.col2 j) := fun hlt => hiDc ((c.col_lt_iff_I i j).mp hlt)
  have hcol : c.col2 j < c.col i :=
    lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm (c.col_ne i j))
  have hlt : (c.col2 j).val < (c.col i).val := hcol
  have := (c.col i).isLt
  omega

lemma posRows_sup_lt_last : c.posRows.sup id < n - 1 := by
  have hn2 := c.hn
  rw [Finset.sup_lt_iff (show (⊥ : ℕ) < n - 1 by
    show (0 : ℕ) < n - 1
    omega)]
  intro r hr
  rcases c.mem_posRows.mp hr with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · exact c.pos_row_lt_last hi
  · exact c.pos_row2_lt_last hj

lemma leftCols_sup_lt_last : c.leftCols.sup id < n - 1 := by
  have hn2 := c.hn
  rw [Finset.sup_lt_iff (show (⊥ : ℕ) < n - 1 by
    show (0 : ℕ) < n - 1
    omega)]
  intro r hr
  rcases c.mem_leftCols.mp hr with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · exact c.left_col_lt_last hi
  · exact c.left_col2_lt_last hj

lemma one_le_u : 1 ≤ c.u := by
  unfold u
  omega

lemma u_le : c.u ≤ n - 1 := by
  have := c.posRows_sup_lt_last
  unfold u
  omega

lemma one_le_v : 1 ≤ c.v := by
  unfold v
  omega

lemma v_le : c.v ≤ n - 1 := by
  have := c.leftCols_sup_lt_last
  unfold v
  omega

/-! ## The two cut conditions -/

lemma row_lt_u_iff_dneg (i : Fin c.L) : (c.row i).val < c.u ↔ c.d i < 0 := by
  constructor
  · intro h
    by_contra hneg
    have hpos : 0 < c.d i := by
      rcases lt_trichotomy (c.d i) 0 with h' | h' | h'
      · exact absurd h' hneg
      · exact absurd h' (c.d_ne_zero i)
      · exact h'
    have hrowpos : 0 < (c.row i).val := by
      have hA : 0 < c.A i := by
        simp only [d] at hpos
        omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hA
      simp only [mem_filter, mem_univ, true_and] at hj
      omega
    have hsup : c.posRows.sup id < (c.row i).val := by
      rw [Finset.sup_lt_iff hrowpos]
      intro r hr
      rcases c.mem_posRows.mp hr with ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩
      · have hlt : i'.val < i.val := by
          by_contra hge
          have hle : i ≤ i' := by
            show i.val ≤ i'.val
            omega
          have := c.d_mono hle
          omega
        exact c.hIrow i' i hlt
      · exact c.cmp_pp hpos hj'
    unfold u at h
    omega
  · intro hd
    have hmem : (c.row i).val ∈ c.posRows := c.posRow_mem hd
    have hle : (c.row i).val ≤ c.posRows.sup id := Finset.le_sup (f := id) hmem
    unfold u
    omega

lemma row2_lt_u_iff_epos (j : Fin c.D) : (c.row2 j).val < c.u ↔ 0 < c.e j := by
  constructor
  · intro h
    by_contra hpos
    have hneg : c.e j < 0 := by
      rcases lt_trichotomy (c.e j) 0 with h' | h' | h'
      · exact h'
      · exact absurd h' (c.e_ne_zero j)
      · exact absurd h' hpos
    have hrowpos : 0 < (c.row2 j).val := by
      have hC : 0 < c.C j := by
        simp only [e] at hneg
        omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hC
      simp only [mem_filter, mem_univ, true_and] at hi
      omega
    have hsup : c.posRows.sup id < (c.row2 j).val := by
      rw [Finset.sup_lt_iff hrowpos]
      intro r hr
      rcases c.mem_posRows.mp hr with ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩
      · exact c.cmp_nn hi' hneg
      · have hlt : j'.val < j.val := by
          by_contra hge
          have hle : j ≤ j' := by
            show j.val ≤ j'.val
            omega
          have := c.e_anti hle
          omega
        exact c.hJrow j' j hlt
    unfold u at h
    omega
  · intro he
    have hmem : (c.row2 j).val ∈ c.posRows := c.posRowJ_mem he
    have hle : (c.row2 j).val ≤ c.posRows.sup id := Finset.le_sup (f := id) hmem
    unfold u
    omega

lemma col_lt_v_iff_dneg (i : Fin c.L) : (c.col i).val < c.v ↔ c.d i < 0 := by
  constructor
  · intro h
    by_contra hneg
    have hpos : 0 < c.d i := by
      rcases lt_trichotomy (c.d i) 0 with h' | h' | h'
      · exact absurd h' hneg
      · exact absurd h' (c.d_ne_zero i)
      · exact h'
    have hcolpos : 0 < (c.col i).val := by
      by_contra h0
      have hzero : (c.col i).val = 0 := by omega
      have hB : c.B i = c.D := by
        rw [B]
        have huniv : (univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val)) = univ := by
          apply Finset.eq_univ_of_forall
          intro j
          rw [mem_filter]
          refine ⟨mem_univ j, ?_⟩
          have hne : (c.col i).val ≠ (c.col2 j).val := fun hh => c.col_ne i j (Fin.ext hh)
          omega
        rw [huniv]
        simp
      have hAle := c.A_le i
      simp only [d, hB] at hpos
      omega
    have hsup : c.leftCols.sup id < (c.col i).val := by
      rw [Finset.sup_lt_iff hcolpos]
      intro r hr
      rcases c.mem_leftCols.mp hr with ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩
      · have hlt : i'.val < i.val := by
          by_contra hge
          have hle : i ≤ i' := by
            show i.val ≤ i'.val
            omega
          have := c.d_mono hle
          omega
        exact c.hIcol i' i hlt
      · exact c.cmp_pn hpos hj'
    unfold v at h
    omega
  · intro hd
    have hmem : (c.col i).val ∈ c.leftCols := c.leftCol_mem hd
    have hle : (c.col i).val ≤ c.leftCols.sup id := Finset.le_sup (f := id) hmem
    unfold v
    omega

lemma v_le_col2_iff_epos (j : Fin c.D) : c.v ≤ (c.col2 j).val ↔ 0 < c.e j := by
  constructor
  · intro h
    by_contra hpos
    have hneg : c.e j < 0 := by
      rcases lt_trichotomy (c.e j) 0 with h' | h' | h'
      · exact h'
      · exact absurd h' (c.e_ne_zero j)
      · exact absurd h' hpos
    have hmem : (c.col2 j).val ∈ c.leftCols := c.leftColJ_mem hneg
    have hle : (c.col2 j).val ≤ c.leftCols.sup id := Finset.le_sup (f := id) hmem
    unfold v at h
    omega
  · intro he
    have hcolpos : 0 < (c.col2 j).val := by
      have hDc : 0 < c.Dc j := by
        simp only [e] at he
        omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hDc
      simp only [mem_filter, mem_univ, true_and] at hi
      omega
    have hsup : c.leftCols.sup id < (c.col2 j).val := by
      rw [Finset.sup_lt_iff hcolpos]
      intro r hr
      rcases c.mem_leftCols.mp hr with ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩
      · exact c.cmp_np hi' he
      · have hlt : j.val < j'.val := by
          by_contra hge
          have hle : j' ≤ j := by
            show j'.val ≤ j.val
            omega
          have := c.e_anti hle
          omega
        exact c.hJcol j j' hlt
    unfold v
    omega

end CutSetup

end Submission.Obl.FoolingSlackMore__rigid_top_dec_cut

open Submission.Obl.FoolingSlackMore__rigid_top_dec_cut in
theorem Submission.FoolingSlackMore.rigid_top_dec_cut : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D < n - 2 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → ∃ (u v : ℕ), 1 ≤ u ∧ u ≤ n - 1 ∧ 1 ≤ v ∧ v ≤ n - 1 ∧ (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) ∧ (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) := by
  intro n _ hn2 all_black hcard hrowInj hcolInj L D row col row2 col2
    hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD hdisj
  let c : CutSetup n :=
    { hn := hn2
      black := all_black
      L := L
      D := D
      row := row
      col := col
      row2 := row2
      col2 := col2
      hcard := hcard
      hrow := hrowInj
      hcol := hcolInj
      hI := hI
      hIrow := hIrow
      hIcol := hIcol
      hJ := hJ
      hJrow := hJrow
      hJcol := hJcol
      hLmax := hLmax
      hDmax := hDmax
      hdisj := hdisj }
  refine ⟨c.u, c.v, c.one_le_u, c.u_le, c.one_le_v, c.v_le, ?_, ?_⟩
  · intro i
    exact (c.row_lt_u_iff_dneg i).trans (c.col_lt_v_iff_dneg i).symm
  · intro j
    exact (c.row2_lt_u_iff_epos j).trans (c.v_le_col2_iff_epos j).symm
