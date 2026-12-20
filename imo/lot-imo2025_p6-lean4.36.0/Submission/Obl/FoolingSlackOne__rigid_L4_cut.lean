import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingSlots
import Submission.Obl.FoolingSlackOne__rigid_counts_inc
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackOne.rigid_L4_cut`

Cut lemma for the rigid `L = 4` case: there is a cut `(u,v)` with `1 <= u,v <= n-1` such that
every cell of the increasing chain is northwest or southeast of it, every cell of the
decreasing chain is northeast or southwest of it, and the centre cell `(u-1,v-1)` is white.

The construction is the quadrant construction: with the rank functions

* `A i = #{j : row2 j < row i}` (J-cells above `x_i`),
* `B i = #{j : col i < col2 j}` (J-cells right of `x_i`),
* `C j = #{i : row i < row2 j}` (I-cells above `y_j`),
* `D j = #{i : col i < col2 j}` (I-cells left of `y_j`),

and the signed quantities `d i = A i - B i`, `e j = D j - C j`, one takes

`k = #{i : d i < 0}`, `m = #{j : 0 < e j}`, `u = k + m`, `v = k + (D - m)`.

The paper proof is in `PROOF.md` §1 on `origin/split/s051` (the split's description).
-/

namespace Submission.Obl.FoolingSlackOne__rigid_L4_cut

open Finset Imo2025P6

/-- All the frozen hypotheses of `rigid_L4_cut` except `L = 4`. -/
structure CutData (n : ℕ) where
  hn : 0 < n
  black : Finset (Point n)
  L : ℕ
  D : ℕ
  row : Fin L → Fin n
  col : Fin L → Fin n
  row2 : Fin D → Fin n
  col2 : Fin D → Fin n
  hcard : black.card = n
  hrow : ∀ p ∈ black, ∀ q ∈ black, p.1 = q.1 → p = q
  hcol : ∀ p ∈ black, ∀ q ∈ black, p.2 = q.2 → p = q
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
  hsum : L + D = n
  hcover : ∀ x ∈ black,
      (∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x)
  hess : ∀ x ∈ black, ¬ (
      (∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n),
        (∀ i : Fin L, (row' i, col' i) ∈ black) ∧
        (∀ i j : Fin L, i < j → row' i < row' j) ∧
        (∀ i j : Fin L, i < j → col' i < col' j) ∧
        (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧
      (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n),
        (∀ i : Fin D, (row' i, col' i) ∈ black) ∧
        (∀ i j : Fin D, i < j → row' i < row' j) ∧
        (∀ i j : Fin D, i < j → col' j < col' i) ∧
        (∀ i : Fin D, (row' i, col' i) ≠ x)))

namespace CutData

variable {n : ℕ} (c : CutData n)

/-- The set of cells of the increasing chain. -/
def I : Finset (Point n) := univ.image (fun i : Fin c.L => (c.row i, c.col i))

/-- The set of cells of the decreasing chain. -/
def J : Finset (Point n) := univ.image (fun j : Fin c.D => (c.row2 j, c.col2 j))

@[simp] lemma mem_I {x : Point n} : x ∈ c.I ↔ ∃ i : Fin c.L, (c.row i, c.col i) = x := by
  simp [I]

@[simp] lemma mem_J {x : Point n} : x ∈ c.J ↔ ∃ j : Fin c.D, (c.row2 j, c.col2 j) = x := by
  simp [J]

lemma row_inj : Function.Injective (fun i : Fin c.L => (c.row i, c.col i)) := by
  intro i j h
  have h1 : c.row i = c.row j := congrArg Prod.fst h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h1 (ne_of_lt (c.hIrow i j hlt))
  · exact heq
  · exact absurd h1 (ne_of_gt (c.hIrow j i hgt))

lemma row2_inj : Function.Injective (fun j : Fin c.D => (c.row2 j, c.col2 j)) := by
  intro i j h
  have h1 : c.row2 i = c.row2 j := congrArg Prod.fst h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h1 (ne_of_lt (c.hJrow i j hlt))
  · exact heq
  · exact absurd h1 (ne_of_gt (c.hJrow j i hgt))

lemma I_card : c.I.card = c.L := by
  rw [I, Finset.card_image_of_injOn (fun i _ j _ h => c.row_inj h), Finset.card_univ]
  simp

lemma J_card : c.J.card = c.D := by
  rw [J, Finset.card_image_of_injOn (fun i _ j _ h => c.row2_inj h), Finset.card_univ]
  simp

lemma union_eq : c.black = c.I ∪ c.J := by
  apply Subset.antisymm
  · intro x hx
    rcases c.hcover x hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Finset.mem_union_left _ (c.mem_I.mpr ⟨i, rfl⟩)
    · exact Finset.mem_union_right _ (c.mem_J.mpr ⟨j, rfl⟩)
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, -, rfl⟩ := c.mem_I.mp hx
      exact c.hI i
    · obtain ⟨j, -, rfl⟩ := c.mem_J.mp hx
      exact c.hJ j

lemma inter_card_zero : (c.I ∩ c.J).card = 0 := by
  have h := Finset.card_union_add_card_inter c.I c.J
  rw [← c.union_eq, c.hcard, c.I_card, c.J_card, c.hsum] at h
  omega

lemma disjoint : Disjoint c.I c.J := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  exact c.inter_card_zero

lemma I_ne_J (i : Fin c.L) (j : Fin c.D) : (c.row i, c.col i) ≠ (c.row2 j, c.col2 j) := by
  intro h
  have hm : (c.row i, c.col i) ∈ c.I ∩ c.J := by
    refine Finset.mem_inter.mpr ⟨?_, ?_⟩
    · exact c.mem_I.mpr ⟨i, rfl⟩
    · rw [h]; exact c.mem_J.mpr ⟨j, rfl⟩
  rw [Finset.disjoint_iff_inter_eq_empty.mp c.disjoint] at hm
  exact absurd hm (by simp)

lemma row_ne (i : Fin c.L) (j : Fin c.D) : c.row i ≠ c.row2 j := by
  intro h
  exact c.I_ne_J i j (c.hrow (c.row i, c.col i) (c.hI i) (c.row2 j, c.col2 j)
    (c.hJ j) (by simpa using h))

lemma col_ne (i : Fin c.L) (j : Fin c.D) : c.col i ≠ c.col2 j := by
  intro h
  exact c.I_ne_J i j (c.hcol (c.row i, c.col i) (c.hI i) (c.row2 j, c.col2 j)
    (c.hJ j) (by simpa using h))

/-- Every row carries a black cell. -/
lemma exists_row (r : Fin n) : ∃ s : Fin n, (r, s) ∈ c.black := by
  obtain ⟨s, hs⟩ := Submission.Lib.FoolingSlots.exists_black_row c.hcard c.hrow r
  exact ⟨s, hs⟩

/-- Every column carries a black cell. -/
lemma exists_col (s : Fin n) : ∃ r : Fin n, (r, s) ∈ c.black := by
  obtain ⟨r, hr⟩ := Submission.Lib.FoolingSlots.exists_black_col c.hcard c.hcol s
  exact ⟨r, hr⟩

/-- Number of black cells in rows `< t` is `t`. -/
lemma row_count_lt (t : Fin n) : (c.black.filter (fun z => z.1.val < t.val)).card = t.val := by
  classical
  have himg : (c.black.filter (fun z => z.1.val < t.val)).image (fun z => z.1) = Finset.Iio t := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Iio, Fin.lt_def]
    constructor
    · rintro ⟨z, ⟨hz, hzr⟩, rfl⟩
      exact hzr
    · intro hr
      obtain ⟨s, hs⟩ := c.exists_row r
      exact ⟨(r, s), ⟨hs, hr⟩, rfl⟩
  have hinj : Set.InjOn (fun z : Point n => z.1) ↑(c.black.filter (fun z => z.1.val < t.val)) := by
    intro p hp q hq hpq
    have hp' : p ∈ c.black.filter (fun z => z.1.val < t.val) := by simpa using hp
    have hq' : q ∈ c.black.filter (fun z => z.1.val < t.val) := by simpa using hq
    exact c.hrow p (Finset.mem_filter.mp hp').1 q (Finset.mem_filter.mp hq').1 hpq
  calc (c.black.filter (fun z => z.1.val < t.val)).card
      = ((c.black.filter (fun z => z.1.val < t.val)).image (fun z => z.1)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ = (Finset.Iio t).card := by rw [himg]
    _ = t.val := Fin.card_Iio t

/-- Number of black cells in columns `< t` is `t`. -/
lemma col_count_lt (t : Fin n) : (c.black.filter (fun z => z.2.val < t.val)).card = t.val := by
  classical
  have himg : (c.black.filter (fun z => z.2.val < t.val)).image (fun z => z.2) = Finset.Iio t := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Iio, Fin.lt_def]
    constructor
    · rintro ⟨z, ⟨hz, hzr⟩, rfl⟩
      exact hzr
    · intro hr
      obtain ⟨s, hs⟩ := c.exists_col r
      exact ⟨(s, r), ⟨hs, hr⟩, rfl⟩
  have hinj : Set.InjOn (fun z : Point n => z.2) ↑(c.black.filter (fun z => z.2.val < t.val)) := by
    intro p hp q hq hpq
    have hp' : p ∈ c.black.filter (fun z => z.2.val < t.val) := by simpa using hp
    have hq' : q ∈ c.black.filter (fun z => z.2.val < t.val) := by simpa using hq
    exact c.hcol p (Finset.mem_filter.mp hp').1 q (Finset.mem_filter.mp hq').1 hpq
  calc (c.black.filter (fun z => z.2.val < t.val)).card
      = ((c.black.filter (fun z => z.2.val < t.val)).image (fun z => z.2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ = (Finset.Iio t).card := by rw [himg]
    _ = t.val := Fin.card_Iio t


/-! ## The rank functions and the rank identities -/

/-- `A i = #{j : row2 j < row i}`: the J-cells above `x_i`. -/
def A (i : Fin c.L) : ℕ := (univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val)).card

/-- `B i = #{j : col i < col2 j}`: the J-cells right of `x_i`. -/
def Bc (i : Fin c.L) : ℕ := (univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val)).card

/-- `C j = #{i : row i < row2 j}`: the I-cells above `y_j`. -/
def Cc (j : Fin c.D) : ℕ := (univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val)).card

/-- `D j = #{i : col i < col2 j}`: the I-cells left of `y_j`. -/
def Dc (j : Fin c.D) : ℕ := (univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val)).card

lemma row_lt_iff {i j : Fin c.L} : c.row i < c.row j ↔ i < j :=
  ⟨fun h => Submission.Lib.FoolingSlots.lt_of_lt_of_monotone c.hIrow h, fun h => c.hIrow i j h⟩

lemma col_lt_iff {i j : Fin c.L} : c.col i < c.col j ↔ i < j :=
  ⟨fun h => Submission.Lib.FoolingSlots.lt_of_lt_of_monotone c.hIcol h, fun h => c.hIcol i j h⟩

lemma row2_lt_iff {i j : Fin c.D} : c.row2 i < c.row2 j ↔ i < j :=
  ⟨fun h => Submission.Lib.FoolingSlots.lt_of_lt_of_monotone c.hJrow h, fun h => c.hJrow i j h⟩

lemma col2_lt_iff {i j : Fin c.D} : c.col2 j < c.col2 i ↔ i < j := by
  constructor
  · intro h
    by_contra hji
    push_neg at hji
    have hle : c.col2 i ≤ c.col2 j := by
      rcases lt_or_eq_of_le hji with hlt | heq
      · exact le_of_lt (c.hJcol j i hlt)
      · rw [heq]
    exact absurd h (not_lt.mpr hle)
  · intro h; exact c.hJcol i j h

/-- The black cells with row `< t` split into I-cells and J-cells. -/
lemma filter_black_row_eq (t : ℕ) :
    c.black.filter (fun z => z.1.val < t)
      = (c.I.filter (fun z => z.1.val < t)) ∪ (c.J.filter (fun z => z.1.val < t)) := by
  rw [c.union_eq, Finset.filter_union]

/-- The black cells with column `< t` split into I-cells and J-cells. -/
lemma filter_black_col_eq (t : ℕ) :
    c.black.filter (fun z => z.2.val < t)
      = (c.I.filter (fun z => z.2.val < t)) ∪ (c.J.filter (fun z => z.2.val < t)) := by
  rw [c.union_eq, Finset.filter_union]

lemma filter_I_inter_filter_J_row (t : ℕ) :
    Disjoint (c.I.filter (fun z => z.1.val < t)) (c.J.filter (fun z => z.1.val < t)) :=
  Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) c.disjoint

lemma filter_I_inter_filter_J_col (t : ℕ) :
    Disjoint (c.I.filter (fun z => z.2.val < t)) (c.J.filter (fun z => z.2.val < t)) :=
  Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) c.disjoint

/-- Cardinality of a filter of `I` via the index set. -/
lemma card_I_filter {P : Point n → Prop} [DecidablePred P] :
    (c.I.filter P).card = (univ.filter (fun k : Fin c.L => P (c.row k, c.col k))).card := by
  rw [I, Finset.filter_image, Finset.card_image_of_injOn]
  intro a _ b _ h
  exact c.row_inj h

/-- Cardinality of a filter of `J` via the index set. -/
lemma card_J_filter {P : Point n → Prop} [DecidablePred P] :
    (c.J.filter P).card = (univ.filter (fun j : Fin c.D => P (c.row2 j, c.col2 j))).card := by
  rw [J, Finset.filter_image, Finset.card_image_of_injOn]
  intro a _ b _ h
  exact c.row2_inj h

lemma card_I_row_lt (i : Fin c.L) :
    (c.I.filter (fun z => z.1.val < (c.row i).val)).card = i.val := by
  rw [c.card_I_filter]
  have hset : (univ.filter (fun k : Fin c.L => ((c.row k, c.col k) : Point n).1.val < (c.row i).val))
      = Finset.Iio i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Prod.fst]
    exact c.row_lt_iff
  rw [hset, Fin.card_Iio]

lemma card_J_row_lt (i : Fin c.L) :
    (c.J.filter (fun z => z.1.val < (c.row i).val)).card = c.A i := by
  rw [c.card_J_filter]
  simp only [A, Prod.fst]

lemma card_I_col_lt (i : Fin c.L) :
    (c.I.filter (fun z => z.2.val < (c.col i).val)).card = i.val := by
  rw [c.card_I_filter]
  have hset : (univ.filter (fun k : Fin c.L => ((c.row k, c.col k) : Point n).2.val < (c.col i).val))
      = Finset.Iio i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Prod.snd]
    exact c.col_lt_iff
  rw [hset, Fin.card_Iio]

/-- The J-cells left of `x_i` number `D - B i`. -/
lemma card_J_col_lt (i : Fin c.L) :
    (c.J.filter (fun z => z.2.val < (c.col i).val)).card = c.D - c.Bc i := by
  rw [c.card_J_filter]
  have hmain := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin c.D)))
    (p := fun j : Fin c.D => (c.col i).val < (c.col2 j).val)
  have hnot : (univ.filter (fun j : Fin c.D => ¬ (c.col i).val < (c.col2 j).val))
      = (univ.filter (fun j : Fin c.D => (c.col2 j).val < (c.col i).val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hn => lt_of_le_of_ne (le_of_not_gt hn) (fun h => c.col_ne i j (Fin.ext h).symm),
      fun h => not_lt.mpr (le_of_lt h)⟩
  rw [hnot] at hmain
  have hB : (univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val)).card = c.Bc i := rfl
  have hD : (univ : Finset (Fin c.D)).card = c.D := by simp
  rw [hD] at hmain
  simp only [Prod.snd]
  omega

lemma card_I_row2_lt (j : Fin c.D) :
    (c.I.filter (fun z => z.1.val < (c.row2 j).val)).card = c.Cc j := by
  rw [c.card_I_filter]
  simp only [Cc, Prod.fst]

lemma card_J_row2_lt (j : Fin c.D) :
    (c.J.filter (fun z => z.1.val < (c.row2 j).val)).card = j.val := by
  rw [c.card_J_filter]
  have hset : (univ.filter (fun k : Fin c.D => ((c.row2 k, c.col2 k) : Point n).1.val < (c.row2 j).val))
      = Finset.Iio j := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Prod.fst]
    exact c.row2_lt_iff
  rw [hset, Fin.card_Iio]

lemma card_I_col2_lt (j : Fin c.D) :
    (c.I.filter (fun z => z.2.val < (c.col2 j).val)).card = c.Dc j := by
  rw [c.card_I_filter]
  simp only [Dc, Prod.snd]

lemma card_J_col2_lt (j : Fin c.D) :
    (c.J.filter (fun z => z.2.val < (c.col2 j).val)).card = c.D - 1 - j.val := by
  rw [c.card_J_filter]
  have hset : (univ.filter (fun k : Fin c.D => ((c.row2 k, c.col2 k) : Point n).2.val < (c.col2 j).val))
      = Finset.Ioi j := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Prod.snd]
    exact c.col2_lt_iff
  rw [hset, Fin.card_Ioi]

/-- `row i = A i + i`. -/
lemma rank_row (i : Fin c.L) : (c.row i).val = c.A i + i.val := by
  have hcount := c.row_count_lt (c.row i)
  have hsplit : (c.black.filter (fun z => z.1.val < (c.row i).val)).card
      = (c.I.filter (fun z => z.1.val < (c.row i).val)).card
        + (c.J.filter (fun z => z.1.val < (c.row i).val)).card := by
    rw [c.filter_black_row_eq, Finset.card_union_of_disjoint (c.filter_I_inter_filter_J_row _)]
  rw [hsplit, c.card_I_row_lt, c.card_J_row_lt] at hcount
  omega

/-- `col i = (D - B i) + i`. -/
lemma rank_col (i : Fin c.L) : (c.col i).val = c.D - c.Bc i + i.val := by
  have hcount := c.col_count_lt (c.col i)
  have hsplit : (c.black.filter (fun z => z.2.val < (c.col i).val)).card
      = (c.I.filter (fun z => z.2.val < (c.col i).val)).card
        + (c.J.filter (fun z => z.2.val < (c.col i).val)).card := by
    rw [c.filter_black_col_eq, Finset.card_union_of_disjoint (c.filter_I_inter_filter_J_col _)]
  rw [hsplit, c.card_I_col_lt, c.card_J_col_lt] at hcount
  omega

/-- `row2 j = C j + j`. -/
lemma rank_row2 (j : Fin c.D) : (c.row2 j).val = c.Cc j + j.val := by
  have hcount := c.row_count_lt (c.row2 j)
  have hsplit : (c.black.filter (fun z => z.1.val < (c.row2 j).val)).card
      = (c.I.filter (fun z => z.1.val < (c.row2 j).val)).card
        + (c.J.filter (fun z => z.1.val < (c.row2 j).val)).card := by
    rw [c.filter_black_row_eq, Finset.card_union_of_disjoint (c.filter_I_inter_filter_J_row _)]
  rw [hsplit, c.card_I_row2_lt, c.card_J_row2_lt] at hcount
  omega

/-- `col2 j = D j + (D - 1 - j)`. -/
lemma rank_col2 (j : Fin c.D) : (c.col2 j).val = c.Dc j + (c.D - 1 - j.val) := by
  have hcount := c.col_count_lt (c.col2 j)
  have hsplit : (c.black.filter (fun z => z.2.val < (c.col2 j).val)).card
      = (c.I.filter (fun z => z.2.val < (c.col2 j).val)).card
        + (c.J.filter (fun z => z.2.val < (c.col2 j).val)).card := by
    rw [c.filter_black_col_eq, Finset.card_union_of_disjoint (c.filter_I_inter_filter_J_col _)]
  rw [hsplit, c.card_I_col2_lt, c.card_J_col2_lt] at hcount
  omega


/-! ## Down-closed index sets -/

/-- For a downward closed finset of `Fin D`, membership follows from the index being below
the cardinality. -/
lemma mem_of_lt_card {D : ℕ} {s : Finset (Fin D)}
    (hinit : ∀ k ∈ s, ∀ k' : Fin D, k' < k → k' ∈ s) {k : Fin D} (h : k.val < s.card) :
    k ∈ s :=
  Submission.Obl.FoolingSlackOne__rigid_counts_inc.mem_of_lt_card hinit h

/-- For a downward closed finset of `Fin D`, an element's index is below the cardinality. -/
lemma val_lt_card_of_mem {D : ℕ} {s : Finset (Fin D)}
    (hinit : ∀ k ∈ s, ∀ k' : Fin D, k' < k → k' ∈ s) {k : Fin D} (hk : k ∈ s) :
    k.val < s.card := by
  have hsub : Finset.Iic k ⊆ s := by
    intro k' hk'
    rw [Finset.mem_Iic] at hk'
    rcases lt_or_eq_of_le hk' with h | h
    · exact hinit k hk k' h
    · rw [h]; exact hk
  have h := Finset.card_le_card hsub
  rw [Fin.card_Iic] at h
  omega

lemma mem_filter_iff_of_down {D : ℕ} {s : Finset (Fin D)}
    (hinit : ∀ k ∈ s, ∀ k' : Fin D, k' < k → k' ∈ s) (k : Fin D) :
    k ∈ s ↔ k.val < s.card :=
  ⟨fun hk => val_lt_card_of_mem hinit hk, fun h => mem_of_lt_card hinit h⟩

lemma not_mem_of_card_le {D : ℕ} {s : Finset (Fin D)}
    (hinit : ∀ k ∈ s, ∀ k' : Fin D, k' < k → k' ∈ s) {k : Fin D} (h : s.card ≤ k.val) :
    k ∉ s :=
  fun hk => absurd (val_lt_card_of_mem hinit hk) (not_lt.mpr h)

/-! ## Downward closure of the four rank filters -/

lemma A_down (i : Fin c.L) :
    ∀ j ∈ univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val),
      ∀ j' : Fin c.D, j' < j → j' ∈ univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val) := by
  intro j hj j' hj'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact lt_trans (c.hJrow j' j hj') hj

lemma B_down (i : Fin c.L) :
    ∀ j ∈ univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val),
      ∀ j' : Fin c.D, j' < j → j' ∈ univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val) := by
  intro j hj j' hj'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact lt_trans hj (c.hJcol j' j hj')

lemma C_down (j : Fin c.D) :
    ∀ i ∈ univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val),
      ∀ i' : Fin c.L, i' < i → i' ∈ univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val) := by
  intro i hi i' hi'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_trans (c.hIrow i' i hi') hi

lemma D_down (j : Fin c.D) :
    ∀ i ∈ univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val),
      ∀ i' : Fin c.L, i' < i → i' ∈ univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val) := by
  intro i hi i' hi'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_trans (c.hIcol i' i hi') hi

lemma mem_A_iff {i : Fin c.L} {j : Fin c.D} : c.row2 j < c.row i ↔ j.val < c.A i := by
  have h := mem_filter_iff_of_down (c.A_down i) j
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, A, Fin.lt_def] using h

lemma mem_B_iff {i : Fin c.L} {j : Fin c.D} : c.col i < c.col2 j ↔ j.val < c.Bc i := by
  have h := mem_filter_iff_of_down (c.B_down i) j
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Bc, Fin.lt_def] using h

lemma mem_C_iff {i : Fin c.L} {j : Fin c.D} : c.row i < c.row2 j ↔ i.val < c.Cc j := by
  have h := mem_filter_iff_of_down (c.C_down j) i
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Cc, Fin.lt_def] using h

lemma mem_D_iff {i : Fin c.L} {j : Fin c.D} : c.col i < c.col2 j ↔ i.val < c.Dc j := by
  have h := mem_filter_iff_of_down (c.D_down j) i
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Dc, Fin.lt_def] using h

lemma not_mem_A {i : Fin c.L} {j : Fin c.D} (h : c.A i ≤ j.val) : ¬ (c.row2 j < c.row i) := by
  intro hlt
  exact (not_mem_of_card_le (c.A_down i) h) (mem_of_lt_card (c.A_down i) (c.mem_A_iff.mp hlt))
lemma not_mem_B {i : Fin c.L} {j : Fin c.D} (h : c.Bc i ≤ j.val) : ¬ (c.col i < c.col2 j) := by
  intro hlt
  exact (not_mem_of_card_le (c.B_down i) h) (mem_of_lt_card (c.B_down i) (c.mem_B_iff.mp hlt))
lemma not_mem_C {i : Fin c.L} {j : Fin c.D} (h : c.Cc j ≤ i.val) : ¬ (c.row i < c.row2 j) := by
  intro hlt
  exact (not_mem_of_card_le (c.C_down j) h) (mem_of_lt_card (c.C_down j) (c.mem_C_iff.mp hlt))
lemma not_mem_D {i : Fin c.L} {j : Fin c.D} (h : c.Dc j ≤ i.val) : ¬ (c.col i < c.col2 j) := by
  intro hlt
  exact (not_mem_of_card_le (c.D_down j) h) (mem_of_lt_card (c.D_down j) (c.mem_D_iff.mp hlt))

/-! ## The signed quantities `d` and `e` -/

/-- `d i = A i - B i = a_i + p_i - (D + 2i)`. -/
def d (i : Fin c.L) : ℤ := (c.row i : ℤ) + (c.col i : ℤ) - ((c.D : ℤ) + 2 * (i.val : ℤ))

/-- `e j = D j - C j = q_j + 2j - (b_j + D - 1)`. -/
def e (j : Fin c.D) : ℤ := (c.col2 j : ℤ) + 2 * (j.val : ℤ) - ((c.row2 j : ℤ) + ((c.D : ℤ) - 1))

lemma A_le (i : Fin c.L) : c.A i ≤ c.D := by
  rw [A]
  simpa using Finset.card_le_univ (univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val))

lemma Cc_le (j : Fin c.D) : c.Cc j ≤ c.L := by
  rw [Cc]
  simpa using Finset.card_le_univ (univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val))

lemma Bc_le (i : Fin c.L) : c.Bc i ≤ c.D := by
  rw [Bc]
  simpa using Finset.card_le_univ (univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val))

lemma Dc_le (j : Fin c.D) : c.Dc j ≤ c.L := by
  rw [Dc]
  simpa using Finset.card_le_univ (univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val))

lemma d_eq (i : Fin c.L) : c.d i = (c.A i : ℤ) - (c.Bc i : ℤ) := by
  have h1 : (c.row i : ℤ) = (c.A i : ℤ) + (i.val : ℤ) := by
    exact_mod_cast c.rank_row i
  have h2 : (c.col i : ℤ) = (c.D : ℤ) - (c.Bc i : ℤ) + (i.val : ℤ) := by
    have hr := c.rank_col i
    have hB := c.Bc_le i
    rw [hr]; omega
  simp only [d]
  omega

lemma e_eq (j : Fin c.D) : c.e j = (c.Dc j : ℤ) - (c.Cc j : ℤ) := by
  have h1 : (c.row2 j : ℤ) = (c.Cc j : ℤ) + (j.val : ℤ) := by
    exact_mod_cast c.rank_row2 j
  have h2 : (c.col2 j : ℤ) = (c.Dc j : ℤ) + ((c.D : ℤ) - 1 - (j.val : ℤ)) := by
    have hr := c.rank_col2 j
    have hj : j.val ≤ c.D - 1 := by
      have := j.isLt; omega
    rw [hr]; omega
  simp only [e]
  omega

/-! ## Monotonicity of `d` and `e` -/

lemma d_step (k : ℕ) (hk : k + 1 < c.L) :
    c.d ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ c.d ⟨k + 1, hk⟩ := by
  have h1 : (c.row ⟨k, Nat.lt_of_succ_lt hk⟩).val < (c.row ⟨k + 1, hk⟩).val :=
    c.hIrow _ _ (by simp [Fin.lt_def])
  have h2 : (c.col ⟨k, Nat.lt_of_succ_lt hk⟩).val < (c.col ⟨k + 1, hk⟩).val :=
    c.hIcol _ _ (by simp [Fin.lt_def])
  simp only [d]
  omega

lemma e_step (k : ℕ) (hk : k + 1 < c.D) :
    c.e ⟨k + 1, hk⟩ ≤ c.e ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  have h1 : (c.col2 ⟨k + 1, hk⟩).val < (c.col2 ⟨k, Nat.lt_of_succ_lt hk⟩).val :=
    c.hJcol _ _ (by simp [Fin.lt_def])
  have h2 : (c.row2 ⟨k, Nat.lt_of_succ_lt hk⟩).val < (c.row2 ⟨k + 1, hk⟩).val :=
    c.hJrow _ _ (by simp [Fin.lt_def])
  simp only [e]
  omega

/-- A function on `Fin L` whose consecutive values are nondecreasing is monotone. -/
lemma monotone_fin_of_step {L : ℕ} {g : Fin L → ℤ}
    (hstep : ∀ (k : ℕ) (hk : k + 1 < L), g ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ g ⟨k + 1, hk⟩) :
    ∀ i j : Fin L, i ≤ j → g i ≤ g j := by
  suffices h : ∀ m : ℕ, ∀ i j : Fin L, j.val = i.val + m → g i ≤ g j by
    intro i j hij
    exact h (j.val - i.val) i j (by omega)
  intro m
  induction m with
  | zero =>
      intro i j hj
      have hji : i = j := Fin.ext (by omega)
      rw [hji]
  | succ m ih =>
      intro i j hj
      have hik : i.val + m < L := by omega
      have hkj : i.val + m + 1 < L := by omega
      let k : Fin L := ⟨i.val + m, hik⟩
      have h1 : g i ≤ g k := ih i k (by simp [k])
      have h2 : g k ≤ g j := by
        have hs := hstep k.val hkj
        have hkk : (⟨k.val, Nat.lt_of_succ_lt hkj⟩ : Fin L) = k := Fin.ext rfl
        have hjj : (⟨k.val + 1, hkj⟩ : Fin L) = j := Fin.ext (by simp [k]; omega)
        rw [hkk, hjj] at hs
        exact hs
      exact le_trans h1 h2

/-- A function on `Fin L` whose consecutive values are nonincreasing is antitone. -/
lemma antitone_fin_of_step {L : ℕ} {g : Fin L → ℤ}
    (hstep : ∀ (k : ℕ) (hk : k + 1 < L), g ⟨k + 1, hk⟩ ≤ g ⟨k, Nat.lt_of_succ_lt hk⟩) :
    ∀ i j : Fin L, i ≤ j → g j ≤ g i := by
  have hstep' : ∀ (k : ℕ) (hk : k + 1 < L), (-g) ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ (-g) ⟨k + 1, hk⟩ := by
    intro k hk
    simpa using hstep k hk
  have h := monotone_fin_of_step hstep'
  intro i j hij
  have := h i j hij
  simp only [Pi.neg_apply, neg_le_neg_iff] at this
  exact this

lemma d_mono {i j : Fin c.L} (hij : i ≤ j) : c.d i ≤ c.d j :=
  monotone_fin_of_step c.d_step i j hij

lemma e_anti {i j : Fin c.D} (hij : i ≤ j) : c.e j ≤ c.e i :=
  antitone_fin_of_step c.e_step i j hij

/-! ## `k`, `m`, `u`, `v` and the sign characterisations -/

/-- The number of `I`-cells with `d i < 0`. -/
def k : ℕ := (univ.filter (fun i : Fin c.L => c.d i < 0)).card

/-- The number of `J`-cells with `e j > 0`. -/
def m : ℕ := (univ.filter (fun j : Fin c.D => 0 < c.e j)).card

/-- The cut row. -/
def u : ℕ := c.k + c.m

/-- The cut column. -/
def v : ℕ := c.k + (c.D - c.m)

lemma k_down : ∀ i ∈ univ.filter (fun i : Fin c.L => c.d i < 0),
    ∀ i' : Fin c.L, i' < i → i' ∈ univ.filter (fun i : Fin c.L => c.d i < 0) := by
  intro i hi i' hi'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_of_le_of_lt (c.d_mono (le_of_lt hi')) hi

lemma m_down : ∀ j ∈ univ.filter (fun j : Fin c.D => 0 < c.e j),
    ∀ j' : Fin c.D, j' < j → j' ∈ univ.filter (fun j : Fin c.D => 0 < c.e j) := by
  intro j hj j' hj'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact lt_of_lt_of_le hj (c.e_anti (le_of_lt hj'))

lemma d_neg_iff (i : Fin c.L) : c.d i < 0 ↔ i.val < c.k := by
  have h := mem_filter_iff_of_down c.k_down i
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, k] using h

lemma e_pos_iff (j : Fin c.D) : 0 < c.e j ↔ j.val < c.m := by
  have h := mem_filter_iff_of_down c.m_down j
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, m] using h


/-! ## The four quadrant comparisons -/

/-- A negative `I`-cell and a negative `J`-cell: the `I`-cell is above. -/
lemma cmp_neg_neg {i : Fin c.L} {j : Fin c.D} (hi : c.d i < 0) (hj : c.e j < 0) :
    c.row i < c.row2 j := by
  have hAB : c.A i < c.Bc i := by have := c.d_eq i; omega
  have hDC : c.Dc j < c.Cc j := by have := c.e_eq j; omega
  by_contra h
  have hba : c.row2 j < c.row i :=
    lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (c.row_ne i j))
  have h1 : j.val < c.A i := c.mem_A_iff.mp hba
  have h2 : j.val < c.Bc i := lt_trans h1 hAB
  have h3 : c.col i < c.col2 j := c.mem_B_iff.mpr h2
  have hC : c.Cc j ≤ i.val := by
    rw [Cc]
    have hsub : (univ.filter (fun i' : Fin c.L => (c.row i').val < (c.row2 j).val)) ⊆ Finset.Iio i := by
      intro i' hi'
      rw [Finset.mem_filter] at hi'
      rw [Finset.mem_Iio]
      exact c.row_lt_iff.mp (lt_trans hi'.2 hba)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    exact hcard
  have h6 : i.val < c.Dc j := c.mem_D_iff.mp h3
  omega

/-- A positive `I`-cell and a positive `J`-cell: the `J`-cell is above. -/
lemma cmp_pos_pos {i : Fin c.L} {j : Fin c.D} (hi : 0 < c.d i) (hj : 0 < c.e j) :
    c.row2 j < c.row i := by
  have hBA : c.Bc i < c.A i := by have := c.d_eq i; omega
  have hCD : c.Cc j < c.Dc j := by have := c.e_eq j; omega
  by_contra h
  have hab : c.row i < c.row2 j :=
    lt_of_le_of_ne (le_of_not_gt h) (c.row_ne i j)
  have h1 : i.val < c.Cc j := c.mem_C_iff.mp hab
  have h2 : i.val < c.Dc j := lt_trans h1 hCD
  have h3 : c.col i < c.col2 j := c.mem_D_iff.mpr h2
  have h4 : j.val < c.Bc i := c.mem_B_iff.mp h3
  have hA : c.A i ≤ j.val := by
    rw [A]
    have hsub : (univ.filter (fun j' : Fin c.D => (c.row2 j').val < (c.row i).val)) ⊆ Finset.Iio j := by
      intro j' hj'
      rw [Finset.mem_filter] at hj'
      rw [Finset.mem_Iio]
      exact c.row2_lt_iff.mp (lt_trans hj'.2 hab)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    exact hcard
  omega

/-- A negative `I`-cell and a positive `J`-cell: the `I`-cell is left. -/
lemma cmp_neg_pos {i : Fin c.L} {j : Fin c.D} (hi : c.d i < 0) (hj : 0 < c.e j) :
    c.col i < c.col2 j := by
  have hAB : c.A i < c.Bc i := by have := c.d_eq i; omega
  have hCD : c.Cc j < c.Dc j := by have := c.e_eq j; omega
  by_contra h
  have hqp : c.col2 j < c.col i :=
    lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (c.col_ne i j))
  have hB : c.Bc i ≤ j.val := by
    by_contra hlt
    push_neg at hlt
    exact absurd (c.mem_B_iff.mpr hlt) (not_lt.mpr (le_of_lt hqp))
  have hAj : c.A i ≤ j.val := le_of_lt (lt_of_lt_of_le hAB hB)
  have hrow : c.row i < c.row2 j :=
    lt_of_le_of_ne (le_of_not_gt (c.not_mem_A hAj)) (c.row_ne i j)
  have hD : c.Dc j ≤ i.val := by
    by_contra hlt
    push_neg at hlt
    exact absurd (c.mem_D_iff.mpr hlt) (not_lt.mpr (le_of_lt hqp))
  have hCi : c.Cc j ≤ i.val := le_of_lt (lt_of_lt_of_le hCD hD)
  exact absurd hrow (c.not_mem_C hCi)

/-- A positive `I`-cell and a negative `J`-cell: the `J`-cell is left. -/
lemma cmp_pos_neg {i : Fin c.L} {j : Fin c.D} (hi : 0 < c.d i) (hj : c.e j < 0) :
    c.col2 j < c.col i := by
  have hBA : c.Bc i < c.A i := by have := c.d_eq i; omega
  have hDC : c.Dc j < c.Cc j := by have := c.e_eq j; omega
  by_contra h
  have hpq : c.col i < c.col2 j :=
    lt_of_le_of_ne (le_of_not_gt h) (c.col_ne i j)
  have h1 : j.val < c.Bc i := c.mem_B_iff.mp hpq
  have h2 : j.val < c.A i := lt_trans h1 hBA
  have hrow : c.row2 j < c.row i := c.mem_A_iff.mpr h2
  have h3 : i.val < c.Dc j := c.mem_D_iff.mp hpq
  have h4 : i.val < c.Cc j := lt_trans h3 hDC
  exact absurd (c.mem_C_iff.mpr h4) (not_lt.mpr (le_of_lt hrow))


/-! ## Insertion of one cell into a chain -/

/-- The row function of `J` with `x_i` inserted at position `t`. -/
def JinsRow (i : Fin c.L) (t : ℕ) (ht : t ≤ c.D) : Fin (c.D + 1) → Fin n :=
  fun k =>
    if h : k.val < t then c.row2 ⟨k.val, by omega⟩
    else if _ : k.val = t then c.row i
    else c.row2 ⟨k.val - 1, by omega⟩

/-- The column function of `J` with `x_i` inserted at position `t`. -/
def JinsCol (i : Fin c.L) (t : ℕ) (ht : t ≤ c.D) : Fin (c.D + 1) → Fin n :=
  fun k =>
    if h : k.val < t then c.col2 ⟨k.val, by omega⟩
    else if _ : k.val = t then c.col i
    else c.col2 ⟨k.val - 1, by omega⟩

/-- The row function of `I` with `y_j` inserted at position `t`. -/
def IinsRow (j : Fin c.D) (t : ℕ) (ht : t ≤ c.L) : Fin (c.L + 1) → Fin n :=
  fun k =>
    if h : k.val < t then c.row ⟨k.val, by omega⟩
    else if _ : k.val = t then c.row2 j
    else c.row ⟨k.val - 1, by omega⟩

/-- The column function of `I` with `y_j` inserted at position `t`. -/
def IinsCol (j : Fin c.D) (t : ℕ) (ht : t ≤ c.L) : Fin (c.L + 1) → Fin n :=
  fun k =>
    if h : k.val < t then c.col ⟨k.val, by omega⟩
    else if _ : k.val = t then c.col2 j
    else c.col ⟨k.val - 1, by omega⟩

lemma Jins_mem (i : Fin c.L) (t : ℕ) (ht : t ≤ c.D) (k : Fin (c.D + 1)) :
    (c.JinsRow i t ht k, c.JinsCol i t ht k) ∈ c.black := by
  simp only [JinsRow, JinsCol]
  by_cases h : k.val < t
  · rw [dif_pos h, dif_pos h]
    exact c.hJ ⟨k.val, by omega⟩
  · rw [dif_neg h, dif_neg h]
    by_cases h' : k.val = t
    · rw [dif_pos h', dif_pos h']
      exact c.hI i
    · rw [dif_neg h', dif_neg h']
      exact c.hJ ⟨k.val - 1, by omega⟩

lemma JinsRow_strict (i : Fin c.L) (t : ℕ) (ht : t ≤ c.D)
    (hbelow : ∀ j : Fin c.D, j.val < t → c.row2 j < c.row i)
    (habove : ∀ j : Fin c.D, t ≤ j.val → c.row i < c.row2 j) :
    ∀ a b : Fin (c.D + 1), a < b → c.JinsRow i t ht a < c.JinsRow i t ht b := by
  intro a b hab
  have hav : a.val < b.val := hab
  simp only [JinsRow]
  by_cases ha : a.val < t
  · rw [dif_pos ha]
    by_cases hb : b.val < t
    · rw [dif_pos hb]
      have hlt : (⟨a.val, by omega⟩ : Fin c.D) < ⟨b.val, by omega⟩ := by
        simp only [Fin.lt_def]; omega
      exact c.hJrow _ _ hlt
    · rw [dif_neg hb]
      by_cases hbe : b.val = t
      · rw [dif_pos hbe]
        exact hbelow ⟨a.val, by omega⟩ ha
      · rw [dif_neg hbe]
        have hb1 : b.val - 1 < c.D := by omega
        have hb2 : t ≤ b.val - 1 := by omega
        exact lt_trans (hbelow ⟨a.val, by omega⟩ ha) (habove ⟨b.val - 1, hb1⟩ hb2)
  · rw [dif_neg ha]
    by_cases hae : a.val = t
    · rw [dif_pos hae]
      by_cases hb : b.val < t
      · omega
      · rw [dif_neg hb]
        by_cases hbe : b.val = t
        · omega
        · rw [dif_neg hbe]
          have hb1 : b.val - 1 < c.D := by omega
          have hb2 : t ≤ b.val - 1 := by omega
          exact habove ⟨b.val - 1, hb1⟩ hb2
    · rw [dif_neg hae]
      by_cases hb : b.val < t
      · omega
      · rw [dif_neg hb]
        by_cases hbe : b.val = t
        · omega
        · rw [dif_neg hbe]
          have hlt : (⟨a.val - 1, by omega⟩ : Fin c.D) < ⟨b.val - 1, by omega⟩ := by
            simp only [Fin.lt_def]; omega
          exact c.hJrow _ _ hlt

lemma JinsCol_strict (i : Fin c.L) (t : ℕ) (ht : t ≤ c.D)
    (hbelow : ∀ j : Fin c.D, j.val < t → c.col i < c.col2 j)
    (habove : ∀ j : Fin c.D, t ≤ j.val → c.col2 j < c.col i) :
    ∀ a b : Fin (c.D + 1), a < b → c.JinsCol i t ht b < c.JinsCol i t ht a := by
  intro a b hab
  have hav : a.val < b.val := hab
  simp only [JinsCol]
  by_cases ha : a.val < t
  · rw [dif_pos ha]
    by_cases hb : b.val < t
    · rw [dif_pos hb]
      have hlt : (⟨a.val, by omega⟩ : Fin c.D) < ⟨b.val, by omega⟩ := by
        simp only [Fin.lt_def]; omega
      exact c.hJcol _ _ hlt
    · rw [dif_neg hb]
      by_cases hbe : b.val = t
      · rw [dif_pos hbe]
        exact hbelow ⟨a.val, by omega⟩ ha
      · rw [dif_neg hbe]
        have hb1 : b.val - 1 < c.D := by omega
        have hb2 : t ≤ b.val - 1 := by omega
        exact lt_trans (habove ⟨b.val - 1, hb1⟩ hb2) (hbelow ⟨a.val, by omega⟩ ha)
  · rw [dif_neg ha]
    by_cases hae : a.val = t
    · rw [dif_pos hae]
      by_cases hb : b.val < t
      · omega
      · rw [dif_neg hb]
        by_cases hbe : b.val = t
        · omega
        · rw [dif_neg hbe]
          have hb1 : b.val - 1 < c.D := by omega
          have hb2 : t ≤ b.val - 1 := by omega
          exact habove ⟨b.val - 1, hb1⟩ hb2
    · rw [dif_neg hae]
      by_cases hb : b.val < t
      · omega
      · rw [dif_neg hb]
        by_cases hbe : b.val = t
        · omega
        · rw [dif_neg hbe]
          have hlt : (⟨a.val - 1, by omega⟩ : Fin c.D) < ⟨b.val - 1, by omega⟩ := by
            simp only [Fin.lt_def]; omega
          exact c.hJcol _ _ hlt

lemma Iins_mem (j : Fin c.D) (t : ℕ) (ht : t ≤ c.L) (k : Fin (c.L + 1)) :
    (c.IinsRow j t ht k, c.IinsCol j t ht k) ∈ c.black := by
  simp only [IinsRow, IinsCol]
  by_cases h : k.val < t
  · rw [dif_pos h, dif_pos h]
    exact c.hI ⟨k.val, by omega⟩
  · rw [dif_neg h, dif_neg h]
    by_cases h' : k.val = t
    · rw [dif_pos h', dif_pos h']
      exact c.hJ j
    · rw [dif_neg h', dif_neg h']
      exact c.hI ⟨k.val - 1, by omega⟩

lemma IinsRow_strict (j : Fin c.D) (t : ℕ) (ht : t ≤ c.L)
    (hbelow : ∀ i : Fin c.L, i.val < t → c.row i < c.row2 j)
    (habove : ∀ i : Fin c.L, t ≤ i.val → c.row2 j < c.row i) :
    ∀ a b : Fin (c.L + 1), a < b → c.IinsRow j t ht a < c.IinsRow j t ht b := by
  intro a b hab
  have hav : a.val < b.val := hab
  simp only [IinsRow]
  by_cases ha : a.val < t
  · rw [dif_pos ha]
    by_cases hb : b.val < t
    · rw [dif_pos hb]
      have hlt : (⟨a.val, by omega⟩ : Fin c.L) < ⟨b.val, by omega⟩ := by
        simp only [Fin.lt_def]; omega
      exact c.hIrow _ _ hlt
    · rw [dif_neg hb]
      by_cases hbe : b.val = t
      · rw [dif_pos hbe]
        exact hbelow ⟨a.val, by omega⟩ ha
      · rw [dif_neg hbe]
        have hb1 : b.val - 1 < c.L := by omega
        have hb2 : t ≤ b.val - 1 := by omega
        exact lt_trans (hbelow ⟨a.val, by omega⟩ ha) (habove ⟨b.val - 1, hb1⟩ hb2)
  · rw [dif_neg ha]
    by_cases hae : a.val = t
    · rw [dif_pos hae]
      by_cases hb : b.val < t
      · omega
      · rw [dif_neg hb]
        by_cases hbe : b.val = t
        · omega
        · rw [dif_neg hbe]
          have hb1 : b.val - 1 < c.L := by omega
          have hb2 : t ≤ b.val - 1 := by omega
          exact habove ⟨b.val - 1, hb1⟩ hb2
    · rw [dif_neg hae]
      by_cases hb : b.val < t
      · omega
      · rw [dif_neg hb]
        by_cases hbe : b.val = t
        · omega
        · rw [dif_neg hbe]
          have hlt : (⟨a.val - 1, by omega⟩ : Fin c.L) < ⟨b.val - 1, by omega⟩ := by
            simp only [Fin.lt_def]; omega
          exact c.hIrow _ _ hlt

lemma IinsCol_strict (j : Fin c.D) (t : ℕ) (ht : t ≤ c.L)
    (hbelow : ∀ i : Fin c.L, i.val < t → c.col i < c.col2 j)
    (habove : ∀ i : Fin c.L, t ≤ i.val → c.col2 j < c.col i) :
    ∀ a b : Fin (c.L + 1), a < b → c.IinsCol j t ht a < c.IinsCol j t ht b := by
  intro a b hab
  have hav : a.val < b.val := hab
  simp only [IinsCol]
  by_cases ha : a.val < t
  · rw [dif_pos ha]
    by_cases hb : b.val < t
    · rw [dif_pos hb]
      have hlt : (⟨a.val, by omega⟩ : Fin c.L) < ⟨b.val, by omega⟩ := by
        simp only [Fin.lt_def]; omega
      exact c.hIcol _ _ hlt
    · rw [dif_neg hb]
      by_cases hbe : b.val = t
      · rw [dif_pos hbe]
        exact hbelow ⟨a.val, by omega⟩ ha
      · rw [dif_neg hbe]
        have hb1 : b.val - 1 < c.L := by omega
        have hb2 : t ≤ b.val - 1 := by omega
        exact lt_trans (hbelow ⟨a.val, by omega⟩ ha) (habove ⟨b.val - 1, hb1⟩ hb2)
  · rw [dif_neg ha]
    by_cases hae : a.val = t
    · rw [dif_pos hae]
      by_cases hb : b.val < t
      · omega
      · rw [dif_neg hb]
        by_cases hbe : b.val = t
        · omega
        · rw [dif_neg hbe]
          have hb1 : b.val - 1 < c.L := by omega
          have hb2 : t ≤ b.val - 1 := by omega
          exact habove ⟨b.val - 1, hb1⟩ hb2
    · rw [dif_neg hae]
      by_cases hb : b.val < t
      · omega
      · rw [dif_neg hb]
        by_cases hbe : b.val = t
        · omega
        · rw [dif_neg hbe]
          have hlt : (⟨a.val - 1, by omega⟩ : Fin c.L) < ⟨b.val - 1, by omega⟩ := by
            simp only [Fin.lt_def]; omega
          exact c.hIcol _ _ hlt

/-! ## Nonvanishing of `d` and `e` -/

lemma d_ne_zero (i : Fin c.L) : c.d i ≠ 0 := by
  intro h0
  have hAB : c.A i = c.Bc i := by have := c.d_eq i; omega
  have ht : c.A i ≤ c.D := hAB ▸ c.Bc_le i
  have hbelow : ∀ j : Fin c.D, j.val < c.A i → c.row2 j < c.row i := by
    intro j hj
    exact c.mem_A_iff.mpr hj
  have habove : ∀ j : Fin c.D, c.A i ≤ j.val → c.row i < c.row2 j := by
    intro j hj
    exact lt_of_le_of_ne (le_of_not_gt (c.not_mem_A hj)) (c.row_ne i j)
  have hbelowc : ∀ j : Fin c.D, j.val < c.A i → c.col i < c.col2 j := by
    intro j hj
    exact c.mem_B_iff.mpr (by omega)
  have habovec : ∀ j : Fin c.D, c.A i ≤ j.val → c.col2 j < c.col i := by
    intro j hj
    exact lt_of_le_of_ne (le_of_not_gt (c.not_mem_B (by omega))) (Ne.symm (c.col_ne i j))
  have hmem : ∀ k : Fin (c.D + 1), (c.JinsRow i (c.A i) ht k, c.JinsCol i (c.A i) ht k) ∈ c.black :=
    fun k => c.Jins_mem i (c.A i) ht k
  have hrow := c.JinsRow_strict i (c.A i) ht hbelow habove
  have hcol := c.JinsCol_strict i (c.A i) ht hbelowc habovec
  have := c.hDmax (c.D + 1) (c.JinsRow i (c.A i) ht) (c.JinsCol i (c.A i) ht) hmem hrow hcol
  omega

lemma e_ne_zero (j : Fin c.D) : c.e j ≠ 0 := by
  intro h0
  have hCD : c.Cc j = c.Dc j := by have := c.e_eq j; omega
  have ht : c.Cc j ≤ c.L := hCD ▸ c.Dc_le j
  have hbelow : ∀ i : Fin c.L, i.val < c.Cc j → c.row i < c.row2 j := by
    intro i hi
    exact c.mem_C_iff.mpr hi
  have habove : ∀ i : Fin c.L, c.Cc j ≤ i.val → c.row2 j < c.row i := by
    intro i hi
    exact lt_of_le_of_ne (le_of_not_gt (c.not_mem_C hi)) (Ne.symm (c.row_ne i j))
  have hbelowc : ∀ i : Fin c.L, i.val < c.Cc j → c.col i < c.col2 j := by
    intro i hi
    exact c.mem_D_iff.mpr (by omega)
  have habovec : ∀ i : Fin c.L, c.Cc j ≤ i.val → c.col2 j < c.col i := by
    intro i hi
    exact lt_of_le_of_ne (le_of_not_gt (c.not_mem_D (by omega))) (Ne.symm (c.col_ne i j))
  have hmem : ∀ k : Fin (c.L + 1), (c.IinsRow j (c.Cc j) ht k, c.IinsCol j (c.Cc j) ht k) ∈ c.black :=
    fun k => c.Iins_mem j (c.Cc j) ht k
  have hrow := c.IinsRow_strict j (c.Cc j) ht hbelow habove
  have hcol := c.IinsCol_strict j (c.Cc j) ht hbelowc habovec
  have := c.hLmax (c.L + 1) (c.IinsRow j (c.Cc j) ht) (c.IinsCol j (c.Cc j) ht) hmem hrow hcol
  omega


/-! ## Positive black cells are above negative ones -/

/-- A black cell is *positive* if it is an `I`-cell with `d i < 0` or a `J`-cell with `0 < e j`. -/
def IsPos (x : Point n) : Prop :=
  (∃ i : Fin c.L, (c.row i, c.col i) = x ∧ c.d i < 0) ∨
  (∃ j : Fin c.D, (c.row2 j, c.col2 j) = x ∧ 0 < c.e j)

lemma isPos_I (i : Fin c.L) : c.IsPos (c.row i, c.col i) ↔ c.d i < 0 := by
  constructor
  · rintro (⟨i', hi', hd⟩ | ⟨j, hj, he⟩)
    · have hii : i' = i := c.row_inj hi'
      rwa [hii] at hd
    · exact absurd hj.symm (c.I_ne_J i j)
  · intro h; exact Or.inl ⟨i, rfl, h⟩

lemma isPos_J (j : Fin c.D) : c.IsPos (c.row2 j, c.col2 j) ↔ 0 < c.e j := by
  constructor
  · rintro (⟨i, hi, hd⟩ | ⟨j', hj', he⟩)
    · exact absurd hi (c.I_ne_J i j)
    · have hjj : j' = j := c.row2_inj hj'
      rwa [hjj] at he
  · intro h; exact Or.inr ⟨j, rfl, h⟩

lemma pos_row_lt {x y : Point n} (hx : x ∈ c.black) (hy : y ∈ c.black)
    (hpx : c.IsPos x) (hpy : ¬ c.IsPos y) : x.1 < y.1 := by
  rcases c.hcover x hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rcases c.hcover y hy with ⟨i', rfl⟩ | ⟨j', rfl⟩
    · have hd : c.d i < 0 := (c.isPos_I i).mp hpx
      have hd' : ¬ (c.d i' < 0) := fun h => hpy ((c.isPos_I i').mpr h)
      have hdpos : 0 < c.d i' := by
        rcases lt_trichotomy (c.d i') 0 with h | h | h
        · exact absurd h hd'
        · exact absurd h (c.d_ne_zero i')
        · exact h
      have hi : i.val < c.k := (c.d_neg_iff i).mp hd
      have hi' : c.k ≤ i'.val := by
        by_contra hlt; push_neg at hlt
        exact hd' ((c.d_neg_iff i').mpr hlt)
      exact c.hIrow i i' (by show i.val < i'.val; omega)
    · have hd : c.d i < 0 := (c.isPos_I i).mp hpx
      have he : ¬ (0 < c.e j') := fun h => hpy ((c.isPos_J j').mpr h)
      have heneg : c.e j' < 0 := by
        rcases lt_trichotomy (c.e j') 0 with h | h | h
        · exact h
        · exact absurd h (c.e_ne_zero j')
        · exact absurd h he
      exact c.cmp_neg_neg hd heneg
  · rcases c.hcover y hy with ⟨i', rfl⟩ | ⟨j', rfl⟩
    · have he : 0 < c.e j := (c.isPos_J j).mp hpx
      have hd' : ¬ (c.d i' < 0) := fun h => hpy ((c.isPos_I i').mpr h)
      have hdpos : 0 < c.d i' := by
        rcases lt_trichotomy (c.d i') 0 with h | h | h
        · exact absurd h hd'
        · exact absurd h (c.d_ne_zero i')
        · exact h
      exact c.cmp_pos_pos hdpos he
    · have he : 0 < c.e j := (c.isPos_J j).mp hpx
      have he' : ¬ (0 < c.e j') := fun h => hpy ((c.isPos_J j').mpr h)
      have he'neg : c.e j' < 0 := by
        rcases lt_trichotomy (c.e j') 0 with h | h | h
        · exact h
        · exact absurd h (c.e_ne_zero j')
        · exact absurd h he'
      have hj : j.val < c.m := (c.e_pos_iff j).mp he
      have hj' : c.m ≤ j'.val := by
        by_contra hlt; push_neg at hlt
        exact he' ((c.e_pos_iff j').mpr hlt)
      exact c.hJrow j j' (by show j.val < j'.val; omega)

/-- The positive black cells. -/
noncomputable def PosSet : Finset (Point n) := by
  classical exact c.black.filter c.IsPos

lemma mem_PosSet {x : Point n} : x ∈ c.PosSet ↔ x ∈ c.black ∧ c.IsPos x := by
  classical
  rw [PosSet, Finset.mem_filter]

lemma PosSet_subset : c.PosSet ⊆ c.black := fun x hx => (c.mem_PosSet.mp hx).1

lemma PosSet_card : c.PosSet.card = c.u := by
  classical
  have himgI : c.PosSet ∩ c.I
      = (univ.filter (fun i : Fin c.L => c.d i < 0)).image (fun i => (c.row i, c.col i)) := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_inter] at hx
      obtain ⟨hxP, hxI⟩ := hx
      obtain ⟨hxb, hpos⟩ := c.mem_PosSet.mp hxP
      obtain ⟨i, hi⟩ := c.mem_I.mp hxI
      have hpos' : c.IsPos (c.row i, c.col i) := by rwa [← hi] at hpos
      exact Finset.mem_image.mpr ⟨i, by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ i, (c.isPos_I i).mp hpos'⟩, hi⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_inter, c.mem_PosSet]
      exact ⟨⟨c.hI i, (c.isPos_I i).mpr (by simpa using hi)⟩, c.mem_I.mpr ⟨i, rfl⟩⟩
  have himgJ : c.PosSet ∩ c.J
      = (univ.filter (fun j : Fin c.D => 0 < c.e j)).image (fun j => (c.row2 j, c.col2 j)) := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_inter] at hx
      obtain ⟨hxP, hxJ⟩ := hx
      obtain ⟨hxb, hpos⟩ := c.mem_PosSet.mp hxP
      obtain ⟨j, hj⟩ := c.mem_J.mp hxJ
      have hpos' : c.IsPos (c.row2 j, c.col2 j) := by rwa [← hj] at hpos
      exact Finset.mem_image.mpr ⟨j, by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ j, (c.isPos_J j).mp hpos'⟩, hj⟩
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_inter, c.mem_PosSet]
      exact ⟨⟨c.hJ j, (c.isPos_J j).mpr (by simpa using hj)⟩, c.mem_J.mpr ⟨j, rfl⟩⟩
  have hdisj : Disjoint (c.PosSet ∩ c.I) (c.PosSet ∩ c.J) :=
    Disjoint.mono (Finset.inter_subset_right) (Finset.inter_subset_right) c.disjoint
  have hcoverP : c.PosSet = (c.PosSet ∩ c.I) ∪ (c.PosSet ∩ c.J) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxb, hpos⟩ := c.mem_PosSet.mp hx
      rcases c.hcover x hxb with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Finset.mem_union_left _ (by rw [Finset.mem_inter]; exact ⟨hx, c.mem_I.mpr ⟨i, rfl⟩⟩)
      · exact Finset.mem_union_right _ (by rw [Finset.mem_inter]; exact ⟨hx, c.mem_J.mpr ⟨j, rfl⟩⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_inter.mp h).1
      · exact (Finset.mem_inter.mp h).1
  rw [hcoverP, Finset.card_union_of_disjoint hdisj, himgI, himgJ,
    Finset.card_image_of_injOn (fun a _ b _ h => c.row_inj h),
    Finset.card_image_of_injOn (fun a _ b _ h => c.row2_inj h)]
  simp [k, m, u]

/-- A black cell is above the cut exactly when it is positive. -/
lemma row_lt_u_iff {x : Point n} (hx : x ∈ c.black) : x.1.val < c.u ↔ c.IsPos x := by
  classical
  constructor
  · intro hxlt
    by_contra hpos
    have hsub : c.PosSet.image (fun z => z.1) ⊆ Finset.Iio x.1 := by
      intro r hr
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_Iio]
      exact c.pos_row_lt (c.mem_PosSet.mp hy).1 hx (c.mem_PosSet.mp hy).2 hpos
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    have himgcard : (c.PosSet.image (fun z => z.1)).card = c.PosSet.card := by
      rw [Finset.card_image_of_injOn]
      intro a ha b hb hab
      exact c.hrow a (c.mem_PosSet.mp ha).1 b (c.mem_PosSet.mp hb).1 hab
    rw [himgcard, c.PosSet_card] at hcard
    omega
  · intro hpos
    by_contra hlt
    push_neg at hlt
    have hN : c.black.filter (fun y => ¬ c.IsPos y) = c.black \ c.PosSet := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_sdiff, c.mem_PosSet]
      tauto
    have hNcard : (c.black.filter (fun y => ¬ c.IsPos y)).card = n - c.u := by
      rw [hN, Finset.card_sdiff_of_subset c.PosSet_subset, c.hcard, c.PosSet_card]
    have hsub : (c.black.filter (fun y => ¬ c.IsPos y)).image (fun z => z.1) ⊆ Finset.Ioi x.1 := by
      intro r hr
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_Ioi]
      exact c.pos_row_lt hx (Finset.mem_filter.mp hy).1 hpos (Finset.mem_filter.mp hy).2
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Ioi] at hcard
    have himgcard : ((c.black.filter (fun y => ¬ c.IsPos y)).image (fun z => z.1)).card
        = n - c.u := by
      rw [Finset.card_image_of_injOn]
      · exact hNcard
      · intro a ha b hb hab
        exact c.hrow a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
    rw [himgcard] at hcard
    omega

lemma row_lt_u_I (i : Fin c.L) : (c.row i).val < c.u ↔ i.val < c.k := by
  rw [c.row_lt_u_iff (c.hI i), c.isPos_I i, c.d_neg_iff i]

lemma row_lt_u_J (j : Fin c.D) : (c.row2 j).val < c.u ↔ j.val < c.m := by
  rw [c.row_lt_u_iff (c.hJ j), c.isPos_J j, c.e_pos_iff j]

/-- The topmost black cell is positive. -/
lemma exists_pos_row_zero : ∃ x ∈ c.black, x.1.val = 0 ∧ c.IsPos x := by
  obtain ⟨s, hs⟩ := c.exists_row ⟨0, c.hn⟩
  refine ⟨(⟨0, c.hn⟩, s), hs, rfl, ?_⟩
  rcases c.hcover (⟨0, c.hn⟩, s) hs with ⟨i, hi⟩ | ⟨j, hj⟩
  · left
    refine ⟨i, hi, ?_⟩
    have hrowi : c.row i = ⟨0, c.hn⟩ := congrArg Prod.fst hi
    have hrowv : (c.row i).val = 0 := by rw [hrowi]
    have hA : c.A i = 0 := by
      rw [A, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      rw [Finset.mem_filter] at hj
      omega
    have hB0 : 0 < c.Bc i := by
      apply Nat.pos_of_ne_zero
      intro hB
      exact c.d_ne_zero i (by rw [c.d_eq i, hA, hB]; simp)
    rw [c.d_eq i, hA]
    have : (0:ℤ) < (c.Bc i : ℤ) := by exact_mod_cast hB0
    omega
  · right
    refine ⟨j, hj, ?_⟩
    have hrowj : c.row2 j = ⟨0, c.hn⟩ := congrArg Prod.fst hj
    have hrowv : (c.row2 j).val = 0 := by rw [hrowj]
    have hC : c.Cc j = 0 := by
      rw [Cc, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      rw [Finset.mem_filter] at hi
      omega
    have hD0 : 0 < c.Dc j := by
      apply Nat.pos_of_ne_zero
      intro hD
      exact c.e_ne_zero j (by rw [c.e_eq j, hC, hD]; simp)
    rw [c.e_eq j, hC]
    have : (0:ℤ) < (c.Dc j : ℤ) := by exact_mod_cast hD0
    omega

/-- The bottommost black cell is negative. -/
lemma exists_neg_row_last : ∃ x ∈ c.black, x.1.val = n - 1 ∧ ¬ c.IsPos x := by
  have hn : 0 < n := c.hn
  obtain ⟨s, hs⟩ := c.exists_row ⟨n - 1, by omega⟩
  refine ⟨(⟨n - 1, by omega⟩, s), hs, rfl, ?_⟩
  rcases c.hcover (⟨n - 1, by omega⟩, s) hs with ⟨i, hi⟩ | ⟨j, hj⟩
  · intro hpos
    have hpos' : c.IsPos (c.row i, c.col i) := by rwa [← hi] at hpos
    have hd : c.d i < 0 := (c.isPos_I i).mp hpos'
    have hrowi : c.row i = ⟨n - 1, by omega⟩ := congrArg Prod.fst hi
    have hrowv : (c.row i).val = n - 1 := by rw [hrowi]
    have hA : c.A i = c.D := by
      rw [A]
      have huniv : (univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val)) = univ := by
        apply Finset.eq_univ_of_forall
        intro j
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ j, ?_⟩
        have hne : c.row2 j ≠ c.row i := fun h => c.row_ne i j h.symm
        have hnev : (c.row2 j).val ≠ (c.row i).val := fun h => hne (Fin.ext h)
        have := (c.row2 j).isLt
        omega
      rw [huniv]; simp
    rw [c.d_eq i, hA] at hd
    have hcast : (c.Bc i : ℤ) ≤ (c.D : ℤ) := by exact_mod_cast c.Bc_le i
    omega
  · intro hpos
    have hpos' : c.IsPos (c.row2 j, c.col2 j) := by rwa [← hj] at hpos
    have he : 0 < c.e j := (c.isPos_J j).mp hpos'
    have hrowj : c.row2 j = ⟨n - 1, by omega⟩ := congrArg Prod.fst hj
    have hrowv : (c.row2 j).val = n - 1 := by rw [hrowj]
    have hC : c.Cc j = c.L := by
      rw [Cc]
      have huniv : (univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val)) = univ := by
        apply Finset.eq_univ_of_forall
        intro i
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ i, ?_⟩
        have hne : c.row i ≠ c.row2 j := c.row_ne i j
        have hnev : (c.row i).val ≠ (c.row2 j).val := fun h => hne (Fin.ext h)
        have := (c.row i).isLt
        omega
      rw [huniv]; simp
    rw [c.e_eq j, hC] at he
    have hcast : (c.Dc j : ℤ) ≤ (c.L : ℤ) := by exact_mod_cast c.Dc_le j
    omega

/-- `1 ≤ u`. -/
lemma one_le_u : 1 ≤ c.u := by
  obtain ⟨x, hx, h0, hpos⟩ := c.exists_pos_row_zero
  have hlt : x.1.val < c.u := (c.row_lt_u_iff hx).mpr hpos
  omega

/-- `u ≤ n - 1`. -/
lemma u_le : c.u ≤ n - 1 := by
  obtain ⟨x, hx, hlast, hneg⟩ := c.exists_neg_row_last
  have hlt : ¬ (x.1.val < c.u) := fun h => hneg ((c.row_lt_u_iff hx).mp h)
  omega


/-! ## The column cut: left cells are left of right cells -/

/-- A black cell is *left* if it is an `I`-cell with `d i < 0` or a `J`-cell with `e j < 0`. -/
def IsLeft (x : Point n) : Prop :=
  (∃ i : Fin c.L, (c.row i, c.col i) = x ∧ c.d i < 0) ∨
  (∃ j : Fin c.D, (c.row2 j, c.col2 j) = x ∧ c.e j < 0)

lemma isLeft_I (i : Fin c.L) : c.IsLeft (c.row i, c.col i) ↔ c.d i < 0 := by
  constructor
  · rintro (⟨i', hi', hd⟩ | ⟨j, hj, he⟩)
    · have hii : i' = i := c.row_inj hi'
      rwa [hii] at hd
    · exact absurd hj.symm (c.I_ne_J i j)
  · intro h; exact Or.inl ⟨i, rfl, h⟩

lemma isLeft_J (j : Fin c.D) : c.IsLeft (c.row2 j, c.col2 j) ↔ c.e j < 0 := by
  constructor
  · rintro (⟨i, hi, hd⟩ | ⟨j', hj', he⟩)
    · exact absurd hi (c.I_ne_J i j)
    · have hjj : j' = j := c.row2_inj hj'
      rwa [hjj] at he
  · intro h; exact Or.inr ⟨j, rfl, h⟩

lemma left_col_lt {x y : Point n} (hx : x ∈ c.black) (hy : y ∈ c.black)
    (hpx : c.IsLeft x) (hpy : ¬ c.IsLeft y) : x.2 < y.2 := by
  rcases c.hcover x hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rcases c.hcover y hy with ⟨i', rfl⟩ | ⟨j', rfl⟩
    · have hd : c.d i < 0 := (c.isLeft_I i).mp hpx
      have hd' : ¬ (c.d i' < 0) := fun h => hpy ((c.isLeft_I i').mpr h)
      have hdpos : 0 < c.d i' := by
        rcases lt_trichotomy (c.d i') 0 with h | h | h
        · exact absurd h hd'
        · exact absurd h (c.d_ne_zero i')
        · exact h
      have hi : i.val < c.k := (c.d_neg_iff i).mp hd
      have hi' : c.k ≤ i'.val := by
        by_contra hlt; push_neg at hlt
        exact hd' ((c.d_neg_iff i').mpr hlt)
      exact c.hIcol i i' (by show i.val < i'.val; omega)
    · have hd : c.d i < 0 := (c.isLeft_I i).mp hpx
      have he : ¬ (c.e j' < 0) := fun h => hpy ((c.isLeft_J j').mpr h)
      have hepos : 0 < c.e j' := by
        rcases lt_trichotomy (c.e j') 0 with h | h | h
        · exact absurd h he
        · exact absurd h (c.e_ne_zero j')
        · exact h
      exact c.cmp_neg_pos hd hepos
  · rcases c.hcover y hy with ⟨i', rfl⟩ | ⟨j', rfl⟩
    · have he : c.e j < 0 := (c.isLeft_J j).mp hpx
      have hd' : ¬ (c.d i' < 0) := fun h => hpy ((c.isLeft_I i').mpr h)
      have hdpos : 0 < c.d i' := by
        rcases lt_trichotomy (c.d i') 0 with h | h | h
        · exact absurd h hd'
        · exact absurd h (c.d_ne_zero i')
        · exact h
      exact c.cmp_pos_neg hdpos he
    · have he : c.e j < 0 := (c.isLeft_J j).mp hpx
      have he' : ¬ (c.e j' < 0) := fun h => hpy ((c.isLeft_J j').mpr h)
      have he'pos : 0 < c.e j' := by
        rcases lt_trichotomy (c.e j') 0 with h | h | h
        · exact absurd h he'
        · exact absurd h (c.e_ne_zero j')
        · exact h
      have hj : ¬ (j.val < c.m) := fun hlt => absurd ((c.e_pos_iff j).mpr hlt) (not_lt.mpr (le_of_lt he))
      have hj' : j'.val < c.m := (c.e_pos_iff j').mp he'pos
      exact c.hJcol j' j (by show j'.val < j.val; omega)

/-- The left black cells. -/
noncomputable def LeftSet : Finset (Point n) := by
  classical exact c.black.filter c.IsLeft

lemma mem_LeftSet {x : Point n} : x ∈ c.LeftSet ↔ x ∈ c.black ∧ c.IsLeft x := by
  classical
  rw [LeftSet, Finset.mem_filter]

lemma LeftSet_subset : c.LeftSet ⊆ c.black := fun x hx => (c.mem_LeftSet.mp hx).1

lemma e_neg_card : (univ.filter (fun j : Fin c.D => c.e j < 0)).card = c.D - c.m := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin c.D)))
    (p := fun j : Fin c.D => 0 < c.e j)
  have hnot : (univ.filter (fun j : Fin c.D => ¬ (0 < c.e j)))
      = (univ.filter (fun j : Fin c.D => c.e j < 0)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (c.e_ne_zero j),
      fun h => not_lt.mpr (le_of_lt h)⟩
  rw [hnot] at h
  rw [show (univ : Finset (Fin c.D)).card = c.D from by simp] at h
  have hm : (univ.filter (fun j : Fin c.D => 0 < c.e j)).card = c.m := rfl
  omega

lemma LeftSet_card : c.LeftSet.card = c.v := by
  classical
  have himgI : c.LeftSet ∩ c.I
      = (univ.filter (fun i : Fin c.L => c.d i < 0)).image (fun i => (c.row i, c.col i)) := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_inter] at hx
      obtain ⟨hxP, hxI⟩ := hx
      obtain ⟨hxb, hleft⟩ := c.mem_LeftSet.mp hxP
      obtain ⟨i, hi⟩ := c.mem_I.mp hxI
      have hleft' : c.IsLeft (c.row i, c.col i) := by rwa [← hi] at hleft
      exact Finset.mem_image.mpr ⟨i, by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ i, (c.isLeft_I i).mp hleft'⟩, hi⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_inter, c.mem_LeftSet]
      exact ⟨⟨c.hI i, (c.isLeft_I i).mpr (by simpa using hi)⟩, c.mem_I.mpr ⟨i, rfl⟩⟩
  have himgJ : c.LeftSet ∩ c.J
      = (univ.filter (fun j : Fin c.D => c.e j < 0)).image (fun j => (c.row2 j, c.col2 j)) := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_inter] at hx
      obtain ⟨hxP, hxJ⟩ := hx
      obtain ⟨hxb, hleft⟩ := c.mem_LeftSet.mp hxP
      obtain ⟨j, hj⟩ := c.mem_J.mp hxJ
      have hleft' : c.IsLeft (c.row2 j, c.col2 j) := by rwa [← hj] at hleft
      exact Finset.mem_image.mpr ⟨j, by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ j, (c.isLeft_J j).mp hleft'⟩, hj⟩
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_inter, c.mem_LeftSet]
      exact ⟨⟨c.hJ j, (c.isLeft_J j).mpr (by simpa using hj)⟩, c.mem_J.mpr ⟨j, rfl⟩⟩
  have hdisj : Disjoint (c.LeftSet ∩ c.I) (c.LeftSet ∩ c.J) :=
    Disjoint.mono (Finset.inter_subset_right) (Finset.inter_subset_right) c.disjoint
  have hcoverL : c.LeftSet = (c.LeftSet ∩ c.I) ∪ (c.LeftSet ∩ c.J) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxb, hleft⟩ := c.mem_LeftSet.mp hx
      rcases c.hcover x hxb with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Finset.mem_union_left _ (by rw [Finset.mem_inter]; exact ⟨hx, c.mem_I.mpr ⟨i, rfl⟩⟩)
      · exact Finset.mem_union_right _ (by rw [Finset.mem_inter]; exact ⟨hx, c.mem_J.mpr ⟨j, rfl⟩⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_inter.mp h).1
      · exact (Finset.mem_inter.mp h).1
  rw [hcoverL, Finset.card_union_of_disjoint hdisj, himgI, himgJ,
    Finset.card_image_of_injOn (fun a _ b _ h => c.row_inj h),
    Finset.card_image_of_injOn (fun a _ b _ h => c.row2_inj h), c.e_neg_card]
  simp [k, v]

/-- A black cell is left of the cut exactly when it is left. -/
lemma col_lt_v_iff {x : Point n} (hx : x ∈ c.black) : x.2.val < c.v ↔ c.IsLeft x := by
  classical
  constructor
  · intro hxlt
    by_contra hleft
    have hsub : c.LeftSet.image (fun z => z.2) ⊆ Finset.Iio x.2 := by
      intro r hr
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_Iio]
      exact c.left_col_lt (c.mem_LeftSet.mp hy).1 hx (c.mem_LeftSet.mp hy).2 hleft
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    have himgcard : (c.LeftSet.image (fun z => z.2)).card = c.LeftSet.card := by
      rw [Finset.card_image_of_injOn]
      intro a ha b hb hab
      exact c.hcol a (c.mem_LeftSet.mp ha).1 b (c.mem_LeftSet.mp hb).1 hab
    rw [himgcard, c.LeftSet_card] at hcard
    omega
  · intro hleft
    by_contra hlt
    push_neg at hlt
    have hN : c.black.filter (fun y => ¬ c.IsLeft y) = c.black \ c.LeftSet := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_sdiff, c.mem_LeftSet]
      tauto
    have hNcard : (c.black.filter (fun y => ¬ c.IsLeft y)).card = n - c.v := by
      rw [hN, Finset.card_sdiff_of_subset c.LeftSet_subset, c.hcard, c.LeftSet_card]
    have hsub : (c.black.filter (fun y => ¬ c.IsLeft y)).image (fun z => z.2) ⊆ Finset.Ioi x.2 := by
      intro r hr
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_Ioi]
      exact c.left_col_lt hx (Finset.mem_filter.mp hy).1 hleft (Finset.mem_filter.mp hy).2
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Ioi] at hcard
    have himgcard : ((c.black.filter (fun y => ¬ c.IsLeft y)).image (fun z => z.2)).card
        = n - c.v := by
      rw [Finset.card_image_of_injOn]
      · exact hNcard
      · intro a ha b hb hab
        exact c.hcol a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
    rw [himgcard] at hcard
    omega

lemma col_lt_v_I (i : Fin c.L) : (c.col i).val < c.v ↔ i.val < c.k := by
  rw [c.col_lt_v_iff (c.hI i), c.isLeft_I i, c.d_neg_iff i]

lemma col_lt_v_J (j : Fin c.D) : (c.col2 j).val < c.v ↔ ¬ (j.val < c.m) := by
  rw [c.col_lt_v_iff (c.hJ j), c.isLeft_J j]
  constructor
  · intro h jm
    exact absurd ((c.e_pos_iff j).mpr jm) (not_lt.mpr (le_of_lt h))
  · intro h
    by_contra hpos
    have hepos : 0 < c.e j := by
      rcases lt_trichotomy (c.e j) 0 with h' | h' | h'
      · exact absurd h' hpos
      · exact absurd h' (c.e_ne_zero j)
      · exact h'
    exact h ((c.e_pos_iff j).mp hepos)

/-- The leftmost black cell is left. -/
lemma exists_left_col_zero : ∃ x ∈ c.black, x.2.val = 0 ∧ c.IsLeft x := by
  obtain ⟨s, hs⟩ := c.exists_col ⟨0, c.hn⟩
  refine ⟨(s, (⟨0, c.hn⟩ : Fin n)), hs, rfl, ?_⟩
  rcases c.hcover (s, (⟨0, c.hn⟩ : Fin n)) hs with ⟨i, hi⟩ | ⟨j, hj⟩
  · left
    refine ⟨i, hi, ?_⟩
    have hcoli : c.col i = ⟨0, c.hn⟩ := congrArg Prod.snd hi
    have hcolv : (c.col i).val = 0 := by rw [hcoli]
    have hB : c.Bc i = c.D := by
      rw [Bc]
      have huniv : (univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val)) = univ := by
        apply Finset.eq_univ_of_forall
        intro j
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ j, ?_⟩
        have hne : c.col2 j ≠ c.col i := fun h => c.col_ne i j h.symm
        have hnev : (c.col2 j).val ≠ (c.col i).val := fun h => hne (Fin.ext h)
        have := (c.col2 j).isLt
        omega
      rw [huniv]; simp
    have hd0 : c.d i < 0 := by
      have hd := c.d_ne_zero i
      rw [c.d_eq i, hB] at hd ⊢
      have hcast : (c.A i : ℤ) ≤ (c.D : ℤ) := by exact_mod_cast c.A_le i
      omega
    exact hd0
  · right
    refine ⟨j, hj, ?_⟩
    have hcolj : c.col2 j = ⟨0, c.hn⟩ := congrArg Prod.snd hj
    have hcolv : (c.col2 j).val = 0 := by rw [hcolj]
    have hD : c.Dc j = 0 := by
      rw [Dc, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      rw [Finset.mem_filter] at hi
      omega
    have he0 : c.e j < 0 := by
      have he := c.e_ne_zero j
      rw [c.e_eq j, hD] at he ⊢
      have hcast : (c.Cc j : ℤ) ≥ 0 := by exact_mod_cast Nat.zero_le (c.Cc j)
      omega
    exact he0

/-- The rightmost black cell is not left. -/
lemma exists_notleft_col_last : ∃ x ∈ c.black, x.2.val = n - 1 ∧ ¬ c.IsLeft x := by
  have hn : 0 < n := c.hn
  obtain ⟨s, hs⟩ := c.exists_col ⟨n - 1, by omega⟩
  refine ⟨(s, (⟨n - 1, by omega⟩ : Fin n)), hs, rfl, ?_⟩
  rcases c.hcover (s, (⟨n - 1, by omega⟩ : Fin n)) hs with ⟨i, hi⟩ | ⟨j, hj⟩
  · intro hleft
    have hleft' : c.IsLeft (c.row i, c.col i) := by rwa [← hi] at hleft
    have hd : c.d i < 0 := (c.isLeft_I i).mp hleft'
    have hcoli : c.col i = ⟨n - 1, by omega⟩ := congrArg Prod.snd hi
    have hcolv : (c.col i).val = n - 1 := by rw [hcoli]
    have hB : c.Bc i = 0 := by
      rw [Bc, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      rw [Finset.mem_filter] at hj
      omega
    rw [c.d_eq i, hB] at hd
    have hcast : (0:ℤ) ≤ (c.A i : ℤ) := by exact_mod_cast Nat.zero_le (c.A i)
    omega
  · intro hleft
    have hleft' : c.IsLeft (c.row2 j, c.col2 j) := by rwa [← hj] at hleft
    have he : c.e j < 0 := (c.isLeft_J j).mp hleft'
    have hcolj : c.col2 j = ⟨n - 1, by omega⟩ := congrArg Prod.snd hj
    have hcolv : (c.col2 j).val = n - 1 := by rw [hcolj]
    have hD : c.Dc j = c.L := by
      rw [Dc]
      have huniv : (univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val)) = univ := by
        apply Finset.eq_univ_of_forall
        intro i
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ i, ?_⟩
        have hne : c.col i ≠ c.col2 j := c.col_ne i j
        have hnev : (c.col i).val ≠ (c.col2 j).val := fun h => hne (Fin.ext h)
        have := (c.col i).isLt
        omega
      rw [huniv]; simp
    rw [c.e_eq j, hD] at he
    have hcast : (c.Cc j : ℤ) ≤ (c.L : ℤ) := by exact_mod_cast c.Cc_le j
    omega

/-- `1 ≤ v`. -/
lemma one_le_v : 1 ≤ c.v := by
  obtain ⟨x, hx, h0, hleft⟩ := c.exists_left_col_zero
  have hlt : x.2.val < c.v := (c.col_lt_v_iff hx).mpr hleft
  omega

/-- `v ≤ n - 1`. -/
lemma v_le : c.v ≤ n - 1 := by
  obtain ⟨x, hx, hlast, hneg⟩ := c.exists_notleft_col_last
  have hlt : ¬ (x.2.val < c.v) := fun h => hneg ((c.col_lt_v_iff hx).mp h)
  omega


/-- The centre cell `(u-1, v-1)` is white. -/
lemma center_white : ∀ r cc : Fin n, r.val + 1 = c.u → cc.val + 1 = c.v → (r, cc) ∉ c.black := by
  have hu1 := c.one_le_u
  have hv1 := c.one_le_v
  intro r cc hr hc hmem
  rcases c.hcover (r, cc) hmem with ⟨i, hi⟩ | ⟨j, hj⟩
  · have hrowi : c.row i = r := congrArg Prod.fst hi
    have hcoli : c.col i = cc := congrArg Prod.snd hi
    have hrowv : (c.row i).val = c.u - 1 := by rw [hrowi]; omega
    have hcolv : (c.col i).val = c.v - 1 := by rw [hcoli]; omega
    have hi_lt : i.val < c.k := (c.row_lt_u_I i).mp (by rw [hrowv]; omega)
    have hA : (c.A i : ℤ) = (c.u : ℤ) - 1 - (i.val : ℤ) := by
      have := c.rank_row i
      rw [hrowv] at this
      omega
    have hB : (c.Bc i : ℤ) = (c.D : ℤ) + (i.val : ℤ) - ((c.v : ℤ) - 1) := by
      have := c.rank_col i
      rw [hcolv] at this
      have hBle := c.Bc_le i
      omega
    have hmle : c.m ≤ c.D := by
      rw [m]
      simpa using Finset.card_le_univ (univ.filter (fun j : Fin c.D => 0 < c.e j))
    have huv : (c.u : ℤ) + (c.v : ℤ) = 2 * (c.k : ℤ) + (c.D : ℤ) := by
      simp only [u, v]
      omega
    have hcalc : c.d i = 2 * ((c.k : ℤ) - 1 - (i.val : ℤ)) := by
      rw [c.d_eq i]
      omega
    have hdneg : c.d i < 0 := (c.d_neg_iff i).mpr hi_lt
    omega
  · have hrowj : c.row2 j = r := congrArg Prod.fst hj
    have hcolj : c.col2 j = cc := congrArg Prod.snd hj
    have hrowv : (c.row2 j).val = c.u - 1 := by rw [hrowj]; omega
    have hcolv : (c.col2 j).val = c.v - 1 := by rw [hcolj]; omega
    have hj_lt : j.val < c.m := (c.row_lt_u_J j).mp (by rw [hrowv]; omega)
    have hq_lt : (c.col2 j).val < c.v := by rw [hcolv]; omega
    exact ((c.col_lt_v_J j).mp hq_lt) hj_lt

end CutData

end Submission.Obl.FoolingSlackOne__rigid_L4_cut

open Submission.Obl.FoolingSlackOne__rigid_L4_cut in
theorem Submission.FoolingSlackOne.rigid_L4_cut : ∀ (n : ℕ), 9 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → (∀ x : Imo2025P6.Point n, x ∈ all_black → ¬ ((∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ x)))) → (L = 4) → ∃ u v : ℕ, 1 ≤ u ∧ u ≤ n - 1 ∧ 1 ≤ v ∧ v ≤ n - 1 ∧ (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) ∧ (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) ∧ (∀ r c : Fin n, r.val + 1 = u → c.val + 1 = v → (r, c) ∉ all_black) := by
  intro n hn9 all_black hcard hrowInj hcolInj L D row col row2 col2
    hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hsum hcover hess hL4
  have hrow' : ∀ p ∈ all_black, ∀ q ∈ all_black, p.1 = q.1 → p = q :=
    fun p hp q hq h => hrowInj p hp q hq (by rw [h])
  have hcol' : ∀ p ∈ all_black, ∀ q ∈ all_black, p.2 = q.2 → p = q :=
    fun p hp q hq h => hcolInj p hp q hq (by rw [h])
  let c : CutData n :=
    { hn := by omega
      black := all_black
      L := L
      D := D
      row := row
      col := col
      row2 := row2
      col2 := col2
      hcard := hcard
      hrow := hrow'
      hcol := hcol'
      hI := hI
      hIrow := hIrow
      hIcol := hIcol
      hJ := hJ
      hJrow := hJrow
      hJcol := hJcol
      hLmax := hLmax
      hDmax := hDmax
      hsum := hsum
      hcover := hcover
      hess := hess }
  refine ⟨c.u, c.v, c.one_le_u, c.u_le, c.one_le_v, c.v_le, ?_, ?_, ?_⟩
  · intro i
    exact (c.row_lt_u_I i).trans (c.col_lt_v_I i).symm
  · intro j
    rw [c.row_lt_u_J j]
    constructor
    · intro hj
      exact not_lt.mp (fun hlt => ((c.col_lt_v_J j).mp hlt) hj)
    · intro hv
      by_contra hj
      exact (not_lt.mpr hv) ((c.col_lt_v_J j).mpr hj)
  · exact c.center_white
