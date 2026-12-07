import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingStructure
set_option linter.unusedVariables false

/-!
# Rank functions for `Submission.FoolingSlackLD5.boxes`

A black set `all_black` of `n` cells of the `n × n` board with no two in a row and no two in a
column, an increasing chain `row, col : Fin L → Fin n` and a decreasing chain
`row2 col2 : Fin D → Fin n` of black cells, both maximal, with `L + D = n`.

The four rank functions

* `A i = #{j : row2 j < row i}` (J-cells above `x_i`),
* `Bc i = #{j : col i < col2 j}` (J-cells right of `x_i`),
* `Cc j = #{i : row i < row2 j}` (I-cells above `y_j`),
* `Dc j = #{i : col i < col2 j}` (I-cells left of `y_j`),

and the four rank identities `row i = A i + i`, `row2 j = Cc j + j`,
`col i = (D - Bc i) + i`, `col2 j = Dc j + (D - 1 - j)`.

The identities are derived from the four cardinality hypotheses of the frozen statement
(`hA`, `hB`, `hC`, `hD` below) together with the strict monotonicity of the chains.
-/

namespace Submission.Obl.FoolingSlackLD5__boxes

open Finset Imo2025P6

variable {n : ℕ}

/-! ## The index of a monotone chain is at most its value -/

/-- A strictly increasing map on `Fin M` is inflationary on the index. -/
lemma le_val_of_strictMono {M : ℕ} {f : Fin M → Fin n}
    (hf : ∀ i j : Fin M, i < j → f i < f j) : ∀ (k : ℕ) (hk : k < M), k ≤ (f ⟨k, hk⟩).val := by
  intro k
  induction k with
  | zero => intro hk; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    have hk' : k < M := Nat.lt_trans (Nat.lt_succ_self k) hk
    have h1 : (f ⟨k, hk'⟩).val < (f ⟨k + 1, hk⟩).val := by
      have h := hf ⟨k, hk'⟩ ⟨k + 1, hk⟩ (by simp [Fin.lt_def])
      simpa using h
    have h2 : k ≤ (f ⟨k, hk'⟩).val := ih hk'
    omega

/-- A strictly decreasing map on `Fin M` sends `i` to a value at least `M - 1 - i`. -/
lemma le_rev_of_strictAnti {M : ℕ} {f : Fin M → Fin n}
    (hf : ∀ i j : Fin M, i < j → f j < f i) (i : Fin M) :
    M - 1 - i.val ≤ (f i).val := by
  have hinj : Set.InjOn f (↑(Finset.Ici i) : Set (Fin M)) := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hab (ne_of_gt (hf a b h))
    · exact absurd hab (ne_of_lt (hf b a h))
  have hsub : (Finset.Ici i).image f ⊆ Finset.Iic (f i) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Ici] at ha
    rw [Finset.mem_Iic]
    rcases lt_or_eq_of_le ha with h | h
    · exact le_of_lt (hf i a h)
    · rw [h]
  have h1 : ((Finset.Ici i).image f).card = (Finset.Ici i).card :=
    Finset.card_image_of_injOn hinj
  have h2 := Finset.card_le_card hsub
  rw [h1, Fin.card_Ici, Fin.card_Iic] at h2
  omega

/-! ## Monotonicity helpers -/

/-- A strictly increasing map is monotone on values. -/
lemma le_val_of_le {M : ℕ} {f : Fin M → Fin n}
    (hf : ∀ i j : Fin M, i < j → f i < f j) {a b : Fin M} (h : a ≤ b) : (f a).val ≤ (f b).val := by
  rcases lt_or_eq_of_le h with h' | h'
  · exact le_of_lt (hf a b h')
  · rw [h']

/-- A strictly decreasing map is antitone on values. -/
lemma le_val_of_le_anti {M : ℕ} {f : Fin M → Fin n}
    (hf : ∀ i j : Fin M, i < j → f j < f i) {a b : Fin M} (h : a ≤ b) : (f b).val ≤ (f a).val := by
  rcases lt_or_eq_of_le h with h' | h'
  · exact le_of_lt (hf a b h')
  · rw [h']

/-! ## Extending a chain by one cell at either end -/

/-- Appending a cell above the last cell of an increasing chain keeps it increasing. -/
lemma strictMono_append {M : ℕ} {f : Fin M → Fin n}
    (hf : ∀ i j : Fin M, i < j → f i < f j) {y : Fin n} (hy : ∀ i : Fin M, (f i).val < y.val) :
    StrictMono (fun t : Fin (M + 1) => if h : t.val < M then f ⟨t.val, h⟩ else y) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  show (if h : i.castSucc.val < M then f ⟨i.castSucc.val, h⟩ else y) <
    (if h : i.succ.val < M then f ⟨i.succ.val, h⟩ else y)
  have h1 : (if h : i.castSucc.val < M then f ⟨i.castSucc.val, h⟩ else y) = f i := by
    change (if h : i.val < M then f ⟨i.val, h⟩ else y) = f i
    rw [dif_pos i.isLt]
  rw [h1]
  by_cases h : i.val + 1 < M
  · have h2 : (if h : i.succ.val < M then f ⟨i.succ.val, h⟩ else y) = f ⟨i.val + 1, h⟩ := by
      change (if h' : i.val + 1 < M then f ⟨i.val + 1, h'⟩ else y) = f ⟨i.val + 1, h⟩
      rw [dif_pos h]
    rw [h2]
    exact hf i ⟨i.val + 1, h⟩ (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
  · have h2 : (if h : i.succ.val < M then f ⟨i.succ.val, h⟩ else y) = y := by
      change (if h' : i.val + 1 < M then f ⟨i.val + 1, h'⟩ else y) = y
      rw [dif_neg h]
    rw [h2]
    exact hy i

/-- Appending a cell below the last cell of a decreasing chain keeps it decreasing. -/
lemma strictAnti_append {M : ℕ} {f : Fin M → Fin n}
    (hf : ∀ i j : Fin M, i < j → f j < f i) {y : Fin n} (hy : ∀ i : Fin M, y.val < (f i).val) :
    StrictAnti (fun t : Fin (M + 1) => if h : t.val < M then f ⟨t.val, h⟩ else y) := by
  rw [Fin.strictAnti_iff_succ_lt]
  intro i
  show (if h : i.succ.val < M then f ⟨i.succ.val, h⟩ else y) <
    (if h : i.castSucc.val < M then f ⟨i.castSucc.val, h⟩ else y)
  have h1 : (if h : i.castSucc.val < M then f ⟨i.castSucc.val, h⟩ else y) = f i := by
    change (if h : i.val < M then f ⟨i.val, h⟩ else y) = f i
    rw [dif_pos i.isLt]
  rw [h1]
  by_cases h : i.val + 1 < M
  · have h2 : (if h : i.succ.val < M then f ⟨i.succ.val, h⟩ else y) = f ⟨i.val + 1, h⟩ := by
      change (if h' : i.val + 1 < M then f ⟨i.val + 1, h'⟩ else y) = f ⟨i.val + 1, h⟩
      rw [dif_pos h]
    rw [h2]
    exact hf i ⟨i.val + 1, h⟩ (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
  · have h2 : (if h : i.succ.val < M then f ⟨i.succ.val, h⟩ else y) = y := by
      change (if h' : i.val + 1 < M then f ⟨i.val + 1, h'⟩ else y) = y
      rw [dif_neg h]
    rw [h2]
    exact hy i

/-- Prepending a cell below every cell of an increasing chain keeps it increasing. -/
lemma strictMono_prepend {M : ℕ} {f : Fin M → Fin n}
    (hf : ∀ i j : Fin M, i < j → f i < f j) {y : Fin n} (hy : ∀ i : Fin M, y.val < (f i).val) :
    StrictMono (fun t : Fin (M + 1) =>
      if h : t.val = 0 then y else f ⟨t.val - 1, by omega⟩) := by
  have heq : (fun t : Fin (M + 1) => if h : t.val = 0 then y else f ⟨t.val - 1, by omega⟩)
      = Fin.cons y f := by
    funext t
    rcases Fin.eq_zero_or_eq_succ t with h | ⟨j, rfl⟩
    · subst h
      rw [Fin.cons_zero]
      exact dif_pos rfl
    · rw [Fin.cons_succ]
      have hzero : ¬ ((Fin.succ j).val = 0) := by simp [Fin.val_succ]
      rw [dif_neg hzero]
      simp [Fin.val_succ]
  rw [heq]
  exact Fin.strictMono_cons.mpr ⟨fun j => Fin.lt_def.mpr (hy j), hf⟩

/-- Prepending a cell above every cell of a decreasing chain keeps it decreasing. -/
lemma strictAnti_prepend {M : ℕ} {f : Fin M → Fin n}
    (hf : ∀ i j : Fin M, i < j → f j < f i) {y : Fin n} (hy : ∀ i : Fin M, (f i).val < y.val) :
    StrictAnti (fun t : Fin (M + 1) =>
      if h : t.val = 0 then y else f ⟨t.val - 1, by omega⟩) := by
  rw [Fin.strictAnti_iff_succ_lt]
  intro i
  show (if h : i.succ.val = 0 then y else f ⟨i.succ.val - 1, by omega⟩) <
    (if h : i.castSucc.val = 0 then y else f ⟨i.castSucc.val - 1, by omega⟩)
  have h1 : (if h : i.succ.val = 0 then y else f ⟨i.succ.val - 1, by omega⟩) = f i := by
    have hzero : ¬ (i.succ.val = 0) := by simp [Fin.val_succ]
    rw [dif_neg hzero]
    simp [Fin.val_succ]
  rw [h1]
  by_cases h0 : i.val = 0
  · have h2 : (if h : i.castSucc.val = 0 then y else f ⟨i.castSucc.val - 1, by omega⟩) = y := by
      rw [dif_pos (by simpa using h0)]
    rw [h2]
    exact hy i
  · have h2 : (if h : i.castSucc.val = 0 then y else f ⟨i.castSucc.val - 1, by omega⟩)
        = f ⟨i.val - 1, by omega⟩ := by
      rw [dif_neg (by simpa using h0)]
      rfl
    rw [h2]
    have hlt : (⟨i.val - 1, by omega⟩ : Fin M) < i := by
      show i.val - 1 < i.val
      omega
    exact hf _ _ hlt

/-! ## Cardinalities of index segments -/

/-- The indices below `m` in `Fin M` number `m`. -/
lemma card_filter_val_lt (M m : ℕ) (hm : m ≤ M) :
    (univ.filter (fun i : Fin M => i.val < m)).card = m := by
  rcases lt_or_eq_of_le hm with hlt | heq
  · have h : (univ.filter (fun i : Fin M => i.val < m)) = Finset.Iio (⟨m, hlt⟩ : Fin M) := by
      ext i
      simp [Finset.mem_Iio, Fin.lt_def]
    rw [h, Fin.card_Iio]
  · subst heq
    simp

/-- The indices at least `m` in `Fin M` number `M - m`. -/
lemma card_filter_val_le (M m : ℕ) (hm : m ≤ M) :
    (univ.filter (fun i : Fin M => m ≤ i.val)).card = M - m := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
    (p := fun i : Fin M => i.val < m)
  have hnot : (univ.filter (fun i : Fin M => ¬ i.val < m)) =
      (univ.filter (fun i : Fin M => m ≤ i.val)) := by
    ext i
    simp [not_lt]
  rw [hnot, card_filter_val_lt M m hm] at h
  have hcard : (univ : Finset (Fin M)).card = M := by simp
  rw [hcard] at h
  omega

/-! ## The context of the theorem -/

/-- All the hypotheses of `FoolingSlackLD5.boxes` up to the count bundle (which is included
as the last five fields), the level facts and the cross inequalities. -/
structure Ctx (n : ℕ) where
  hn : 9 ≤ n
  black : Finset (Point n)
  hcard : black.card = n
  hrowuniq : ∀ p ∈ black, ∀ q ∈ black, p.1.val = q.1.val → p = q
  hcoluniq : ∀ p ∈ black, ∀ q ∈ black, p.2.val = q.2.val → p = q
  L : ℕ
  D : ℕ
  row : Fin L → Fin n
  col : Fin L → Fin n
  row2 : Fin D → Fin n
  col2 : Fin D → Fin n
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
  h5 : 5 ≤ L ∧ 5 ≤ D
  hdisj : ∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)
  hA : ∀ i : Fin L,
      (univ.filter (fun j : Fin D => (row2 j).val < (row i).val)).card = (row i).val - i.val
  hB : ∀ i : Fin L,
      (univ.filter (fun j : Fin D => (col i).val < (col2 j).val)).card =
        D + i.val - (col i).val
  hC : ∀ j : Fin D,
      (univ.filter (fun i : Fin L => (row i).val < (row2 j).val)).card = (row2 j).val - j.val
  hD : ∀ j : Fin D,
      (univ.filter (fun i : Fin L => (col i).val < (col2 j).val)).card =
        (col2 j).val - (D - 1 - j.val)

namespace Ctx

variable (c : Ctx n)

/-! ## The rank functions -/

/-- `A i = #{j : row2 j < row i}`, the J-cells above `x_i`. -/
def A (i : Fin c.L) : ℕ := (univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val)).card

/-- `Bc i = #{j : col i < col2 j}`, the J-cells right of `x_i`. -/
def Bc (i : Fin c.L) : ℕ := (univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val)).card

/-- `Cc j = #{i : row i < row2 j}`, the I-cells above `y_j`. -/
def Cc (j : Fin c.D) : ℕ := (univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val)).card

/-- `Dc j = #{i : col i < col2 j}`, the I-cells left of `y_j`. -/
def Dc (j : Fin c.D) : ℕ := (univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val)).card

/-! ## Down-closed index sets -/

/-- A down-closed finset of `Fin M`: an element's index is below the cardinality. -/
lemma val_lt_card_of_mem {M : ℕ} {s : Finset (Fin M)}
    (hinit : ∀ k ∈ s, ∀ k' : Fin M, k' < k → k' ∈ s) {k : Fin M} (hk : k ∈ s) :
    k.val < s.card := by
  have hsub : Finset.Iic k ⊆ s := by
    intro a ha
    rw [Finset.mem_Iic] at ha
    rcases lt_or_eq_of_le ha with h' | h'
    · exact hinit k hk a h'
    · rw [h']; exact hk
  have hcard := Finset.card_le_card hsub
  rw [Fin.card_Iic] at hcard
  omega

/-- A down-closed finset of `Fin M`: the index being below the cardinality gives membership. -/
lemma mem_of_lt_card {M : ℕ} {s : Finset (Fin M)}
    (hinit : ∀ k ∈ s, ∀ k' : Fin M, k' < k → k' ∈ s) {k : Fin M} (h : k.val < s.card) :
    k ∈ s := by
  by_contra hk
  have hsub : s ⊆ Finset.Iio k := by
    intro a ha
    rw [Finset.mem_Iio]
    by_contra hle
    rw [not_lt] at hle
    rcases lt_or_eq_of_le hle with h' | h'
    · exact hk (hinit a ha k h')
    · rw [← h'] at ha; exact hk ha
  have hcard := Finset.card_le_card hsub
  rw [Fin.card_Iio] at hcard
  omega

/-- The four rank filters are down-closed. -/
lemma A_down (i : Fin c.L) :
    ∀ j ∈ univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val),
      ∀ j' : Fin c.D, j' < j →
        j' ∈ univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val) := by
  intro j hj j' hj'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact lt_trans (c.hJrow j' j hj') hj

lemma B_down (i : Fin c.L) :
    ∀ j ∈ univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val),
      ∀ j' : Fin c.D, j' < j →
        j' ∈ univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val) := by
  intro j hj j' hj'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact lt_trans hj (c.hJcol j' j hj')

lemma C_down (j : Fin c.D) :
    ∀ i ∈ univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val),
      ∀ i' : Fin c.L, i' < i →
        i' ∈ univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val) := by
  intro i hi i' hi'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_trans (c.hIrow i' i hi') hi

lemma D_down (j : Fin c.D) :
    ∀ i ∈ univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val),
      ∀ i' : Fin c.L, i' < i →
        i' ∈ univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val) := by
  intro i hi i' hi'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_trans (c.hIcol i' i hi') hi

/-- Membership in the `A`-filter is `j < A i`. -/
lemma mem_A_iff {i : Fin c.L} {j : Fin c.D} : c.row2 j < c.row i ↔ j.val < c.A i := by
  have h₁ := val_lt_card_of_mem (s := univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val))
    (c.A_down i) (k := j)
  have h₂ := mem_of_lt_card (s := univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val))
    (c.A_down i) (k := j)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Fin.lt_def] at h₁ h₂ ⊢
  exact ⟨h₁, h₂⟩

/-- Membership in the `B`-filter is `j < Bc i`. -/
lemma mem_B_iff {i : Fin c.L} {j : Fin c.D} : c.col i < c.col2 j ↔ j.val < c.Bc i := by
  have h₁ := val_lt_card_of_mem (s := univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val))
    (c.B_down i) (k := j)
  have h₂ := mem_of_lt_card (s := univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val))
    (c.B_down i) (k := j)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bc, Fin.lt_def] at h₁ h₂ ⊢
  exact ⟨h₁, h₂⟩

/-- Membership in the `Cc`-filter is `i < Cc j`. -/
lemma mem_C_iff {i : Fin c.L} {j : Fin c.D} : c.row i < c.row2 j ↔ i.val < c.Cc j := by
  have h₁ := val_lt_card_of_mem (s := univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val))
    (c.C_down j) (k := i)
  have h₂ := mem_of_lt_card (s := univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val))
    (c.C_down j) (k := i)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Cc, Fin.lt_def] at h₁ h₂ ⊢
  exact ⟨h₁, h₂⟩

/-- Membership in the `Dc`-filter is `i < Dc j`. -/
lemma mem_D_iff {i : Fin c.L} {j : Fin c.D} : c.col i < c.col2 j ↔ i.val < c.Dc j := by
  have h₁ := val_lt_card_of_mem (s := univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val))
    (c.D_down j) (k := i)
  have h₂ := mem_of_lt_card (s := univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val))
    (c.D_down j) (k := i)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Dc, Fin.lt_def] at h₁ h₂ ⊢
  exact ⟨h₁, h₂⟩

/-! ## The rank identities -/

lemma A_le (i : Fin c.L) : c.A i ≤ c.D := by
  rw [A]
  simpa using Finset.card_le_univ (univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val))

lemma Bc_le (i : Fin c.L) : c.Bc i ≤ c.D := by
  rw [Bc]
  simpa using Finset.card_le_univ (univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val))

lemma Cc_le (j : Fin c.D) : c.Cc j ≤ c.L := by
  rw [Cc]
  simpa using Finset.card_le_univ (univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val))

lemma Dc_le (j : Fin c.D) : c.Dc j ≤ c.L := by
  rw [Dc]
  simpa using Finset.card_le_univ (univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val))

/-- `row i = A i + i`. -/
lemma rank_row (i : Fin c.L) : (c.row i).val = c.A i + i.val := by
  have hle : i.val ≤ (c.row i).val := le_val_of_strictMono c.hIrow i.val i.isLt
  have h : c.A i = (c.row i).val - i.val := c.hA i
  omega

/-- `row2 j = Cc j + j`. -/
lemma rank_row2 (j : Fin c.D) : (c.row2 j).val = c.Cc j + j.val := by
  have hle : j.val ≤ (c.row2 j).val := le_val_of_strictMono c.hJrow j.val j.isLt
  have h : c.Cc j = (c.row2 j).val - j.val := c.hC j
  omega

/-- `Bc i = D - (col i - i)`. -/
lemma Bc_eq (i : Fin c.L) : c.Bc i = c.D - ((c.col i).val - i.val) := by
  have hle : i.val ≤ (c.col i).val := le_val_of_strictMono c.hIcol i.val i.isLt
  have h : c.Bc i = c.D + i.val - (c.col i).val := c.hB i
  omega

/-- `col2 j = Dc j + (D - 1 - j)`. -/
lemma rank_col2 (j : Fin c.D) : (c.col2 j).val = c.Dc j + (c.D - 1 - j.val) := by
  have hle : c.D - 1 - j.val ≤ (c.col2 j).val := le_rev_of_strictAnti c.hJcol j
  have h : c.Dc j = (c.col2 j).val - (c.D - 1 - j.val) := c.hD j
  omega

/-! ## Row and column disjointness across the two chains -/

lemma row_ne (i : Fin c.L) (j : Fin c.D) : c.row i ≠ c.row2 j := by
  intro h
  apply c.hdisj i j
  exact c.hrowuniq (c.row i, c.col i) (c.hI i) (c.row2 j, c.col2 j) (c.hJ j) (by rw [h])

lemma col_ne (i : Fin c.L) (j : Fin c.D) : c.col i ≠ c.col2 j := by
  intro h
  apply c.hdisj i j
  exact c.hcoluniq (c.row i, c.col i) (c.hI i) (c.row2 j, c.col2 j) (c.hJ j) (by rw [h])

end Ctx

end Submission.Obl.FoolingSlackLD5__boxes
