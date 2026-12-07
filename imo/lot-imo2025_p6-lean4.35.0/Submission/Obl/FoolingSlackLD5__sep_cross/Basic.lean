import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingStructure

set_option linter.unusedVariables false

/-!
# Infrastructure for `Submission.FoolingSlackLD5.sep_cross`

The frozen statement is about a board `B` of `n` cells (at most one per row and column) covered
by an increasing chain `I = (row i, col i)` and a decreasing chain `J = (row2 j, col2 j)`,
`L + D = n`, together with the quadrant structure (`k, m, u, v` and the level conditions).
This file proves:

* §0: `B` is the disjoint union of `I` and `J`, so every row and every column carries exactly
  one black cell and the `I`-rows and `J`-rows (and columns) partition the board;
* the four count identities `A i + i = a i`, `A' j + j = b j`, `P i + p i = D + i`,
  `P' j + (D - 1 - j) = q j`;
* the four cross inequalities of the split's `PROOF.md` §1:
  (i) `i ≥ k, j < m → b_j < a_i`;  (ii) `i < k, j ≥ m → a_i < b_j`;
  (iii) `i ≥ k, j ≥ m → q_j < p_i`;  (iv) `i < k, j < m → p_i < q_j`;
* the flag predicate `FlagPred` and `sep_of_lt`: two flags in different rows have a black cell
  in their closed bounding box.

The separation proof uses only these cross inequalities and the strict monotonicity of the two
chains (not the quadrant half-plane bounds `u`/`v`), so it is valid for every choice of
`k, m, u, v` satisfying the frozen hypotheses.
-/

namespace Submission.Obl.FoolingSlackLD5__sep_cross

open Imo2025P6

/-- The part of the hypotheses of the frozen statement `Submission.FoolingSlackLD5.sep_cross`
that `sep_cross` actually needs, bundled.  (`u`, `v`, the quadrant half-plane hypotheses,
`5 ≤ L ∧ 5 ≤ D` and the maximality hypotheses are not used.) -/
structure SepCtx (n : ℕ) where
  B : Finset (Point n)
  hcard : B.card = n
  hBrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q
  hBcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q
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
  hLD : L + D = n
  hcover : ∀ x ∈ B, (∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x)
  k : ℕ
  m : ℕ
  hk1 : ∀ i : Fin L, i.val < k ↔ (row i).val + (col i).val < D + 2 * i.val
  hm1 : ∀ j : Fin D, j.val < m ↔ (row2 j).val + D - 1 < (col2 j).val + 2 * j.val

variable {n : ℕ}

namespace SepCtx

variable (C : SepCtx n)

/-! ### 0. The board is the disjoint union of the two chains -/

lemma mem_chainSet_iff {z : Point n} :
    z ∈ Submission.Lib.FoolingStructure.chainSet C.row C.col ↔
      ∃ i : Fin C.L, (C.row i, C.col i) = z := by
  simp [Submission.Lib.FoolingStructure.chainSet]

lemma mem_chainSet2_iff {z : Point n} :
    z ∈ Submission.Lib.FoolingStructure.chainSet C.row2 C.col2 ↔
      ∃ j : Fin C.D, (C.row2 j, C.col2 j) = z := by
  simp [Submission.Lib.FoolingStructure.chainSet]

lemma union_eq_B :
    Submission.Lib.FoolingStructure.chainSet C.row C.col ∪
      Submission.Lib.FoolingStructure.chainSet C.row2 C.col2 = C.B := by
  ext x
  constructor
  · intro hx
    exact Submission.Lib.FoolingStructure.chainSet_union_subset C.hmem C.hmem2 hx
  · intro hx
    rcases C.hcover x hx with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact Finset.mem_union_left _ ((mem_chainSet_iff C).mpr ⟨i, hi⟩)
    · exact Finset.mem_union_right _ ((mem_chainSet2_iff C).mpr ⟨j, hj⟩)

lemma inter_eq_empty :
    Submission.Lib.FoolingStructure.chainSet C.row C.col ∩
      Submission.Lib.FoolingStructure.chainSet C.row2 C.col2 = ∅ := by
  have hunion := union_eq_B C
  have h1 : (Submission.Lib.FoolingStructure.chainSet C.row C.col).card = C.L :=
    Submission.Lib.FoolingStructure.chainSet_card C.hrow C.col
  have h2 : (Submission.Lib.FoolingStructure.chainSet C.row2 C.col2).card = C.D :=
    Submission.Lib.FoolingStructure.chainSet_card C.hrow2 C.col2
  have h := Finset.card_union_add_card_inter
    (Submission.Lib.FoolingStructure.chainSet C.row C.col)
    (Submission.Lib.FoolingStructure.chainSet C.row2 C.col2)
  rw [hunion, C.hcard, h1, h2] at h
  have hLD : C.L + C.D = n := C.hLD
  have hzero : (Submission.Lib.FoolingStructure.chainSet C.row C.col ∩
      Submission.Lib.FoolingStructure.chainSet C.row2 C.col2).card = 0 := by omega
  exact Finset.card_eq_zero.mp hzero

/-! ### Chain injectivity and value-level monotonicity -/

lemma row_injective : Function.Injective C.row := by
  intro i j h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have := C.hrow i j hlt; rw [h] at this; exact absurd this (lt_irrefl _)
  · exact heq
  · have := C.hrow j i hgt; rw [h] at this; exact absurd this (lt_irrefl _)

lemma col_injective : Function.Injective C.col := by
  intro i j h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have := C.hcol i j hlt; rw [h] at this; exact absurd this (lt_irrefl _)
  · exact heq
  · have := C.hcol j i hgt; rw [h] at this; exact absurd this (lt_irrefl _)

lemma row2_injective : Function.Injective C.row2 := by
  intro i j h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have := C.hrow2 i j hlt; rw [h] at this; exact absurd this (lt_irrefl _)
  · exact heq
  · have := C.hrow2 j i hgt; rw [h] at this; exact absurd this (lt_irrefl _)

lemma col2_injective : Function.Injective C.col2 := by
  intro i j h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have := C.hcol2 i j hlt; rw [h] at this; exact absurd this (lt_irrefl _)
  · exact heq
  · have := C.hcol2 j i hgt; rw [h] at this; exact absurd this (lt_irrefl _)

lemma row_val_lt_iff (i j : Fin C.L) : (C.row i).val < (C.row j).val ↔ i.val < j.val := by
  constructor
  · intro h
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact hlt
    · rw [heq] at h; exact absurd h (lt_irrefl _)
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
    · rw [heq] at h; exact absurd h (lt_irrefl _)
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
    · rw [heq] at h; exact absurd h (lt_irrefl _)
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
    · rw [heq] at h; exact absurd h (lt_irrefl _)
    · have h' := C.hcol2 j' j hgt
      rw [Fin.lt_def] at h'
      omega
  · intro h
    exact Fin.lt_def.mp (C.hcol2 j j' (Fin.lt_def.mpr h))

/-! ### The row and column partitions -/

lemma row_mem_or (r : Fin n) :
    (∃ i : Fin C.L, C.row i = r) ∨ (∃ j : Fin C.D, C.row2 j = r) := by
  have hinj : ∀ p ∈ C.B, ∀ q ∈ C.B, p.1 = q.1 → p = q :=
    fun p hp q hq h => C.hBrow p hp q hq (by rw [h])
  obtain ⟨c, hc⟩ := Submission.Lib.FoolingStructure.exists_black_row C.hcard hinj r
  rcases C.hcover (r, c) hc with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact Or.inl ⟨i, by simpa using congrArg Prod.fst hi⟩
  · exact Or.inr ⟨j, by simpa using congrArg Prod.fst hj⟩

lemma col_mem_or (c : Fin n) :
    (∃ i : Fin C.L, C.col i = c) ∨ (∃ j : Fin C.D, C.col2 j = c) := by
  have hinj : ∀ p ∈ C.B, ∀ q ∈ C.B, p.2 = q.2 → p = q :=
    fun p hp q hq h => C.hBcol p hp q hq (by rw [h])
  obtain ⟨r, hr⟩ := Submission.Lib.FoolingStructure.exists_black_col C.hcard hinj c
  rcases C.hcover (r, c) hr with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact Or.inl ⟨i, by simpa using congrArg Prod.snd hi⟩
  · exact Or.inr ⟨j, by simpa using congrArg Prod.snd hj⟩

lemma row_I_ne_J (i : Fin C.L) (j : Fin C.D) : C.row i ≠ C.row2 j := by
  intro h
  have hcell : (C.row i, C.col i) = (C.row2 j, C.col2 j) := by
    apply C.hBrow _ (C.hmem i) _ (C.hmem2 j)
    simp [h]
  have hmemI : (C.row i, C.col i) ∈
      Submission.Lib.FoolingStructure.chainSet C.row C.col :=
    (mem_chainSet_iff C).mpr ⟨i, rfl⟩
  have hmemJ : (C.row i, C.col i) ∈
      Submission.Lib.FoolingStructure.chainSet C.row2 C.col2 := by
    rw [hcell]
    exact (mem_chainSet2_iff C).mpr ⟨j, rfl⟩
  have hmem : (C.row i, C.col i) ∈
      Submission.Lib.FoolingStructure.chainSet C.row C.col ∩
        Submission.Lib.FoolingStructure.chainSet C.row2 C.col2 :=
    Finset.mem_inter.mpr ⟨hmemI, hmemJ⟩
  rw [inter_eq_empty C] at hmem
  exact Finset.notMem_empty _ hmem

lemma col_I_ne_J (i : Fin C.L) (j : Fin C.D) : C.col i ≠ C.col2 j := by
  intro h
  have hcell : (C.row i, C.col i) = (C.row2 j, C.col2 j) := by
    apply C.hBcol _ (C.hmem i) _ (C.hmem2 j)
    simp [h]
  have hmemI : (C.row i, C.col i) ∈
      Submission.Lib.FoolingStructure.chainSet C.row C.col :=
    (mem_chainSet_iff C).mpr ⟨i, rfl⟩
  have hmemJ : (C.row i, C.col i) ∈
      Submission.Lib.FoolingStructure.chainSet C.row2 C.col2 := by
    rw [hcell]
    exact (mem_chainSet2_iff C).mpr ⟨j, rfl⟩
  have hmem : (C.row i, C.col i) ∈
      Submission.Lib.FoolingStructure.chainSet C.row C.col ∩
        Submission.Lib.FoolingStructure.chainSet C.row2 C.col2 :=
    Finset.mem_inter.mpr ⟨hmemI, hmemJ⟩
  rw [inter_eq_empty C] at hmem
  exact Finset.notMem_empty _ hmem

/-! ### The four level counts -/

/-- Number of `J`-rows strictly above `row i`. -/
def Ab (i : Fin C.L) : ℕ :=
  (Finset.univ.filter (fun j : Fin C.D => (C.row2 j).val < (C.row i).val)).card

/-- Number of `J`-columns strictly right of `col i`. -/
def Pb (i : Fin C.L) : ℕ :=
  (Finset.univ.filter (fun j : Fin C.D => (C.col i).val < (C.col2 j).val)).card

/-- Number of `I`-rows strictly above `row2 j`. -/
def Ac (j : Fin C.D) : ℕ :=
  (Finset.univ.filter (fun i : Fin C.L => (C.row i).val < (C.row2 j).val)).card

/-- Number of `I`-columns strictly left of `col2 j`. -/
def Pc (j : Fin C.D) : ℕ :=
  (Finset.univ.filter (fun i : Fin C.L => (C.col i).val < (C.col2 j).val)).card

/-- `I`-columns strictly left of `col i`. -/
def Qb (i : Fin C.L) : ℕ :=
  (Finset.univ.filter (fun i' : Fin C.L => (C.col i').val < (C.col i).val)).card

/-- Splitting a filter of the rows according to the `I`-rows and `J`-rows partition. -/
lemma card_filter_rows (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter (fun i : Fin C.L => p (C.row i))).card +
      (Finset.univ.filter (fun j : Fin C.D => p (C.row2 j))).card := by
  classical
  have huniv : (Finset.univ : Finset (Fin n)) =
      (Finset.univ : Finset (Fin C.L)).image C.row ∪
        (Finset.univ : Finset (Fin C.D)).image C.row2 := by
    ext r
    constructor
    · intro _
      rcases row_mem_or C r with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
    · intro _; exact Finset.mem_univ r
  have hdj : Disjoint ((Finset.univ : Finset (Fin C.L)).image C.row)
      ((Finset.univ : Finset (Fin C.D)).image C.row2) := by
    rw [Finset.disjoint_left]
    intro r hr hr2
    rw [Finset.mem_image] at hr hr2
    obtain ⟨i, -, hi⟩ := hr
    obtain ⟨j, -, hj⟩ := hr2
    exact row_I_ne_J C i j (hi.trans hj.symm)
  have hdj' : Disjoint (((Finset.univ : Finset (Fin C.L)).image C.row).filter p)
      (((Finset.univ : Finset (Fin C.D)).image C.row2).filter p) := by
    rw [Finset.disjoint_left]
    intro r hr hr2
    rw [Finset.mem_filter] at hr hr2
    exact Finset.disjoint_left.mp hdj hr.1 hr2.1
  calc (Finset.univ.filter p).card
      = (((Finset.univ : Finset (Fin n))).filter p).card := rfl
    _ = ((((Finset.univ : Finset (Fin C.L)).image C.row) ∪
          ((Finset.univ : Finset (Fin C.D)).image C.row2)).filter p).card := by rw [huniv]
    _ = ((((Finset.univ : Finset (Fin C.L)).image C.row).filter p) ∪
          (((Finset.univ : Finset (Fin C.D)).image C.row2).filter p)).card := by
          rw [Finset.filter_union]
    _ = (((Finset.univ : Finset (Fin C.L)).image C.row).filter p).card +
          (((Finset.univ : Finset (Fin C.D)).image C.row2).filter p).card :=
          Finset.card_union_of_disjoint hdj'
    _ = (Finset.univ.filter (fun i : Fin C.L => p (C.row i))).card +
          (Finset.univ.filter (fun j : Fin C.D => p (C.row2 j))).card := by
          rw [Finset.filter_image, Finset.filter_image,
            Finset.card_image_of_injective _ (row_injective C),
            Finset.card_image_of_injective _ (row2_injective C)]

/-- Splitting a filter of the columns according to the `I`-cols and `J`-cols partition. -/
lemma card_filter_cols (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter (fun i : Fin C.L => p (C.col i))).card +
      (Finset.univ.filter (fun j : Fin C.D => p (C.col2 j))).card := by
  classical
  have huniv : (Finset.univ : Finset (Fin n)) =
      (Finset.univ : Finset (Fin C.L)).image C.col ∪
        (Finset.univ : Finset (Fin C.D)).image C.col2 := by
    ext r
    constructor
    · intro _
      rcases col_mem_or C r with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
    · intro _; exact Finset.mem_univ r
  have hdj : Disjoint ((Finset.univ : Finset (Fin C.L)).image C.col)
      ((Finset.univ : Finset (Fin C.D)).image C.col2) := by
    rw [Finset.disjoint_left]
    intro r hr hr2
    rw [Finset.mem_image] at hr hr2
    obtain ⟨i, -, hi⟩ := hr
    obtain ⟨j, -, hj⟩ := hr2
    exact col_I_ne_J C i j (hi.trans hj.symm)
  have hdj' : Disjoint (((Finset.univ : Finset (Fin C.L)).image C.col).filter p)
      (((Finset.univ : Finset (Fin C.D)).image C.col2).filter p) := by
    rw [Finset.disjoint_left]
    intro r hr hr2
    rw [Finset.mem_filter] at hr hr2
    exact Finset.disjoint_left.mp hdj hr.1 hr2.1
  calc (Finset.univ.filter p).card
      = (((Finset.univ : Finset (Fin n))).filter p).card := rfl
    _ = ((((Finset.univ : Finset (Fin C.L)).image C.col) ∪
          ((Finset.univ : Finset (Fin C.D)).image C.col2)).filter p).card := by rw [huniv]
    _ = ((((Finset.univ : Finset (Fin C.L)).image C.col).filter p) ∪
          (((Finset.univ : Finset (Fin C.D)).image C.col2).filter p)).card := by
          rw [Finset.filter_union]
    _ = (((Finset.univ : Finset (Fin C.L)).image C.col).filter p).card +
          (((Finset.univ : Finset (Fin C.D)).image C.col2).filter p).card :=
          Finset.card_union_of_disjoint hdj'
    _ = (Finset.univ.filter (fun i : Fin C.L => p (C.col i))).card +
          (Finset.univ.filter (fun j : Fin C.D => p (C.col2 j))).card := by
          rw [Finset.filter_image, Finset.filter_image,
            Finset.card_image_of_injective _ (col_injective C),
            Finset.card_image_of_injective _ (col2_injective C)]

lemma card_rows_lt (a : Fin n) :
    (Finset.univ.filter (fun r : Fin n => r.val < a.val)).card = a.val := by
  have h : (Finset.univ.filter (fun r : Fin n => r.val < a.val)) = Finset.Iio a := by
    rw [← Finset.filter_gt_eq_Iio]
    apply Finset.filter_congr
    intro r _
    exact Fin.lt_def.symm
  rw [h, Fin.card_Iio]

lemma card_Iio_fin (L' : ℕ) (i : Fin L') :
    (Finset.univ.filter (fun x : Fin L' => x.val < i.val)).card = i.val := by
  have h : (Finset.univ.filter (fun x : Fin L' => x.val < i.val)) = Finset.Iio i := by
    rw [← Finset.filter_gt_eq_Iio]
    apply Finset.filter_congr
    intro x _
    exact Fin.lt_def.symm
  rw [h, Fin.card_Iio]

lemma card_Ioi_fin (L' : ℕ) (i : Fin L') :
    (Finset.univ.filter (fun x : Fin L' => i.val < x.val)).card = L' - 1 - i.val := by
  have h : (Finset.univ.filter (fun x : Fin L' => i.val < x.val)) = Finset.Ioi i := by
    rw [← Finset.filter_lt_eq_Ioi]
    apply Finset.filter_congr
    intro x _
    exact Fin.lt_def.symm
  rw [h, Fin.card_Ioi]

/-- `A i + i = a i`. -/
lemma Ab_add (i : Fin C.L) : C.Ab i + i.val = (C.row i).val := by
  have h := card_filter_rows C (fun r : Fin n => r.val < (C.row i).val)
  rw [card_rows_lt (C.row i)] at h
  have hI : (Finset.univ.filter (fun i' : Fin C.L => (C.row i').val < (C.row i).val)).card
      = i.val := by
    have hf : (Finset.univ.filter (fun i' : Fin C.L => (C.row i').val < (C.row i).val))
        = (Finset.univ.filter (fun i' : Fin C.L => i'.val < i.val)) := by
      apply Finset.filter_congr
      intro x _
      exact row_val_lt_iff C x i
    rw [hf, card_Iio_fin]
  rw [hI] at h
  have hJ : (Finset.univ.filter (fun j : Fin C.D => (C.row2 j).val < (C.row i).val)).card
      = C.Ab i := rfl
  rw [hJ] at h
  omega

/-- `A' j + j = b j`. -/
lemma Ac_add (j : Fin C.D) : C.Ac j + j.val = (C.row2 j).val := by
  have h := card_filter_rows C (fun r : Fin n => r.val < (C.row2 j).val)
  rw [card_rows_lt (C.row2 j)] at h
  have hJ : (Finset.univ.filter (fun j' : Fin C.D => (C.row2 j').val < (C.row2 j).val)).card
      = j.val := by
    have hf : (Finset.univ.filter (fun j' : Fin C.D => (C.row2 j').val < (C.row2 j).val))
        = (Finset.univ.filter (fun j' : Fin C.D => j'.val < j.val)) := by
      apply Finset.filter_congr
      intro x _
      exact row2_val_lt_iff C x j
    rw [hf, card_Iio_fin]
  rw [hJ] at h
  have hI : (Finset.univ.filter (fun i : Fin C.L => (C.row i).val < (C.row2 j).val)).card
      = C.Ac j := rfl
  rw [hI] at h
  omega

/-- `Q i = i`: the `I`-columns strictly left of `col i` are `col 0, …, col (i-1)`. -/
lemma Qb_eq (i : Fin C.L) : C.Qb i = i.val := by
  have hf : (Finset.univ.filter (fun i' : Fin C.L => (C.col i').val < (C.col i).val))
      = (Finset.univ.filter (fun i' : Fin C.L => i'.val < i.val)) := by
    apply Finset.filter_congr
    intro x _
    exact col_val_lt_iff C x i
  have : C.Qb i = (Finset.univ.filter (fun i' : Fin C.L => i'.val < i.val)).card := by
    rw [show C.Qb i =
      (Finset.univ.filter (fun i' : Fin C.L => (C.col i').val < (C.col i).val)).card from rfl, hf]
  rw [this, card_Iio_fin]

/-- The `J`-columns split into those left of `col i` and those right of it. -/
lemma Qb_add_Pb (i : Fin C.L) :
    (Finset.univ.filter (fun j : Fin C.D => (C.col2 j).val < (C.col i).val)).card + C.Pb i
      = C.D := by
  have hsplit : (Finset.univ : Finset (Fin C.D)) =
      (Finset.univ.filter (fun j : Fin C.D => (C.col2 j).val < (C.col i).val)) ∪
        (Finset.univ.filter (fun j : Fin C.D => (C.col i).val < (C.col2 j).val)) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    have hne : (C.col2 j).val ≠ (C.col i).val :=
      fun h => C.col_I_ne_J i j (Fin.ext h.symm)
    omega
  have hdj : Disjoint
      (Finset.univ.filter (fun j : Fin C.D => (C.col2 j).val < (C.col i).val))
      (Finset.univ.filter (fun j : Fin C.D => (C.col i).val < (C.col2 j).val)) := by
    rw [Finset.disjoint_left]
    intro j hj hj2
    rw [Finset.mem_filter] at hj hj2
    omega
  calc (Finset.univ.filter (fun j : Fin C.D => (C.col2 j).val < (C.col i).val)).card + C.Pb i
      = (Finset.univ.filter (fun j : Fin C.D => (C.col2 j).val < (C.col i).val)).card +
        (Finset.univ.filter (fun j : Fin C.D => (C.col i).val < (C.col2 j).val)).card := rfl
    _ = ((Finset.univ.filter (fun j : Fin C.D => (C.col2 j).val < (C.col i).val)) ∪
        (Finset.univ.filter (fun j : Fin C.D => (C.col i).val < (C.col2 j).val))).card := by
          rw [Finset.card_union_of_disjoint hdj]
    _ = (Finset.univ : Finset (Fin C.D)).card := by rw [← hsplit]
    _ = C.D := by simp

/-- `P i + p i = D + i`. -/
lemma Pb_add (i : Fin C.L) : C.Pb i + (C.col i).val = C.D + i.val := by
  have hQ := Qb_add_Pb C i
  have hQi := Qb_eq C i
  have h := card_filter_cols C (fun r : Fin n => r.val < (C.col i).val)
  rw [card_rows_lt (C.col i)] at h
  have hI : (Finset.univ.filter (fun i' : Fin C.L => (C.col i').val < (C.col i).val)).card
      = C.Qb i := rfl
  rw [hI] at h
  omega

/-- `P' j + (D - 1 - j) = q j`. -/
lemma Pc_add (j : Fin C.D) : C.Pc j + (C.D - 1 - j.val) = (C.col2 j).val := by
  have h := card_filter_cols C (fun r : Fin n => r.val < (C.col2 j).val)
  rw [card_rows_lt (C.col2 j)] at h
  have hI : (Finset.univ.filter (fun i : Fin C.L => (C.col i).val < (C.col2 j).val)).card
      = C.Pc j := rfl
  rw [hI] at h
  have hJ : (Finset.univ.filter (fun j' : Fin C.D => (C.col2 j').val < (C.col2 j).val)).card
      = C.D - 1 - j.val := by
    have hf : (Finset.univ.filter (fun j' : Fin C.D => (C.col2 j').val < (C.col2 j).val))
        = (Finset.univ.filter (fun j' : Fin C.D => j.val < j'.val)) := by
      apply Finset.filter_congr
      intro x _
      exact col2_val_lt_iff C j x
    rw [hf, card_Ioi_fin]
  rw [hJ] at h
  omega

/-- The level hypothesis in counting form: `i < k ↔ A i < P i`. -/
lemma lt_k_iff (i : Fin C.L) : i.val < C.k ↔ C.Ab i < C.Pb i := by
  have h1 := C.hk1 i
  have h2 := Ab_add C i
  have h3 := Pb_add C i
  omega

/-- The level hypothesis in counting form: `j < m ↔ A' j < P' j`. -/
lemma lt_m_iff (j : Fin C.D) : j.val < C.m ↔ C.Ac j < C.Pc j := by
  have h1 := C.hm1 j
  have h2 := Ac_add C j
  have h3 := Pc_add C j
  omega

/-! ### Transfer lemmas between positions and counts -/

lemma Ab_le_of_row_lt {i : Fin C.L} {j : Fin C.D} (h : (C.row i).val < (C.row2 j).val) :
    C.Ab i ≤ j.val := by
  have hsub : (Finset.univ.filter (fun j' : Fin C.D => (C.row2 j').val < (C.row i).val)) ⊆
      Finset.Iio j := by
    intro j' hj'
    rw [Finset.mem_filter] at hj'
    rw [Finset.mem_Iio]
    exact Fin.lt_def.mpr ((row2_val_lt_iff C j' j).mp (by omega))
  calc C.Ab i
      = (Finset.univ.filter (fun j' : Fin C.D => (C.row2 j').val < (C.row i).val)).card := rfl
    _ ≤ (Finset.Iio j).card := Finset.card_le_card hsub
    _ = j.val := Fin.card_Iio j

lemma Ab_ge_of_row_gt {i : Fin C.L} {j : Fin C.D} (h : (C.row2 j).val < (C.row i).val) :
    j.val < C.Ab i := by
  have hsub : Finset.Iic j ⊆
      (Finset.univ.filter (fun j' : Fin C.D => (C.row2 j').val < (C.row i).val)) := by
    intro j' hj'
    rw [Finset.mem_Iic] at hj'
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hle : (C.row2 j').val ≤ (C.row2 j).val := by
      rcases lt_or_eq_of_le (Fin.le_def.mp hj') with hlt | heq
      · exact le_of_lt (Fin.lt_def.mp (C.hrow2 j' j (Fin.lt_def.mpr hlt)))
      · have hjeq : j' = j := Fin.ext heq
        rw [hjeq]
    omega
  have hcard := Finset.card_le_card hsub
  rw [Fin.card_Iic] at hcard
  exact_mod_cast hcard

end SepCtx

end Submission.Obl.FoolingSlackLD5__sep_cross
