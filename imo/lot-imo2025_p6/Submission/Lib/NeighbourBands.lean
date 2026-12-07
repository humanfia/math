import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Neighbour bands and chain corners of a permutation matrix

Adapted from: here:o011

The band facts are B1 of o011's split proof; the corner statement is B2.

For a permutation `p : Fin n → Fin n` (column `c` has its black cell in row `p c`), the four
"neighbour bands"

* `E(c) = (p c, c+1)`  (right neighbour of the black cell of column `c`),
* `W(c) = (p c, c-1)`  (left neighbour),
* `N(c) = (p c-1, c)`  (cell above the black cell),
* `S(c) = (p c+1, c)`  (cell below the black cell),

are each *separated* in the sense of `Submission.Lib.Fooling.Separated`: any two of their
cells have a black cell in their closed bounding box. This holds for an arbitrary
sub-collection `C` of columns, so any subset of a band is separated too.

The witness is one of the two black cells of the columns involved. These lemmas are the
elementary building blocks of any construction of a large separated set for
`Submission.staircase_chains` (via `Submission.Lib.Fooling.card_le_of_separated`).
-/

namespace Submission.Lib.NeighbourBands

open Imo2025P6

variable {n : ℕ} [NeZero n]

/-- The black cells of the permutation `p : Fin n → Fin n` (row of column `c` is `p c`). -/
def permBlack (p : Fin n → Fin n) : Finset (Point n) :=
  Finset.univ.image fun c => (p c, c)

/-- The cell above the black cell of column `c` (needs `p c ≠ 0`). -/
def aboveCell (p : Fin n → Fin n) (c : Fin n) (h : p c ≠ 0) : Point n :=
  (⟨(p c).val - 1, by
    have hlt := (p c).isLt
    have h0 : (p c).val ≠ 0 := fun hv => h (Fin.ext (by simpa using hv))
    omega⟩, c)

/-- The cell below the black cell of column `c` (needs `p c + 1 < n`). -/
def belowCell (p : Fin n → Fin n) (c : Fin n) (h : (p c).val + 1 < n) : Point n :=
  (⟨(p c).val + 1, h⟩, c)

/-- The cell right of the black cell of column `c` (needs `c + 1 < n`). -/
def rightCell (p : Fin n → Fin n) (c : Fin n) (h : c.val + 1 < n) : Point n :=
  (p c, ⟨c.val + 1, h⟩)

/-- The cell left of the black cell of column `c` (needs `0 < c`). -/
def leftCell (p : Fin n → Fin n) (c : Fin n) (h : 0 < c.val) : Point n :=
  (p c, ⟨c.val - 1, by have := c.isLt; omega⟩)

@[simp] lemma aboveCell_fst (p : Fin n → Fin n) (c : Fin n) (h : p c ≠ 0) :
    (aboveCell p c h).1.val = (p c).val - 1 := rfl

@[simp] lemma aboveCell_snd (p : Fin n → Fin n) (c : Fin n) (h : p c ≠ 0) :
    (aboveCell p c h).2 = c := rfl

@[simp] lemma belowCell_fst (p : Fin n → Fin n) (c : Fin n) (h : (p c).val + 1 < n) :
    (belowCell p c h).1.val = (p c).val + 1 := rfl

@[simp] lemma belowCell_snd (p : Fin n → Fin n) (c : Fin n) (h : (p c).val + 1 < n) :
    (belowCell p c h).2 = c := rfl

@[simp] lemma rightCell_fst (p : Fin n → Fin n) (c : Fin n) (h : c.val + 1 < n) :
    (rightCell p c h).1 = p c := rfl

@[simp] lemma rightCell_snd (p : Fin n → Fin n) (c : Fin n) (h : c.val + 1 < n) :
    (rightCell p c h).2.val = c.val + 1 := rfl

@[simp] lemma leftCell_fst (p : Fin n → Fin n) (c : Fin n) (h : 0 < c.val) :
    (leftCell p c h).1 = p c := rfl

@[simp] lemma leftCell_snd (p : Fin n → Fin n) (c : Fin n) (h : 0 < c.val) :
    (leftCell p c h).2.val = c.val - 1 := rfl

/-- **The right-neighbour band is separated.** For any set `C` of columns not including the
last one, the cells `(p c, c+1)` are pairwise separated. -/
theorem separated_right {p : Fin n → Fin n} (C : Finset (Fin n))
    (hC : ∀ c ∈ C, c.val + 1 < n) :
    Submission.Lib.Fooling.Separated (permBlack p)
      (C.attach.image fun c => rightCell p c.1 (hC c.1 c.2)) := by
  intro z hz z' hz' hne
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hz'
  have hcc' : c ≠ c' := by rintro rfl; exact hne rfl
  have hv : c.1.val ≠ c'.1.val := fun h => hcc' (Subtype.ext (Fin.ext h))
  rcases lt_or_gt_of_ne hv with hlt | hlt
  · refine ⟨(p c'.1, c'.1), by simp [permBlack], ?_, ?_, ?_, ?_⟩ <;> simp only [rightCell_fst, rightCell_snd]
    all_goals omega
  · refine ⟨(p c.1, c.1), by simp [permBlack], ?_, ?_, ?_, ?_⟩ <;> simp only [rightCell_fst, rightCell_snd]
    all_goals omega

/-- **The left-neighbour band is separated.** For any set `C` of columns not including the
first one, the cells `(p c, c-1)` are pairwise separated. -/
theorem separated_left {p : Fin n → Fin n} (C : Finset (Fin n))
    (hC : ∀ c ∈ C, 0 < c.val) :
    Submission.Lib.Fooling.Separated (permBlack p)
      (C.attach.image fun c => leftCell p c.1 (hC c.1 c.2)) := by
  intro z hz z' hz' hne
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hz'
  have hcc' : c ≠ c' := by rintro rfl; exact hne rfl
  have hv : c.1.val ≠ c'.1.val := fun h => hcc' (Subtype.ext (Fin.ext h))
  rcases lt_or_gt_of_ne hv with hlt | hlt
  · refine ⟨(p c.1, c.1), by simp [permBlack], ?_, ?_, ?_, ?_⟩ <;> simp only [leftCell_fst, leftCell_snd]
    all_goals omega
  · refine ⟨(p c'.1, c'.1), by simp [permBlack], ?_, ?_, ?_, ?_⟩ <;> simp only [leftCell_fst, leftCell_snd]
    all_goals omega

/-- **The band above the black cells is separated.** For any set `C` of columns whose black
cell is not in row `0`, the cells `(p c - 1, c)` are pairwise separated. -/
theorem separated_above {p : Fin n → Fin n} (hp : Function.Injective p) (C : Finset (Fin n))
    (hC : ∀ c ∈ C, p c ≠ 0) :
    Submission.Lib.Fooling.Separated (permBlack p)
      (C.attach.image fun c => aboveCell p c.1 (hC c.1 c.2)) := by
  intro z hz z' hz' hne
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hz'
  have hcc' : c ≠ c' := by rintro rfl; exact hne rfl
  have hvv : c.1.val ≠ c'.1.val := fun h => hcc' (Subtype.ext (Fin.ext h))
  have hpp : p c.1 ≠ p c'.1 := fun h => hcc' (Subtype.ext (hp h))
  have hpv : (p c.1).val ≠ (p c'.1).val := fun h => hpp (Fin.ext h)
  rcases lt_or_gt_of_ne hvv with hlt | hlt
  · rcases lt_or_gt_of_ne hpv with hp' | hp'
    · refine ⟨(p c.1, c.1), by simp [permBlack], ?_, ?_, ?_, ?_⟩
        <;> simp only [aboveCell_fst, aboveCell_snd]
      all_goals omega
    · refine ⟨(p c'.1, c'.1), by simp [permBlack], ?_, ?_, ?_, ?_⟩
        <;> simp only [aboveCell_fst, aboveCell_snd]
      all_goals omega
  · rcases lt_or_gt_of_ne hpv with hp' | hp'
    · refine ⟨(p c.1, c.1), by simp [permBlack], ?_, ?_, ?_, ?_⟩
        <;> simp only [aboveCell_fst, aboveCell_snd]
      all_goals omega
    · refine ⟨(p c'.1, c'.1), by simp [permBlack], ?_, ?_, ?_, ?_⟩
        <;> simp only [aboveCell_fst, aboveCell_snd]
      all_goals omega

/-- **The band below the black cells is separated.** For any set `C` of columns whose black
cell is not in the last row, the cells `(p c + 1, c)` are pairwise separated. -/
theorem separated_below {p : Fin n → Fin n} (hp : Function.Injective p) (C : Finset (Fin n))
    (hC : ∀ c ∈ C, (p c).val + 1 < n) :
    Submission.Lib.Fooling.Separated (permBlack p)
      (C.attach.image fun c => belowCell p c.1 (hC c.1 c.2)) := by
  intro z hz z' hz' hne
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hz'
  have hcc' : c ≠ c' := by rintro rfl; exact hne rfl
  have hvv : c.1.val ≠ c'.1.val := fun h => hcc' (Subtype.ext (Fin.ext h))
  have hpp : p c.1 ≠ p c'.1 := fun h => hcc' (Subtype.ext (hp h))
  have hpv : (p c.1).val ≠ (p c'.1).val := fun h => hpp (Fin.ext h)
  rcases lt_or_gt_of_ne hvv with hlt | hlt
  · rcases lt_or_gt_of_ne hpv with hp' | hp'
    · refine ⟨(p c'.1, c'.1), by simp [permBlack], ?_, ?_, ?_, ?_⟩
        <;> simp only [belowCell_fst, belowCell_snd]
      all_goals omega
    · refine ⟨(p c.1, c.1), by simp [permBlack], ?_, ?_, ?_, ?_⟩
        <;> simp only [belowCell_fst, belowCell_snd]
      all_goals omega
  · rcases lt_or_gt_of_ne hpv with hp' | hp'
    · refine ⟨(p c'.1, c'.1), by simp [permBlack], ?_, ?_, ?_, ?_⟩
        <;> simp only [belowCell_fst, belowCell_snd]
      all_goals omega
    · refine ⟨(p c.1, c.1), by simp [permBlack], ?_, ?_, ?_, ?_⟩
        <;> simp only [belowCell_fst, belowCell_snd]
      all_goals omega


/-! ## Corners of one chain

If `row col : Fin L → Fin n` is a chain of black cells (strictly increasing rows and
columns), then the `2(L-1)` cells

* `(row i, col (i+1))` (the "outer" corner) and
* `(row (i+1), col i)` (the "inner" corner)

over `i = 0, ..., L-2` are pairwise separated: any two of them have a chain black cell in
their closed bounding box. -/

variable {L : ℕ}

/-- The successor `i+1` of `i : Fin L`, as an element of `Fin L` (needs `i+1 < L`). -/
def nextFin (i : Fin L) (h : i.val + 1 < L) : Fin L := ⟨i.val + 1, h⟩

@[simp] lemma nextFin_val (i : Fin L) (h : i.val + 1 < L) : (nextFin i h).val = i.val + 1 := rfl

/-- The indices `i` with `i+1 < L`, used to index the corner cells. -/
abbrev cornerIdx (L : ℕ) := {i : Fin L // i.val + 1 < L}

/-- The corner cells of a chain. -/
def chainCorners (row col : Fin L → Fin n) : Finset (Point n) :=
  (Finset.univ : Finset (cornerIdx L)).image
      (fun i => (row i.1, col (nextFin i.1 i.2))) ∪
    (Finset.univ : Finset (cornerIdx L)).image
      (fun i => (row (nextFin i.1 i.2), col i.1))

/-- Strict monotonicity gives monotonicity in the weak order. -/
private lemma chain_le_of_lt {f : Fin L → Fin n} (hf : ∀ i j : Fin L, i < j → f i < f j)
    {i j : Fin L} (h : i ≤ j) : f i ≤ f j := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact le_of_lt (hf i j hlt)
  · exact le_of_eq (congrArg f heq)

/-- The `val`-level form of `chain_le_of_lt`. -/
private lemma val_le {f : Fin L → Fin n} (hf : ∀ i j : Fin L, i < j → f i < f j)
    {a b : Fin L} (h : a.val ≤ b.val) : (f a).val ≤ (f b).val :=
  Fin.le_def.mp (chain_le_of_lt hf h)

/-- `nextFin` is congruent in the index. -/
private lemma nextFin_congr {i j : Fin L} (h : i.val = j.val)
    (hi : i.val + 1 < L) (hj : j.val + 1 < L) : nextFin i hi = nextFin j hj := by
  simp only [Fin.ext_iff, nextFin_val, h]

/-- Outer vs outer corner, `i < j`. -/
private lemma corner_oo {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {i j : Fin L} (hi : i.val + 1 < L) (hj : j.val + 1 < L) (hij : i.val < j.val) :
    Submission.Lib.Fooling.BetweenBox (row i, col (nextFin i hi))
      (row j, col (nextFin j hj)) (row j, col j) := by
  have hci : (col (nextFin i hi)).val ≤ (col j).val :=
    val_le hcol (by simp only [nextFin_val]; omega)
  have hcj : (col j).val ≤ (col (nextFin j hj)).val :=
    val_le hcol (by simp only [nextFin_val]; omega)
  exact ⟨min_le_right _ _, le_max_right _ _, min_le_iff.mpr (Or.inl hci),
    le_max_iff.mpr (Or.inr hcj)⟩

/-- Inner vs inner corner, `i < j`. -/
private lemma corner_ii {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {i j : Fin L} (hi : i.val + 1 < L) (hj : j.val + 1 < L) (hij : i.val < j.val) :
    Submission.Lib.Fooling.BetweenBox (row (nextFin i hi), col i)
      (row (nextFin j hj), col j) (row (nextFin i hi), col (nextFin i hi)) := by
  have hri : (row (nextFin i hi)).val ≤ (row (nextFin j hj)).val :=
    val_le hrow (by simp only [nextFin_val]; omega)
  have hci : (col i).val ≤ (col (nextFin i hi)).val :=
    val_le hcol (by simp only [nextFin_val]; omega)
  have hcj : (col (nextFin i hi)).val ≤ (col j).val :=
    val_le hcol (by simp only [nextFin_val]; omega)
  exact ⟨min_le_left _ _, le_max_iff.mpr (Or.inl (le_refl _)), min_le_iff.mpr (Or.inl hci),
    le_max_iff.mpr (Or.inr hcj)⟩

/-- Outer vs inner corner, `i < j`. -/
private lemma corner_oi_lt {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {i j : Fin L} (hi : i.val + 1 < L) (hj : j.val + 1 < L) (hij : i.val < j.val) :
    Submission.Lib.Fooling.BetweenBox (row i, col (nextFin i hi))
      (row (nextFin j hj), col j) (row j, col j) := by
  have hri : (row i).val ≤ (row j).val := val_le hrow (by omega)
  have hrj : (row j).val ≤ (row (nextFin j hj)).val :=
    val_le hrow (by simp only [nextFin_val]; omega)
  exact ⟨min_le_iff.mpr (Or.inl hri), le_max_iff.mpr (Or.inr hrj), min_le_right _ _,
    le_max_right _ _⟩

/-- Outer vs inner corner, `j < i`. -/
private lemma corner_oi_gt {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {i j : Fin L} (hi : i.val + 1 < L) (hj : j.val + 1 < L) (hij : j.val < i.val) :
    Submission.Lib.Fooling.BetweenBox (row i, col (nextFin i hi))
      (row (nextFin j hj), col j) (row (nextFin j hj), col (nextFin j hj)) := by
  have hcj : (col j).val ≤ (col (nextFin j hj)).val :=
    val_le hcol (by simp only [nextFin_val]; omega)
  have hci1 : (col (nextFin j hj)).val ≤ (col i).val :=
    val_le hcol (by simp only [nextFin_val]; omega)
  have hci2 : (col i).val ≤ (col (nextFin i hi)).val :=
    val_le hcol (by simp only [nextFin_val]; omega)
  exact ⟨min_le_right _ _, le_max_right _ _, min_le_iff.mpr (Or.inr hcj),
    le_max_iff.mpr (Or.inl (le_trans hci1 hci2))⟩

/-- Outer vs inner corner, equal indices. -/
private lemma corner_oi_eq {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {i j : Fin L} (hi : i.val + 1 < L) (hj : j.val + 1 < L) (heq : i.val = j.val) :
    Submission.Lib.Fooling.BetweenBox (row i, col (nextFin i hi))
      (row (nextFin j hj), col j) (row i, col i) := by
  have hji : j = i := Fin.ext heq.symm
  have hcolji : (col j).val ≤ (col i).val := by rw [hji]
  have hcolij : (col i).val ≤ (col j).val := by rw [hji]
  exact ⟨min_le_left _ _, le_max_left _ _, min_le_iff.mpr (Or.inr hcolji),
    le_max_iff.mpr (Or.inr hcolij)⟩

/-- Inner vs outer corner, equal indices. -/
private lemma corner_io_eq {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {i j : Fin L} (hi : i.val + 1 < L) (hj : j.val + 1 < L) (heq : i.val = j.val) :
    Submission.Lib.Fooling.BetweenBox (row (nextFin i hi), col i)
      (row j, col (nextFin j hj)) (row i, col i) := by
  have hji : j = i := Fin.ext heq.symm
  have hrowji : (row j).val ≤ (row i).val := by rw [hji]
  have hrowij : (row i).val ≤ (row j).val := by rw [hji]
  exact ⟨min_le_iff.mpr (Or.inr hrowji), le_max_iff.mpr (Or.inr hrowij), min_le_left _ _,
    le_max_left _ _⟩

/-- Inner vs outer corner, `i < j`. -/
private lemma corner_io_lt {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {i j : Fin L} (hi : i.val + 1 < L) (hj : j.val + 1 < L) (hij : i.val < j.val) :
    Submission.Lib.Fooling.BetweenBox (row (nextFin i hi), col i)
      (row j, col (nextFin j hj)) (row (nextFin i hi), col (nextFin i hi)) := by
  have hci : (col i).val ≤ (col (nextFin i hi)).val :=
    val_le hcol (by simp only [nextFin_val]; omega)
  have hcj : (col (nextFin i hi)).val ≤ (col j).val :=
    val_le hcol (by simp only [nextFin_val]; omega)
  have hcj2 : (col j).val ≤ (col (nextFin j hj)).val :=
    val_le hcol (by simp only [nextFin_val]; omega)
  exact ⟨min_le_left _ _, le_max_left _ _, min_le_iff.mpr (Or.inl hci),
    le_max_iff.mpr (Or.inr (le_trans hcj hcj2))⟩

/-- Inner vs outer corner, `j < i`. -/
private lemma corner_io_gt {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {i j : Fin L} (hi : i.val + 1 < L) (hj : j.val + 1 < L) (hij : j.val < i.val) :
    Submission.Lib.Fooling.BetweenBox (row (nextFin i hi), col i)
      (row j, col (nextFin j hj)) (row (nextFin j hj), col (nextFin j hj)) := by
  have hrj : (row j).val ≤ (row (nextFin j hj)).val :=
    val_le hrow (by simp only [nextFin_val]; omega)
  have hrn : (row (nextFin j hj)).val ≤ (row (nextFin i hi)).val :=
    val_le hrow (by simp only [nextFin_val]; omega)
  exact ⟨min_le_iff.mpr (Or.inr hrj), le_max_iff.mpr (Or.inl hrn), min_le_right _ _,
    le_max_right _ _⟩

/-- **Corners of one chain are separated.** The `2(L-1)` corner cells of a strictly
increasing chain of black cells are pairwise separated by chain black cells. -/
theorem separated_chainCorners {B : Finset (Point n)} (row col : Fin L → Fin n)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B) :
    Submission.Lib.Fooling.Separated B (chainCorners row col) := by
  intro z hz z' hz' hne
  simp only [chainCorners, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz hz'
  obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) := hz
  · obtain (⟨j, rfl⟩ | ⟨j, rfl⟩) := hz'
    · rcases lt_trichotomy i.1.val j.1.val with hlt | heq | hgt
      · exact ⟨_, hmem j.1, corner_oo hrow hcol i.2 j.2 hlt⟩
      · exfalso
        refine hne ?_
        simp only [Prod.mk.injEq]
        exact ⟨congrArg row (Fin.ext heq), congrArg col (nextFin_congr heq i.2 j.2)⟩
      · exact ⟨_, hmem i.1, Submission.Lib.Fooling.betweenBox_comm
          (corner_oo hrow hcol j.2 i.2 hgt)⟩
    · rcases lt_trichotomy i.1.val j.1.val with hlt | heq | hgt
      · exact ⟨_, hmem j.1, corner_oi_lt hrow hcol i.2 j.2 hlt⟩
      · exact ⟨_, hmem i.1, corner_oi_eq hrow hcol i.2 j.2 heq⟩
      · exact ⟨_, hmem (nextFin j.1 j.2), corner_oi_gt hrow hcol i.2 j.2 hgt⟩
  · obtain (⟨j, rfl⟩ | ⟨j, rfl⟩) := hz'
    · rcases lt_trichotomy i.1.val j.1.val with hlt | heq | hgt
      · exact ⟨_, hmem (nextFin i.1 i.2), corner_io_lt hrow hcol i.2 j.2 hlt⟩
      · exact ⟨_, hmem i.1, corner_io_eq hrow hcol i.2 j.2 heq⟩
      · exact ⟨_, hmem (nextFin j.1 j.2), corner_io_gt hrow hcol i.2 j.2 hgt⟩
    · rcases lt_trichotomy i.1.val j.1.val with hlt | heq | hgt
      · exact ⟨_, hmem (nextFin i.1 i.2), corner_ii hrow hcol i.2 j.2 hlt⟩
      · exfalso
        refine hne ?_
        simp only [Prod.mk.injEq]
        exact ⟨congrArg row (nextFin_congr heq i.2 j.2), congrArg col (Fin.ext heq)⟩
      · exact ⟨_, hmem (nextFin j.1 j.2), Submission.Lib.Fooling.betweenBox_comm
          (corner_ii hrow hcol j.2 i.2 hgt)⟩

end Submission.Lib.NeighbourBands
