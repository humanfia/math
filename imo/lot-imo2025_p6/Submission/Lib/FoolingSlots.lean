import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling

/-!
# The cross/own flag skeleton of the slot construction for the separated-cell lemma

A black set `all_black` of `n` cells with no two in a row and no two in a column (a
permutation matrix), an increasing chain `row, col : Fin L → Fin n` and a decreasing chain
`row2, col2 : Fin D → Fin n` of black cells.

The results collected here are the elementary structure of such a board:

* `chainSet_card` : a strictly monotone chain has `L` distinct cells.
* `chainSet_inter_card_le_one` : an increasing chain and a decreasing chain share at most one
  cell.
* `chainSet_union_card_ge` : hence `|I ∪ J| ≥ L + D - 1`, and with `L + D = n + 1` (the tight
  case) the two chains cover the whole board (`tight_union_eq`), while with `L + D = n` (the
  edge case) at most one black cell is off both chains (`edge_outside_card_le_one`).
* `exists_black_row` / `exists_black_col` : each row and each column holds a black cell.
* `separated_row_card_le_two` / `separated_col_card_le_two` : a separated set of white cells
  has at most two cells in each row, and at most two in each column.
* `not_separated_same_row` / `not_separated_same_col` : two distinct cells of one row on the
  same side of that row's black cell are never separated, and likewise for columns.

These are the reusable skeleton of any proof of the separated-cell lemma (the fooling-set
lemma for the IMO 2025 P6 board); they do not depend on any obligation.

Adapted from: here:o063 (session x0189); the flag criterion is the same tool as x0184's
`sep_of_source_between` in o058's repository.
-/

namespace Submission.Lib.FoolingSlots

open Imo2025P6

variable {n : ℕ}

/-- The set of cells of a chain. -/
def chainSet {L : ℕ} (row col : Fin L → Fin n) : Finset (Point n) :=
  Finset.univ.image (fun i => (row i, col i))

/-- A strictly monotone map on `Fin L` is injective, so a chain has `L` distinct cells. -/
lemma chainSet_card {L : ℕ} {row : Fin L → Fin n} (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (col : Fin L → Fin n) : (chainSet row col).card = L := by
  unfold chainSet
  rw [Finset.card_image_of_injOn]
  · simp
  · intro i _ j _ hij
    rcases eq_or_ne i j with rfl | hne
    · rfl
    · rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact absurd (congrArg Prod.fst hij) (ne_of_lt (hrow i j hlt))
      · exact absurd (congrArg Prod.fst hij) (ne_of_gt (hrow j i hlt))

/-- A strictly monotone map is inflationary on the index: `f i < f j` forces `i < j`. -/
lemma lt_of_lt_of_monotone {L : ℕ} {f : Fin L → Fin n} (hf : ∀ i j : Fin L, i < j → f i < f j)
    {i j : Fin L} (h : f i < f j) : i < j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact hlt
  · rw [heq] at h; exact absurd h (lt_irrefl _)
  · exact absurd h (not_lt.mpr (le_of_lt (hf j i hgt)))

/-- **An increasing chain and a decreasing chain share at most one cell.** -/
lemma chainSet_inter_card_le_one {L D : ℕ} {row col : Fin L → Fin n}
    {row2 col2 : Fin D → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i) :
    (chainSet row col ∩ chainSet row2 col2).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  simp only [Finset.mem_inter, chainSet, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
  by_contra hne
  obtain ⟨⟨i, rfl⟩, i', hi'⟩ := hp
  obtain ⟨⟨j, rfl⟩, j', hj'⟩ := hq
  have hri : row i = row2 i' := (congrArg Prod.fst hi').symm
  have hci : col i = col2 i' := (congrArg Prod.snd hi').symm
  have hrj : row j = row2 j' := (congrArg Prod.fst hj').symm
  have hcj : col j = col2 j' := (congrArg Prod.snd hj').symm
  have hij : i ≠ j := by
    rintro rfl
    exact hne rfl
  have hij' : i' ≠ j' := by
    rintro rfl
    exact hne (Prod.ext (by rw [hri, hrj]) (by rw [hci, hcj]))
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 : row i < row j := hrow i j hlt
    have h2 : col i < col j := hcol i j hlt
    rw [hri, hrj] at h1
    have hlt' : i' < j' := lt_of_lt_of_monotone hrow2 h1
    have h3 : col2 j' < col2 i' := hcol2 i' j' hlt'
    have h2' : col2 i' < col2 j' := by rw [← hci, ← hcj]; exact h2
    exact absurd h2' (lt_asymm h3)
  · have h1 : row j < row i := hrow j i hgt
    have h2 : col j < col i := hcol j i hgt
    rw [hri, hrj] at h1
    have hlt' : j' < i' := lt_of_lt_of_monotone hrow2 h1
    have h3 : col2 i' < col2 j' := hcol2 j' i' hlt'
    have h2' : col2 j' < col2 i' := by rw [← hcj, ← hci]; exact h2
    exact absurd h2' (lt_asymm h3)

/-- **The two chains cover all but at most one cell: `|I ∪ J| ≥ L + D - 1`.** -/
lemma chainSet_union_card_ge {L D : ℕ} {row col : Fin L → Fin n}
    {row2 col2 : Fin D → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i) :
    L + D - 1 ≤ (chainSet row col ∪ chainSet row2 col2).card := by
  have h1 : (chainSet row col).card = L := chainSet_card hrow col
  have h2 : (chainSet row2 col2).card = D := chainSet_card hrow2 col2
  have h3 : (chainSet row col ∩ chainSet row2 col2).card ≤ 1 :=
    chainSet_inter_card_le_one hrow hcol hrow2 hcol2
  have hunion := Finset.card_union_add_card_inter (chainSet row col) (chainSet row2 col2)
  omega

/-- The union of the two chains is contained in any set holding all of their cells. -/
lemma chainSet_union_subset {L D : ℕ} {row col : Fin L → Fin n}
    {row2 col2 : Fin D → Fin n} {B : Finset (Point n)}
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B) :
    chainSet row col ∪ chainSet row2 col2 ⊆ B := by
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hmem i
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hmem2 i

/-- **Tight case: if `L + D = n + 1` the two chains cover the whole board.** -/
lemma tight_union_eq {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    {B : Finset (Point n)}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hcard : B.card = n) (hLD : L + D = n + 1) :
    chainSet row col ∪ chainSet row2 col2 = B := by
  refine Finset.eq_of_subset_of_card_le (chainSet_union_subset hmem hmem2) ?_
  have h := chainSet_union_card_ge hrow hcol hrow2 hcol2
  omega

/-- **Edge case: if `L + D = n` at most one black cell is off both chains.** -/
lemma edge_outside_card_le_one {L D : ℕ} {row col : Fin L → Fin n}
    {row2 col2 : Fin D → Fin n} {B : Finset (Point n)}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hcard : B.card = n) (hLD : L + D = n) :
    (B \ (chainSet row col ∪ chainSet row2 col2)).card ≤ 1 := by
  have hsub := chainSet_union_subset hmem hmem2
  have hge := chainSet_union_card_ge hrow hcol hrow2 hcol2
  have hsd := Finset.card_sdiff_of_subset hsub
  rw [hcard] at hsd
  omega

/-! ## One black cell in each row and in each column -/

/-- A set of `n` cells with no two in the same row meets every row. -/
lemma exists_black_row {B : Finset (Point n)} (hcard : B.card = n)
    (hinj : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q) (r : Fin n) :
    ∃ c : Fin n, (r, c) ∈ B := by
  classical
  have hinjOn : Set.InjOn (fun p : Point n => p.1) (↑B : Set (Point n)) := by
    intro p hp q hq h
    exact hinj p hp q hq h
  have hcard' : (B.image (fun p : Point n => p.1)).card = n := by
    rw [Finset.card_image_of_injOn hinjOn, hcard]
  have hle : B.image (fun p : Point n => p.1) ⊆ (Finset.univ : Finset (Fin n)) :=
    fun x _ => Finset.mem_univ x
  have huniv : B.image (fun p : Point n => p.1) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le hle ?_
    simp [hcard']
  have hmem : r ∈ B.image (fun p : Point n => p.1) := by
    rw [huniv]; exact Finset.mem_univ r
  obtain ⟨p, hp, hpr⟩ := Finset.mem_image.mp hmem
  exact ⟨p.2, hpr ▸ hp⟩

/-- A set of `n` cells with no two in the same column meets every column. -/
lemma exists_black_col {B : Finset (Point n)} (hcard : B.card = n)
    (hinj : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q) (c : Fin n) :
    ∃ r : Fin n, (r, c) ∈ B := by
  classical
  have hinjOn : Set.InjOn (fun p : Point n => p.2) (↑B : Set (Point n)) := by
    intro p hp q hq h
    exact hinj p hp q hq h
  have hcard' : (B.image (fun p : Point n => p.2)).card = n := by
    rw [Finset.card_image_of_injOn hinjOn, hcard]
  have hle : B.image (fun p : Point n => p.2) ⊆ (Finset.univ : Finset (Fin n)) :=
    fun x _ => Finset.mem_univ x
  have huniv : B.image (fun p : Point n => p.2) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le hle ?_
    simp [hcard']
  have hmem : c ∈ B.image (fun p : Point n => p.2) := by
    rw [huniv]; exact Finset.mem_univ c
  obtain ⟨p, hp, hpc⟩ := Finset.mem_image.mp hmem
  exact ⟨p.1, hpc ▸ hp⟩

/-- In a row there is only one black cell: the one at `c₀`. -/
lemma eq_of_mem_row {B : Finset (Point n)} {r c₀ : Fin n} (h₀ : (r, c₀) ∈ B)
    (hinj : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q)
    {p : Point n} (hp : p ∈ B) (hpr : p.1 = r) : p = (r, c₀) := by
  refine hinj p hp (r, c₀) h₀ ?_
  simpa using hpr

/-- In a column there is only one black cell: the one at `r₀`. -/
lemma eq_of_mem_col {B : Finset (Point n)} {r₀ c : Fin n} (h₀ : (r₀, c) ∈ B)
    (hinj : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q)
    {p : Point n} (hp : p ∈ B) (hpc : p.2 = c) : p = (r₀, c) := by
  refine hinj p hp (r₀, c) h₀ ?_
  simpa using hpc

/-! ## Conflicts inside one row and inside one column -/

/-- **Two distinct cells of one row on the same side of the row's black cell are never
separated.** -/
lemma not_separated_same_row {B : Finset (Point n)} {r c₀ : Fin n} (h₀ : (r, c₀) ∈ B)
    (hinj : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q)
    {z z' : Point n} (hzr : z.1 = r) (hz'r : z'.1 = r)
    (hside : (z.2.val < c₀.val ∧ z'.2.val < c₀.val) ∨
      (c₀.val < z.2.val ∧ c₀.val < z'.2.val))
    (hsep : ∃ b ∈ B, Submission.Lib.Fooling.BetweenBox z z' b) : False := by
  obtain ⟨b, hb, hbb⟩ := hsep
  simp only [Submission.Lib.Fooling.BetweenBox] at hbb
  obtain ⟨h1, h2, h3, h4⟩ := hbb
  have hzv : z.1.val = r.val := congrArg Fin.val hzr
  have hz'v : z'.1.val = r.val := congrArg Fin.val hz'r
  have hmin : min z.1.val z'.1.val = r.val := by rw [hzv, hz'v, min_self]
  have hmax : max z.1.val z'.1.val = r.val := by rw [hzv, hz'v, max_self]
  have hbr : b.1 = r := by
    apply Fin.ext
    have := h1; have := h2
    omega
  have hb_eq : b = (r, c₀) := eq_of_mem_row h₀ hinj hb hbr
  have hb2 : b.2.val = c₀.val := congrArg (fun x : Point n => x.2.val) hb_eq
  omega

/-- **Two distinct cells of one column on the same side of the column's black cell are never
separated.** -/
lemma not_separated_same_col {B : Finset (Point n)} {r₀ c : Fin n} (h₀ : (r₀, c) ∈ B)
    (hinj : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q)
    {z z' : Point n} (hzc : z.2 = c) (hz'c : z'.2 = c)
    (hside : (z.1.val < r₀.val ∧ z'.1.val < r₀.val) ∨
      (r₀.val < z.1.val ∧ r₀.val < z'.1.val))
    (hsep : ∃ b ∈ B, Submission.Lib.Fooling.BetweenBox z z' b) : False := by
  obtain ⟨b, hb, hbb⟩ := hsep
  simp only [Submission.Lib.Fooling.BetweenBox] at hbb
  obtain ⟨h1, h2, h3, h4⟩ := hbb
  have hzv : z.2.val = c.val := congrArg Fin.val hzc
  have hz'v : z'.2.val = c.val := congrArg Fin.val hz'c
  have hmin : min z.2.val z'.2.val = c.val := by rw [hzv, hz'v, min_self]
  have hmax : max z.2.val z'.2.val = c.val := by rw [hzv, hz'v, max_self]
  have hbc : b.2 = c := by
    apply Fin.ext
    have := h3; have := h4
    omega
  have hb_eq : b = (r₀, c) := eq_of_mem_col h₀ hinj hb hbc
  have hb1 : b.1.val = r₀.val := congrArg (fun x : Point n => x.1.val) hb_eq
  omega

/-! ## At most two cells per row and per column -/

/-- **A separated set of white cells has at most two cells in any row.** -/
lemma separated_row_card_le_two {B : Finset (Point n)} {S : Finset (Point n)}
    (hcard : B.card = n) (hinj : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q)
    (hSB : ∀ z ∈ S, z ∉ B)
    (hsep : Submission.Lib.Fooling.Separated B S) (r : Fin n) :
    (S.filter (fun z => z.1 = r)).card ≤ 2 := by
  classical
  obtain ⟨c₀, h₀⟩ := exists_black_row hcard hinj r
  have hleft : ((S.filter (fun z => z.1 = r)).filter
      (fun z => z.2.val < c₀.val)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro z hz z' hz'
    by_contra hne
    obtain ⟨hz1, hzt⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz1', hz't⟩ := Finset.mem_filter.mp hz'
    obtain ⟨hzS, hzr⟩ := Finset.mem_filter.mp hz1
    obtain ⟨hz'S, hz'r⟩ := Finset.mem_filter.mp hz1'
    exact not_separated_same_row h₀ hinj hzr hz'r (Or.inl ⟨hzt, hz't⟩)
      (hsep z hzS z' hz'S hne)
  have hright : ((S.filter (fun z => z.1 = r)).filter
      (fun z => c₀.val < z.2.val)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro z hz z' hz'
    by_contra hne
    obtain ⟨hz1, hzt⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz1', hz't⟩ := Finset.mem_filter.mp hz'
    obtain ⟨hzS, hzr⟩ := Finset.mem_filter.mp hz1
    obtain ⟨hz'S, hz'r⟩ := Finset.mem_filter.mp hz1'
    exact not_separated_same_row h₀ hinj hzr hz'r (Or.inr ⟨hzt, hz't⟩)
      (hsep z hzS z' hz'S hne)
  have hcover : S.filter (fun z => z.1 = r) ⊆
      (S.filter (fun z => z.1 = r)).filter (fun z => z.2.val < c₀.val) ∪
        (S.filter (fun z => z.1 = r)).filter (fun z => c₀.val < z.2.val) := by
    intro z hz
    obtain ⟨hzS, hzr⟩ := Finset.mem_filter.mp hz
    rcases lt_trichotomy z.2.val c₀.val with h | h | h
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzS, hzr⟩, h⟩)
    · exfalso
      have hz2 : z.2 = c₀ := Fin.ext h
      have hzeq : z = (r, c₀) := Prod.ext hzr hz2
      exact hSB z hzS (hzeq ▸ h₀)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzS, hzr⟩, h⟩)
  calc (S.filter (fun z => z.1 = r)).card
      ≤ ((S.filter (fun z => z.1 = r)).filter (fun z => z.2.val < c₀.val) ∪
          (S.filter (fun z => z.1 = r)).filter (fun z => c₀.val < z.2.val)).card :=
        Finset.card_le_card hcover
    _ ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ 1 + 1 := by omega
    _ = 2 := rfl

/-- **A separated set of white cells has at most two cells in any column.** -/
lemma separated_col_card_le_two {B : Finset (Point n)} {S : Finset (Point n)}
    (hcard : B.card = n) (hinj : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q)
    (hSB : ∀ z ∈ S, z ∉ B)
    (hsep : Submission.Lib.Fooling.Separated B S) (c : Fin n) :
    (S.filter (fun z => z.2 = c)).card ≤ 2 := by
  classical
  obtain ⟨r₀, h₀⟩ := exists_black_col hcard hinj c
  have hup : ((S.filter (fun z => z.2 = c)).filter
      (fun z => z.1.val < r₀.val)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro z hz z' hz'
    by_contra hne
    obtain ⟨hz1, hzt⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz1', hz't⟩ := Finset.mem_filter.mp hz'
    obtain ⟨hzS, hzc⟩ := Finset.mem_filter.mp hz1
    obtain ⟨hz'S, hz'c⟩ := Finset.mem_filter.mp hz1'
    exact not_separated_same_col h₀ hinj hzc hz'c (Or.inl ⟨hzt, hz't⟩)
      (hsep z hzS z' hz'S hne)
  have hdown : ((S.filter (fun z => z.2 = c)).filter
      (fun z => r₀.val < z.1.val)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro z hz z' hz'
    by_contra hne
    obtain ⟨hz1, hzt⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz1', hz't⟩ := Finset.mem_filter.mp hz'
    obtain ⟨hzS, hzc⟩ := Finset.mem_filter.mp hz1
    obtain ⟨hz'S, hz'c⟩ := Finset.mem_filter.mp hz1'
    exact not_separated_same_col h₀ hinj hzc hz'c (Or.inr ⟨hzt, hz't⟩)
      (hsep z hzS z' hz'S hne)
  have hcover : S.filter (fun z => z.2 = c) ⊆
      (S.filter (fun z => z.2 = c)).filter (fun z => z.1.val < r₀.val) ∪
        (S.filter (fun z => z.2 = c)).filter (fun z => r₀.val < z.1.val) := by
    intro z hz
    obtain ⟨hzS, hzc⟩ := Finset.mem_filter.mp hz
    rcases lt_trichotomy z.1.val r₀.val with h | h | h
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzS, hzc⟩, h⟩)
    · exfalso
      have hz1 : z.1 = r₀ := Fin.ext h
      have hzeq : z = (r₀, c) := Prod.ext hz1 hzc
      exact hSB z hzS (hzeq ▸ h₀)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzS, hzc⟩, h⟩)
  calc (S.filter (fun z => z.2 = c)).card
      ≤ ((S.filter (fun z => z.2 = c)).filter (fun z => z.1.val < r₀.val) ∪
          (S.filter (fun z => z.2 = c)).filter (fun z => r₀.val < z.1.val)).card :=
        Finset.card_le_card hcover
    _ ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ 1 + 1 := by omega
    _ = 2 := rfl



/-! ## The flag criterion

Every white cell `(r, c)` is a *flag*: it lies in the column of a black cell, at a row
different from that cell's row (or, dually, in the row of a black cell at a different column).
The lemmas below are the standard way to witness the separation of two cells without case
work: a black cell that sits in the column of one of the two cells and in a row between their
rows is in their bounding box, and dually with rows and columns exchanged.  (Same idea as
x0184's `sep_of_source_between` in o058's repository; re-derived here so that this module is
self-contained.)
-/

/-- **The flag criterion (column form).** If `b` is black, sits in the column of `z` and its
row is between the rows of `z` and `z'`, then `b` lies in the bounding box of `z` and `z'`. -/
theorem sep_of_source_between {B : Finset (Point n)} {b z z' : Point n} (hb : b ∈ B)
    (hcol : b.2 = z.2)
    (hrow : (z.1.val ≤ b.1.val ∧ b.1.val ≤ z'.1.val) ∨
      (z'.1.val ≤ b.1.val ∧ b.1.val ≤ z.1.val)) :
    ∃ b' ∈ B, Submission.Lib.Fooling.BetweenBox z z' b' := by
  refine ⟨b, hb, ?_⟩
  simp only [Submission.Lib.Fooling.BetweenBox]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hrow with ⟨h, -⟩ | ⟨h, -⟩
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) h
  · rcases hrow with ⟨-, h⟩ | ⟨-, h⟩
    · exact le_trans h (le_max_right _ _)
    · exact le_trans h (le_max_left _ _)
  · rw [hcol]; exact min_le_left _ _
  · rw [hcol]; exact le_max_left _ _

/-- **The flag criterion (row form).** If `b` is black, sits in the row of `z` and its column
is between the columns of `z` and `z'`, then `b` lies in their bounding box. -/
theorem sep_of_row_between {B : Finset (Point n)} {b z z' : Point n} (hb : b ∈ B)
    (hrow : b.1 = z.1)
    (hcol : (z.2.val ≤ b.2.val ∧ b.2.val ≤ z'.2.val) ∨
      (z'.2.val ≤ b.2.val ∧ b.2.val ≤ z.2.val)) :
    ∃ b' ∈ B, Submission.Lib.Fooling.BetweenBox z z' b' := by
  refine ⟨b, hb, ?_⟩
  simp only [Submission.Lib.Fooling.BetweenBox]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrow]; exact min_le_left _ _
  · rw [hrow]; exact le_max_left _ _
  · rcases hcol with ⟨h, -⟩ | ⟨h, -⟩
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) h
  · rcases hcol with ⟨-, h⟩ | ⟨-, h⟩
    · exact le_trans h (le_max_right _ _)
    · exact le_trans h (le_max_left _ _)

/-- **A below flag reaches every cell below it.** If `(t, c)` is black with `t = r + 1`, then
every cell of a row strictly below `r` is separated from `(r, c)`. -/
theorem sep_of_col_succ {B : Finset (Point n)} {r t r' : Fin n} {c c' : Fin n}
    (hb : (t, c) ∈ B) (ht : t.val = r.val + 1) (hr' : r.val < r'.val) :
    ∃ b' ∈ B, Submission.Lib.Fooling.BetweenBox (r, c) (r', c') b' := by
  refine sep_of_source_between hb rfl (Or.inl ⟨?_, ?_⟩)
  · show r.val ≤ t.val
    omega
  · show t.val ≤ r'.val
    omega

/-- **An above flag reaches every cell above it.** If `(t, c)` is black with `t + 1 = r`, then
every cell of a row strictly above `r` is separated from `(r, c)`. -/
theorem sep_of_col_pred {B : Finset (Point n)} {r t r' : Fin n} {c c' : Fin n}
    (hb : (t, c) ∈ B) (ht : t.val + 1 = r.val) (hr' : r'.val < r.val) :
    ∃ b' ∈ B, Submission.Lib.Fooling.BetweenBox (r, c) (r', c') b' := by
  refine sep_of_source_between hb rfl (Or.inr ⟨?_, ?_⟩)
  · show r'.val ≤ t.val
    omega
  · show t.val ≤ r.val
    omega

/-- **Two cells of one row with the row's black cell between them are separated.** -/
theorem sep_same_row {B : Finset (Point n)} {r c₀ c c' : Fin n} (hb : (r, c₀) ∈ B)
    (h1 : c.val < c₀.val) (h2 : c₀.val < c'.val) :
    ∃ b' ∈ B, Submission.Lib.Fooling.BetweenBox (r, c) (r, c') b' := by
  refine sep_of_row_between hb rfl (Or.inl ⟨?_, ?_⟩)
  · show c.val ≤ c₀.val
    omega
  · show c₀.val ≤ c'.val
    omega

/-- **Two cells of one column with the column's black cell between them are separated.** -/
theorem sep_same_col {B : Finset (Point n)} {r₀ r r' c : Fin n} (hb : (r₀, c) ∈ B)
    (h1 : r.val < r₀.val) (h2 : r₀.val < r'.val) :
    ∃ b' ∈ B, Submission.Lib.Fooling.BetweenBox (r, c) (r', c) b' := by
  refine sep_of_source_between hb rfl (Or.inl ⟨?_, ?_⟩)
  · show r.val ≤ r₀.val
    omega
  · show r₀.val ≤ r'.val
    omega

/-! ## The overall bound: at most `2n - 2` cells -/

section CardBound

variable [NeZero n]

/-- If the black cell of row `r` sits in column `0`, a separated set has at most one cell in
that row (no cell of the row lies to its left). -/
lemma separated_row_card_le_one_of_col_zero {B S : Finset (Point n)} {r : Fin n}
    (h₀ : (r, 0) ∈ B)
    (hinj : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q)
    (hSB : ∀ z ∈ S, z ∉ B)
    (hsep : Submission.Lib.Fooling.Separated B S) :
    (S.filter (fun z => z.1 = r)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro z hz z' hz'
  by_contra hne
  obtain ⟨hzS, hzr⟩ := Finset.mem_filter.mp hz
  obtain ⟨hz'S, hz'r⟩ := Finset.mem_filter.mp hz'
  have hz0 : z.2.val ≠ 0 := by
    intro h
    have hz2 : z.2 = (0 : Fin n) := Fin.ext h
    have hzeq : z = (r, 0) := Prod.ext hzr hz2
    exact hSB z hzS (by rw [hzeq]; exact h₀)
  have hz'0 : z'.2.val ≠ 0 := by
    intro h
    have hz2 : z'.2 = (0 : Fin n) := Fin.ext h
    have hzeq : z' = (r, 0) := Prod.ext hz'r hz2
    exact hSB z' hz'S (by rw [hzeq]; exact h₀)
  exact not_separated_same_row h₀ hinj hzr hz'r
    (Or.inr ⟨by simp only [Fin.val_zero]; omega, by simp only [Fin.val_zero]; omega⟩)
    (hsep z hzS z' hz'S hne)

/-- If the black cell of row `r` sits in the last column, a separated set has at most one cell
in that row. -/
lemma separated_row_card_le_one_of_col_last {B S : Finset (Point n)} {r c : Fin n}
    (hc : c.val = n - 1) (h₀ : (r, c) ∈ B)
    (hinj : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q)
    (hSB : ∀ z ∈ S, z ∉ B)
    (hsep : Submission.Lib.Fooling.Separated B S) :
    (S.filter (fun z => z.1 = r)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro z hz z' hz'
  by_contra hne
  obtain ⟨hzS, hzr⟩ := Finset.mem_filter.mp hz
  obtain ⟨hz'S, hz'r⟩ := Finset.mem_filter.mp hz'
  have hzc : z.2.val ≠ c.val := by
    intro h
    have hz2 : z.2 = c := Fin.ext h
    have hzeq : z = (r, c) := Prod.ext hzr hz2
    exact hSB z hzS (by rw [hzeq]; exact h₀)
  have hz'c : z'.2.val ≠ c.val := by
    intro h
    have hz2 : z'.2 = c := Fin.ext h
    have hzeq : z' = (r, c) := Prod.ext hz'r hz2
    exact hSB z' hz'S (by rw [hzeq]; exact h₀)
  have hlt : z.2.val < c.val := by
    have := z.2.isLt
    omega
  have hlt' : z'.2.val < c.val := by
    have := z'.2.isLt
    omega
  exact not_separated_same_row h₀ hinj hzr hz'r (Or.inl ⟨hlt, hlt'⟩)
    (hsep z hzS z' hz'S hne)

/-- **A separated set of white cells of a permutation matrix has at most `2n - 2` cells**: two
per row, but the rows holding the black cells of the first and of the last column carry at most
one each. -/
theorem separated_card_le_two_mul_sub_two {B S : Finset (Point n)}
    (hcard : B.card = n)
    (hinjrow : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q)
    (hinjcol : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q)
    (hSB : ∀ z ∈ S, z ∉ B)
    (hsep : Submission.Lib.Fooling.Separated B S) (hn : 2 ≤ n) :
    S.card ≤ 2 * n - 2 := by
  classical
  obtain ⟨r₀, h₀⟩ := exists_black_col hcard hinjcol (0 : Fin n)
  obtain ⟨r₁, h₁⟩ := exists_black_col hcard hinjcol (⟨n - 1, by omega⟩ : Fin n)
  have hlast : ((⟨n - 1, by omega⟩ : Fin n)).val = n - 1 := rfl
  have hne : r₁ ≠ r₀ := by
    intro h
    have heq : (r₀, (0 : Fin n)) = (r₁, (⟨n - 1, by omega⟩ : Fin n)) :=
      hinjrow (r₀, (0 : Fin n)) h₀ (r₁, (⟨n - 1, by omega⟩ : Fin n)) h₁ h.symm
    have h2 : (0 : Fin n) = (⟨n - 1, by omega⟩ : Fin n) := (Prod.ext_iff.mp heq).2
    have : (0 : ℕ) = n - 1 := congrArg Fin.val h2
    omega
  set f : Fin n → ℕ := fun r => (S.filter (fun z => z.1 = r)).card with hf
  have hsum : S.card = ∑ r : Fin n, f r := by
    have key := Finset.card_eq_sum_card_fiberwise
      (s := S) (t := (Finset.univ : Finset (Fin n))) (f := fun z : Point n => z.1)
      (fun z _ => Finset.mem_univ z.1)
    simpa [f] using key
  have h2 : ∀ r : Fin n, f r ≤ 2 := fun r =>
    separated_row_card_le_two hcard hinjrow hSB hsep r
  have h0 : f r₀ ≤ 1 := separated_row_card_le_one_of_col_zero h₀ hinjrow hSB hsep
  have h1' : f r₁ ≤ 1 :=
    separated_row_card_le_one_of_col_last hlast h₁ hinjrow hSB hsep
  set t : Finset (Fin n) := ((Finset.univ : Finset (Fin n)).erase r₀).erase r₁ with ht
  have htmem : r₁ ∈ (Finset.univ : Finset (Fin n)).erase r₀ :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r₁⟩
  have hsplit : f r₀ + (f r₁ + ∑ r ∈ t, f r) = ∑ r : Fin n, f r := by
    rw [ht]
    rw [Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase r₀) f htmem]
    rw [Finset.add_sum_erase (Finset.univ : Finset (Fin n)) f (Finset.mem_univ r₀)]
  have htcard : t.card = n - 2 := by
    rw [ht, Finset.card_erase_of_mem htmem, Finset.card_erase_of_mem (Finset.mem_univ r₀)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hrest : ∑ r ∈ t, f r ≤ 2 * (n - 2) := by
    calc ∑ r ∈ t, f r ≤ ∑ r ∈ t, (2 : ℕ) := Finset.sum_le_sum (fun r _ => h2 r)
      _ = t.card * 2 := Finset.sum_const_nat (fun r _ => rfl)
      _ = 2 * (n - 2) := by rw [htcard]; ring
  rw [hsum, ← hsplit]
  omega

end CardBound



/-! ## The cross/own flag skeleton of the slot construction

The uniform slot construction of x0185 for the separated-cell lemma places, relative to a cross
cell `(r*, σ r*)` on both a maximum increasing and a maximum decreasing chain, the **cross flag**
`(r, σ (crossRow r* r))` (the column of the black cell of the next row towards `r*`) and the
**own flag** `(r, σ r ± 1)` (the neighbour of the row's own black cell on the side away from the
cross column) in every row `r ≠ r*`, and the two neighbours of the cross cell in row `r*`.  The
lemmas below prove every pair type separated except an own flag against a cross flag on its far
side.
-/
variable {n : ℕ} [NeZero n]

/-- The row whose black cell's column is used by the cross flag of row `r`: `r + 1` if `r` is
above `r*`, `r - 1` if `r` is below `r*`, and `r` itself at `r = r*`. -/
def crossRow (rstar r : Fin n) : Fin n :=
  if h : r.val < rstar.val then ⟨r.val + 1, by omega⟩
  else if _ : rstar.val < r.val then ⟨r.val - 1, by omega⟩
  else r

@[simp] lemma crossRow_of_lt {rstar r : Fin n} (h : r.val < rstar.val) :
    (crossRow rstar r).val = r.val + 1 := by
  unfold crossRow
  rw [dif_pos h]

@[simp] lemma crossRow_of_gt {rstar r : Fin n} (hrt : rstar.val < r.val) :
    (crossRow rstar r).val = r.val - 1 := by
  unfold crossRow
  rw [dif_neg (by omega), dif_pos hrt]

lemma crossRow_of_eq {rstar r : Fin n} (h : r = rstar) : crossRow rstar r = r := by
  subst h
  unfold crossRow
  rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)]

/-- The cross flag of row `r` for the permutation of columns `σ`. -/
def crossFlag (σ : Fin n → Fin n) (rstar r : Fin n) : Point n :=
  (r, σ (crossRow rstar r))

lemma crossFlag_fst (σ : Fin n → Fin n) (rstar r : Fin n) :
    (crossFlag σ rstar r).1 = r := rfl

lemma crossFlag_snd (σ : Fin n → Fin n) (rstar r : Fin n) :
    (crossFlag σ rstar r).2 = σ (crossRow rstar r) := rfl

/-- The set of cross flags: one in each row except the cross row. -/
def crossFlags (σ : Fin n → Fin n) (rstar : Fin n) : Finset (Point n) :=
  (Finset.univ.erase rstar).image (fun r => crossFlag σ rstar r)

lemma crossFlags_card (σ : Fin n → Fin n) (rstar : Fin n) :
    (crossFlags σ rstar).card = n - 1 := by
  classical
  unfold crossFlags
  rw [Finset.card_image_of_injOn]
  · simp
  · intro r _ r' _ h
    exact (Prod.ext_iff.mp h).1

/-- **The cross flags are pairwise separated.** -/
theorem crossFlags_separated {B : Finset (Point n)} {σ : Fin n → Fin n}
    (hmem : ∀ r : Fin n, (r, σ r) ∈ B) (rstar : Fin n) :
    Submission.Lib.Fooling.Separated B (crossFlags σ rstar) := by
  classical
  intro z hz z' hz' hne
  unfold crossFlags at hz hz'
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hz'
  simp only [Finset.mem_erase] at hr hr'
  have hrr : r ≠ r' := by rintro rfl; exact hne rfl
  have hval : r.val ≠ r'.val := fun h => hrr (Fin.ext h)
  have hrne : r.val ≠ rstar.val := fun h => hr.1 (Fin.ext h)
  have hr'ne : r'.val ≠ rstar.val := fun h => hr'.1 (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · rcases lt_or_gt_of_ne hrne with ha | ha
    · exact sep_of_col_succ (B := B) (hmem _) (crossRow_of_lt ha) hlt
    · have hlt' : rstar.val < r'.val := by omega
      obtain ⟨b, hb, hbox⟩ := sep_of_col_pred (B := B) (hmem _)
        (show (crossRow rstar r').val + 1 = r'.val by rw [crossRow_of_gt hlt']; omega) hlt
      exact ⟨b, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩
  · rcases lt_or_gt_of_ne hr'ne with ha | ha
    · obtain ⟨b, hb, hbox⟩ := sep_of_col_succ (B := B) (hmem _) (crossRow_of_lt ha) hgt
      exact ⟨b, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩
    · have hlt' : rstar.val < r.val := by omega
      exact sep_of_col_pred (B := B) (hmem _)
        (show (crossRow rstar r).val + 1 = r.val by rw [crossRow_of_gt hlt']; omega) hgt


/-- **The flag criterion with the black cell of the second cell's column.** (The column of the
black cell is the right/left endpoint of the column interval, whichever cell of the pair it is
the flag of.) -/
theorem sep_of_source_between' {B : Finset (Point n)} {b z z' : Point n} (hb : b ∈ B)
    (hcol : b.2 = z'.2)
    (hrow : (z.1.val ≤ b.1.val ∧ b.1.val ≤ z'.1.val) ∨
      (z'.1.val ≤ b.1.val ∧ b.1.val ≤ z.1.val)) :
    ∃ b' ∈ B, Submission.Lib.Fooling.BetweenBox z z' b' := by
  refine ⟨b, hb, ?_⟩
  simp only [Submission.Lib.Fooling.BetweenBox]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hrow with ⟨h, -⟩ | ⟨h, -⟩
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) h
  · rcases hrow with ⟨-, h⟩ | ⟨-, h⟩
    · exact le_trans h (le_max_right _ _)
    · exact le_trans h (le_max_left _ _)
  · rw [hcol]; exact min_le_right _ _
  · rw [hcol]; exact le_max_right _ _

/-- **A cross flag is separated from every cell of a row between it and the cross row.** The
cross flag of row `r'` has its cross row towards `r*` (`r' + 1` above `r*`, `r' - 1` below it);
if the row `r` of the other cell lies between `r'` and `r*` (`r' < r*` and `r' + 1 ≤ r`, or
`r* < r'` and `r + 1 ≤ r'`), then the black cell of the cross row is a witness.  So only cells
of rows on the *far* side of the cross flag (further from `r*` than it) can conflict with it --
which is exactly where the slot construction's remaining conflicts sit. -/
theorem sep_crossFlag_of_far {B : Finset (Point n)} {σ : Fin n → Fin n}
    (hmem : ∀ r : Fin n, (r, σ r) ∈ B) {rstar r r' : Fin n}
    (z : Point n) (hz : z.1 = r)
    (hfar : (r'.val < rstar.val ∧ r'.val + 1 ≤ r.val) ∨
      (rstar.val < r'.val ∧ r.val + 1 ≤ r'.val)) :
    ∃ b ∈ B, Submission.Lib.Fooling.BetweenBox z (crossFlag σ rstar r') b := by
  have hb : (crossRow rstar r', σ (crossRow rstar r')) ∈ B := hmem _
  rcases hfar with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hcr : (crossRow rstar r').val = r'.val + 1 := crossRow_of_lt h1
    refine sep_of_source_between' (z' := crossFlag σ rstar r') hb rfl (Or.inr ⟨?_, ?_⟩)
    · show (crossFlag σ rstar r').1.val ≤ (crossRow rstar r').val
      rw [crossFlag_fst, hcr]; omega
    · show (crossRow rstar r').val ≤ z.1.val
      rw [hz, hcr]; omega
  · have hcr : (crossRow rstar r').val = r'.val - 1 := crossRow_of_gt h1
    refine sep_of_source_between' (z' := crossFlag σ rstar r') hb rfl (Or.inl ⟨?_, ?_⟩)
    · show z.1.val ≤ (crossRow rstar r').val
      rw [hz, hcr]; omega
    · show (crossRow rstar r').val ≤ (crossFlag σ rstar r').1.val
      rw [hcr, crossFlag_fst]; omega


/-- **The row form of the flag criterion with the black cell of the second cell's row.** -/
theorem sep_of_row_between' {B : Finset (Point n)} {b z z' : Point n} (hb : b ∈ B)
    (hrow : b.1 = z'.1)
    (hcol : (z.2.val ≤ b.2.val ∧ b.2.val ≤ z'.2.val) ∨
      (z'.2.val ≤ b.2.val ∧ b.2.val ≤ z.2.val)) :
    ∃ b' ∈ B, Submission.Lib.Fooling.BetweenBox z z' b' := by
  refine ⟨b, hb, ?_⟩
  simp only [Submission.Lib.Fooling.BetweenBox]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrow]; exact min_le_right _ _
  · rw [hrow]; exact le_max_right _ _
  · rcases hcol with ⟨h, -⟩ | ⟨h, -⟩
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) h
  · rcases hcol with ⟨-, h⟩ | ⟨-, h⟩
    · exact le_trans h (le_max_right _ _)
    · exact le_trans h (le_max_left _ _)

/-- **Two own flags in rows `r < r'` are separated** (the ordered form of `sep_own_own`). -/
theorem sep_own_own_lt {B : Finset (Point n)} {σ : Fin n → Fin n}
    (hmem : ∀ r : Fin n, (r, σ r) ∈ B) (hσ : Function.Injective σ) {cstar : Fin n}
    {r r' : Fin n} (hr : r.val < r'.val) {c c' : Fin n}
    (hc : (c.val + 1 = (σ r).val ∧ (σ r).val < cstar.val) ∨
      ((σ r).val + 1 = c.val ∧ cstar.val < (σ r).val))
    (hc' : (c'.val + 1 = (σ r').val ∧ (σ r').val < cstar.val) ∨
      ((σ r').val + 1 = c'.val ∧ cstar.val < (σ r').val)) :
    ∃ b ∈ B, Submission.Lib.Fooling.BetweenBox (r, c) (r', c') b := by
  have hne : (σ r).val ≠ (σ r').val := by
    intro h
    exact absurd (hσ (Fin.ext h)) (ne_of_lt hr)
  rcases lt_or_gt_of_ne hne with ha | ha
  · -- `σ r < σ r'`
    rcases hc with ⟨hcl, hclt⟩ | ⟨hcr, hcrt⟩
    · -- the flag of `r` points left: the black cell of `r` witnesses
      have h1 : c.val ≤ (σ r).val := by omega
      have h2 : (σ r).val ≤ c'.val := by
        rcases hc' with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
      exact sep_of_row_between (hmem r) rfl (Or.inl ⟨h1, h2⟩)
    · -- the flag of `r` points right, hence so does that of `r'`
      rcases hc' with ⟨h, hlt⟩ | ⟨h, hgt⟩
      · exfalso; omega
      · have h1 : c.val ≤ (σ r').val := by omega
        have h2 : (σ r').val ≤ c'.val := by omega
        exact sep_of_row_between' (hmem r') rfl (Or.inl ⟨h1, h2⟩)
  · -- `σ r' < σ r`
    rcases hc' with ⟨hc'l, hc'lt⟩ | ⟨hc'r, hc'gt⟩
    · -- the flag of `r'` points left: the black cell of `r'` witnesses
      have h1 : c'.val ≤ (σ r').val := by omega
      have h2 : (σ r').val ≤ c.val := by
        rcases hc with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
      obtain ⟨b, hb, hbox⟩ := sep_of_row_between (z := (r', c')) (z' := (r, c))
        (hmem r') rfl (Or.inl ⟨h1, h2⟩)
      exact ⟨b, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩
    · -- the flag of `r'` points right, hence so does that of `r`
      rcases hc with ⟨h, hlt⟩ | ⟨h, hgt⟩
      · exfalso; omega
      · have h1 : c'.val ≤ (σ r).val := by omega
        have h2 : (σ r).val ≤ c.val := by omega
        exact sep_of_row_between (hmem r) rfl (Or.inr ⟨h1, h2⟩)

/-- **Two own flags are separated.** An *own flag* of a row is a cell adjacent to the row's black
cell on the side **away** from the cross column `c*`: `σ r < c*` gives `(r, σ r - 1)` and
`σ r > c*` gives `(r, σ r + 1)`.  The witness is one of the two own black cells.  The "away"
rule is essential: for arbitrary neighbour choices own flags do conflict. -/
theorem sep_own_own {B : Finset (Point n)} {σ : Fin n → Fin n}
    (hmem : ∀ r : Fin n, (r, σ r) ∈ B) (hσ : Function.Injective σ) {cstar : Fin n}
    {r r' : Fin n} (hrr : r ≠ r') {c c' : Fin n}
    (hc : (c.val + 1 = (σ r).val ∧ (σ r).val < cstar.val) ∨
      ((σ r).val + 1 = c.val ∧ cstar.val < (σ r).val))
    (hc' : (c'.val + 1 = (σ r').val ∧ (σ r').val < cstar.val) ∨
      ((σ r').val + 1 = c'.val ∧ cstar.val < (σ r').val)) :
    ∃ b ∈ B, Submission.Lib.Fooling.BetweenBox (r, c) (r', c') b := by
  have hrrv : r.val ≠ r'.val := fun h => hrr (Fin.ext h)
  rcases lt_or_gt_of_ne hrrv with hr | hr
  · exact sep_own_own_lt hmem hσ hr hc hc'
  · obtain ⟨b, hb, hbox⟩ := sep_own_own_lt (B := B) hmem hσ hr hc' hc
    exact ⟨b, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩


/-- **A cell next to the cross cell is separated from every own flag.** The two cells
`(r*, σ r* ± 1)` of the cross row are separated from the own flag of every other row (whatever
the side of the own flag): either the cross cell's own black cell or the own flag's black cell
lies in the bounding box. -/
theorem sep_crossRow_cell {B : Finset (Point n)} {σ : Fin n → Fin n}
    (hmem : ∀ r : Fin n, (r, σ r) ∈ B) (hσ : Function.Injective σ)
    {rstar : Fin n} {c : Fin n}
    (hc : c.val + 1 = (σ rstar).val ∨ (σ rstar).val + 1 = c.val)
    {r : Fin n} (hr : r ≠ rstar) {c' : Fin n}
    (hc' : (c'.val + 1 = (σ r).val ∧ (σ r).val < (σ rstar).val) ∨
      ((σ r).val + 1 = c'.val ∧ (σ rstar).val < (σ r).val)) :
    ∃ b ∈ B, Submission.Lib.Fooling.BetweenBox (rstar, c) (r, c') b := by
  -- the side of the own flag, extracted without substituting `c'`
  have hleft : c'.val + 1 = (σ r).val → (σ r).val < (σ rstar).val := by
    intro h
    rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · omega
  have hright : (σ r).val + 1 = c'.val → (σ rstar).val < (σ r).val := by
    intro h
    rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · exact h2
  by_cases hcl : c.val + 1 = (σ rstar).val
  · -- `c` lies left of the cross cell's column: the own black cell of `r` witnesses
    by_cases hc'l : c'.val + 1 = (σ r).val
    · have h1 : c'.val ≤ (σ r).val := by omega
      have h2 : (σ r).val ≤ c.val := by have := hleft hc'l; omega
      exact sep_of_row_between' (hmem r) rfl (Or.inr ⟨h1, h2⟩)
    · have hc'r : (σ r).val + 1 = c'.val := by
        rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · omega
        · exact h1
      have h1 : c.val ≤ (σ r).val := by omega
      have h2 : (σ r).val ≤ c'.val := by omega
      exact sep_of_row_between' (hmem r) rfl (Or.inl ⟨h1, h2⟩)
  · -- `c` lies right of it
    have hcr : (σ rstar).val + 1 = c.val := by
      rcases hc with h | h
      · omega
      · exact h
    by_cases hc'l : c'.val + 1 = (σ r).val
    · have h1 : c'.val ≤ (σ rstar).val := by have := hleft hc'l; omega
      have h2 : (σ rstar).val ≤ c.val := by omega
      exact sep_of_row_between (hmem rstar) rfl (Or.inr ⟨h1, h2⟩)
    · have hc'r : (σ r).val + 1 = c'.val := by
        rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · omega
        · exact h1
      have h1 : c.val ≤ (σ r).val := by omega
      have h2 : (σ r).val ≤ c'.val := by omega
      exact sep_of_row_between' (hmem r) rfl (Or.inl ⟨h1, h2⟩)



end Submission.Lib.FoolingSlots
