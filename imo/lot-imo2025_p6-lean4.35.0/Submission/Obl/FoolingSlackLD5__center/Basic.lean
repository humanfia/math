import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackOne__rigid_counts_dec.Helpers

/-!
# Basic bookkeeping for the centre-cell theorem `FoolingSlackLD5.center`

This file collects the elementary consequences of the frozen hypotheses that only involve the
board, the two chains and the cover:

* every row and every column contains exactly one black cell;
* the number of black cells in the rows `< r` is `r` (and in the columns `> c` it is `n-1-c`);
* the increasing chain and the decreasing chain are disjoint, and their union is the whole board.

The heavy level-function arithmetic lives in `Levels.lean`.
-/

namespace Submission.Obl.FoolingSlackLD5__center

open Finset

variable {n : ℕ}

/-- Among the first `n` natural numbers, exactly `m` are `< m` (for `m ≤ n`). -/
lemma card_filter_val_lt (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < m)).card = m := by
  have h := Fintype.card_fin_lt_of_le (n := n) (m := m) hm
  rw [Fintype.card_subtype] at h
  simpa using h

/-- Among the first `n` natural numbers, exactly `n - m` are `≥ m` (for `m ≤ n`). -/
lemma card_filter_val_le (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n => m ≤ i.val)).card = n - m := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n => i.val < m)
  have h1 : (Finset.univ.filter (fun i : Fin n => ¬ i.val < m)).card
      = (Finset.univ.filter (fun i : Fin n => m ≤ i.val)).card := by
    congr 1
    ext i
    simp
  rw [h1, card_filter_val_lt n m hm, Finset.card_fin] at hsplit
  omega

/-- The structural hypotheses shared by all the counting arguments of this obligation. -/
structure ChainSetup (n : ℕ) (all_black : Finset (Imo2025P6.Point n)) (L D : ℕ)
    (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n) : Prop where
  hcard : all_black.card = n
  hrow : ∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q
  hcol : ∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q
  hI : ∀ i : Fin L, (row i, col i) ∈ all_black
  hIrow : ∀ i j : Fin L, i < j → row i < row j
  hIcol : ∀ i j : Fin L, i < j → col i < col j
  hJ : ∀ j : Fin D, (row2 j, col2 j) ∈ all_black
  hJrow : ∀ i j : Fin D, i < j → row2 i < row2 j
  hJcol : ∀ i j : Fin D, i < j → col2 j < col2 i
  hLD : L + D = n
  hcover : ∀ x : Imo2025P6.Point n, x ∈ all_black →
    (∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x)

namespace ChainSetup

variable {all_black : Finset (Imo2025P6.Point n)} {L D : ℕ}
  {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}

/-- Every row contains a black cell. -/
lemma exists_black_row (S : ChainSetup n all_black L D row col row2 col2) (r : Fin n) :
    ∃ c : Fin n, (r, c) ∈ all_black := by
  have hinj : Set.InjOn (fun p : Imo2025P6.Point n => p.1) (↑all_black : Set _) := by
    intro p hp q hq hpq
    exact S.hrow p hp q hq (congrArg Fin.val hpq)
  have hcard' : (all_black.image (fun p : Imo2025P6.Point n => p.1)).card = n := by
    rw [Finset.card_image_of_injOn hinj, S.hcard]
  have huniv : all_black.image (fun p : Imo2025P6.Point n => p.1) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa using hcard'
  have hr : r ∈ all_black.image (fun p : Imo2025P6.Point n => p.1) := by
    rw [huniv]; exact mem_univ r
  rcases Finset.mem_image.mp hr with ⟨p, hp, hpr⟩
  refine ⟨p.2, ?_⟩
  have hpeq : p = (r, p.2) := by
    have : p.1 = r := hpr
    calc p = (p.1, p.2) := (Prod.mk.eta).symm
      _ = (r, p.2) := by rw [this]
  rw [← hpeq]
  exact hp

/-- Every column contains a black cell. -/
lemma exists_black_col (S : ChainSetup n all_black L D row col row2 col2) (c : Fin n) :
    ∃ r : Fin n, (r, c) ∈ all_black := by
  have hinj : Set.InjOn (fun p : Imo2025P6.Point n => p.2) (↑all_black : Set _) := by
    intro p hp q hq hpq
    exact S.hcol p hp q hq (congrArg Fin.val hpq)
  have hcard' : (all_black.image (fun p : Imo2025P6.Point n => p.2)).card = n := by
    rw [Finset.card_image_of_injOn hinj, S.hcard]
  have huniv : all_black.image (fun p : Imo2025P6.Point n => p.2) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa using hcard'
  have hc : c ∈ all_black.image (fun p : Imo2025P6.Point n => p.2) := by
    rw [huniv]; exact mem_univ c
  rcases Finset.mem_image.mp hc with ⟨p, hp, hpc⟩
  refine ⟨p.1, ?_⟩
  have hpeq : p = (p.1, c) := by
    have : p.2 = c := hpc
    calc p = (p.1, p.2) := (Prod.mk.eta).symm
      _ = (p.1, c) := by rw [this]
  rw [← hpeq]
  exact hp

/-- The number of black cells in the rows strictly below `r` is `r`. -/
lemma filter_row_card (S : ChainSetup n all_black L D row col row2 col2) (r : Fin n) :
    (all_black.filter (fun p : Imo2025P6.Point n => p.1.val < r.val)).card = r.val := by
  have hinj : Set.InjOn (fun p : Imo2025P6.Point n => p.1)
      (↑(all_black.filter (fun p : Imo2025P6.Point n => p.1.val < r.val)) : Set _) := by
    intro p hp q hq hpq
    exact S.hrow p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 (congrArg Fin.val hpq)
  have himg : (all_black.filter (fun p : Imo2025P6.Point n => p.1.val < r.val)).image
      (fun p : Imo2025P6.Point n => p.1) = Finset.Iio r := by
    ext i
    simp only [mem_image, mem_filter, mem_Iio]
    constructor
    · rintro ⟨p, ⟨hp, hpr⟩, rfl⟩
      exact hpr
    · intro hi
      obtain ⟨c, hc⟩ := S.exists_black_row i
      exact ⟨(i, c), ⟨hc, by simpa using hi⟩, rfl⟩
  rw [← Finset.card_image_of_injOn hinj, himg, Fin.card_Iio]

/-- The number of black cells in the columns strictly above `c` is `n - 1 - c`. -/
lemma filter_col_card (S : ChainSetup n all_black L D row col row2 col2) (c : Fin n) :
    (all_black.filter (fun p : Imo2025P6.Point n => c.val < p.2.val)).card = n - 1 - c.val := by
  have hinj : Set.InjOn (fun p : Imo2025P6.Point n => p.2)
      (↑(all_black.filter (fun p : Imo2025P6.Point n => c.val < p.2.val)) : Set _) := by
    intro p hp q hq hpq
    exact S.hcol p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 (congrArg Fin.val hpq)
  have himg : (all_black.filter (fun p : Imo2025P6.Point n => c.val < p.2.val)).image
      (fun p : Imo2025P6.Point n => p.2) = Finset.Ioi c := by
    ext i
    simp only [mem_image, mem_filter, mem_Ioi]
    constructor
    · rintro ⟨p, ⟨hp, hpc⟩, rfl⟩
      exact hpc
    · intro hi
      obtain ⟨r, hr⟩ := S.exists_black_col i
      exact ⟨(r, i), ⟨hr, by simpa using hi⟩, rfl⟩
  rw [← Finset.card_image_of_injOn hinj, himg, Fin.card_Ioi]

/-- The number of black cells in the columns strictly below `c` is `c`. -/
lemma filter_col_lt_card (S : ChainSetup n all_black L D row col row2 col2) (c : Fin n) :
    (all_black.filter (fun p : Imo2025P6.Point n => p.2.val < c.val)).card = c.val := by
  have hinj : Set.InjOn (fun p : Imo2025P6.Point n => p.2)
      (↑(all_black.filter (fun p : Imo2025P6.Point n => p.2.val < c.val)) : Set _) := by
    intro p hp q hq hpq
    exact S.hcol p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 (congrArg Fin.val hpq)
  have himg : (all_black.filter (fun p : Imo2025P6.Point n => p.2.val < c.val)).image
      (fun p : Imo2025P6.Point n => p.2) = Finset.Iio c := by
    ext i
    simp only [mem_image, mem_filter, mem_Iio]
    constructor
    · rintro ⟨p, ⟨hp, hpc⟩, rfl⟩
      exact hpc
    · intro hi
      obtain ⟨r, hr⟩ := S.exists_black_col i
      exact ⟨(r, i), ⟨hr, by simpa using hi⟩, rfl⟩
  rw [← Finset.card_image_of_injOn hinj, himg, Fin.card_Iio]

/-- The number of black cells in the rows strictly below `r` is `r` (for any `r ≤ n`). -/
lemma filter_row_lt_card (S : ChainSetup n all_black L D row col row2 col2) (r : ℕ) (hr : r ≤ n) :
    (all_black.filter (fun p : Imo2025P6.Point n => p.1.val < r)).card = r := by
  have hinj : Set.InjOn (fun p : Imo2025P6.Point n => p.1)
      (↑(all_black.filter (fun p : Imo2025P6.Point n => p.1.val < r)) : Set _) := by
    intro p hp q hq hpq
    exact S.hrow p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 (congrArg Fin.val hpq)
  have himg : (all_black.filter (fun p : Imo2025P6.Point n => p.1.val < r)).image
      (fun p : Imo2025P6.Point n => p.1) = univ.filter (fun i : Fin n => i.val < r) := by
    ext i
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨p, ⟨hp, hpr⟩, rfl⟩
      exact hpr
    · intro hi
      obtain ⟨c, hc⟩ := S.exists_black_row i
      exact ⟨(i, c), ⟨hc, by simpa using hi⟩, rfl⟩
  rw [← Finset.card_image_of_injOn hinj, himg, card_filter_val_lt n r hr]

/-- The number of black cells in the columns strictly below `r` is `r` (for any `r ≤ n`). -/
lemma filter_col_lt_card_gen (S : ChainSetup n all_black L D row col row2 col2) (r : ℕ)
    (hr : r ≤ n) :
    (all_black.filter (fun p : Imo2025P6.Point n => p.2.val < r)).card = r := by
  have hinj : Set.InjOn (fun p : Imo2025P6.Point n => p.2)
      (↑(all_black.filter (fun p : Imo2025P6.Point n => p.2.val < r)) : Set _) := by
    intro p hp q hq hpq
    exact S.hcol p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 (congrArg Fin.val hpq)
  have himg : (all_black.filter (fun p : Imo2025P6.Point n => p.2.val < r)).image
      (fun p : Imo2025P6.Point n => p.2) = univ.filter (fun i : Fin n => i.val < r) := by
    ext i
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨p, ⟨hp, hpr⟩, rfl⟩
      exact hpr
    · intro hi
      obtain ⟨c, hc⟩ := S.exists_black_col i
      exact ⟨(c, i), ⟨hc, by simpa using hi⟩, rfl⟩
  rw [← Finset.card_image_of_injOn hinj, himg, card_filter_val_lt n r hr]

/-- The number of rows strictly below `m` in `Fin n` is `n - m` (also when `m > n`). -/
lemma card_filter_val_le_any (n m : ℕ) :
    (univ.filter (fun i : Fin n => m ≤ i.val)).card = n - m := by
  by_cases hm : m ≤ n
  · exact card_filter_val_le n m hm
  · have hempty : (univ.filter (fun i : Fin n => m ≤ i.val)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i hi
      omega
    rw [hempty]
    simp [Nat.sub_eq_zero_of_le (le_of_lt (not_le.mp hm))]

/-- The increasing chain has `L` distinct cells. -/
lemma I_card (S : ChainSetup n all_black L D row col row2 col2) :
    (univ.image (fun i : Fin L => (row i, col i))).card = L :=
  Submission.Obl.FoolingSlackOne__rigid_counts_dec.inc_cells_card S.hIrow

/-- The decreasing chain has `D` distinct cells. -/
lemma J_card (S : ChainSetup n all_black L D row col row2 col2) :
    (univ.image (fun j : Fin D => (row2 j, col2 j))).card = D :=
  Submission.Obl.FoolingSlackOne__rigid_counts_dec.dec_cells_card S.hJrow

/-- The two chains have no common cell. -/
lemma chains_ne (S : ChainSetup n all_black L D row col row2 col2) (i : Fin L) (j : Fin D) :
    (row i, col i) ≠ (row2 j, col2 j) :=
  Submission.Obl.FoolingSlackOne__rigid_counts_dec.chains_disjoint S.hcard S.hLD S.hI S.hJ
    S.hIrow S.hJrow S.hcover i j

/-- The two chains cover the board exactly. -/
lemma union_eq (S : ChainSetup n all_black L D row col row2 col2) :
    univ.image (fun i : Fin L => (row i, col i)) ∪
      univ.image (fun j : Fin D => (row2 j, col2 j)) = all_black := by
  ext x
  constructor
  · intro hx
    rcases mem_union.mp hx with hx | hx
    · rcases mem_image.mp hx with ⟨i, -, rfl⟩
      exact S.hI i
    · rcases mem_image.mp hx with ⟨j, -, rfl⟩
      exact S.hJ j
  · intro hx
    rcases S.hcover x hx with ⟨i, hi⟩ | ⟨j, hj⟩
    · refine mem_union_left _ ?_
      rw [← hi]
      exact mem_image_of_mem _ (mem_univ i)
    · refine mem_union_right _ ?_
      rw [← hj]
      exact mem_image_of_mem _ (mem_univ j)

/-- The rows of the two chains are pairwise different. -/
lemma row_ne (S : ChainSetup n all_black L D row col row2 col2) (i : Fin L) (j : Fin D) :
    row i ≠ row2 j := by
  intro h
  exact S.chains_ne i j (S.hrow (row i, col i) (S.hI i) (row2 j, col2 j) (S.hJ j) (by rw [h]))

/-- The columns of the two chains are pairwise different. -/
lemma col_ne (S : ChainSetup n all_black L D row col row2 col2) (i : Fin L) (j : Fin D) :
    col i ≠ col2 j := by
  intro h
  exact S.chains_ne i j (S.hcol (row i, col i) (S.hI i) (row2 j, col2 j) (S.hJ j) (by rw [h]))

/-- The increasing chain is injective. -/
lemma I_inj (S : ChainSetup n all_black L D row col row2 col2) :
    Function.Injective (fun i : Fin L => (row i, col i)) :=
  Submission.Obl.FoolingSlackOne__rigid_counts_dec.inc_chain_injective S.hIrow

/-- The decreasing chain is injective. -/
lemma J_inj (S : ChainSetup n all_black L D row col row2 col2) :
    Function.Injective (fun j : Fin D => (row2 j, col2 j)) :=
  Submission.Obl.FoolingSlackOne__rigid_counts_dec.dec_chain_injective S.hJrow

end ChainSetup

end Submission.Obl.FoolingSlackLD5__center
