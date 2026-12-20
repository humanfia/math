import Mathlib
import ChallengeDeps

/-!
# Helpers for `Submission.SlackTwo.slot_count`

Definitions and elementary lemmas for the counting argument (Lemmas 3.1--3.3 of the
parent proof): the vertical/horizontal flag of a black cell with respect to a cut, the
centre of the cut, the flag sets `VF`/`HF`, their cardinalities in terms of the black
cells on the boundary rows/columns, and the key fact that a vertical flag of a chain
cell never equals a horizontal flag of a chain cell.
-/

namespace Submission.Obl.SlackTwo__slot_count

open Imo2025P6

variable {n : ℕ}

/-! ## Flags and the centre -/

/-- `z` is the vertical flag of `x` with respect to the cut row `u`. -/
def IsVFlag (u : ℕ) (x z : Point n) : Prop :=
  x.2 = z.2 ∧
    ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))

/-- `z` is the horizontal flag of `x` with respect to the cut column `v`. -/
def IsHFlag (v : ℕ) (x z : Point n) : Prop :=
  x.1 = z.1 ∧
    ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))

/-- `z` is the centre cell of the cut. -/
def IsCentre (u v : ℕ) (z : Point n) : Prop :=
  z.1.val + 1 = u ∧ z.2.val + 1 = v

/-- The vertical flag cell of `x` (a junk value when the flag is off the board). -/
def vcell (u : ℕ) (x : Point n) : Point n :=
  if h : x.1.val < u then (⟨x.1.val - 1, by have := x.1.isLt; omega⟩, x.2)
  else if h2 : x.1.val + 1 < n then (⟨x.1.val + 1, h2⟩, x.2)
  else x

/-- The horizontal flag cell of `x` (a junk value when the flag is off the board). -/
def hcell (v : ℕ) (x : Point n) : Point n :=
  if h : x.2.val < v then (x.1, ⟨x.2.val - 1, by have := x.2.isLt; omega⟩)
  else if h2 : x.2.val + 1 < n then (x.1, ⟨x.2.val + 1, h2⟩)
  else x

lemma vcell_snd (u : ℕ) (x : Point n) : (vcell u x).2 = x.2 := by
  unfold vcell
  split
  · rfl
  · split <;> rfl

lemma hcell_fst (v : ℕ) (x : Point n) : (hcell v x).1 = x.1 := by
  unfold hcell
  split
  · rfl
  · split <;> rfl

lemma vcell_of_lt {u : ℕ} {x : Point n} (h : x.1.val < u) :
    vcell u x = (⟨x.1.val - 1, by have := x.1.isLt; omega⟩, x.2) := by
  unfold vcell
  rw [dif_pos h]

lemma vcell_of_ge {u : ℕ} {x : Point n} (h : u ≤ x.1.val) (hlast : x.1.val ≠ n - 1) :
    vcell u x = (⟨x.1.val + 1, by have := x.1.isLt; omega⟩, x.2) := by
  unfold vcell
  rw [dif_neg (by omega : ¬ x.1.val < u)]
  rw [dif_pos (by have := x.1.isLt; omega : x.1.val + 1 < n)]

lemma hcell_of_lt {v : ℕ} {x : Point n} (h : x.2.val < v) :
    hcell v x = (x.1, ⟨x.2.val - 1, by have := x.2.isLt; omega⟩) := by
  unfold hcell
  rw [dif_pos h]

lemma hcell_of_ge {v : ℕ} {x : Point n} (h : v ≤ x.2.val) (hlast : x.2.val ≠ n - 1) :
    hcell v x = (x.1, ⟨x.2.val + 1, by have := x.2.isLt; omega⟩) := by
  unfold hcell
  rw [dif_neg (by omega : ¬ x.2.val < v)]
  rw [dif_pos (by have := x.2.isLt; omega : x.2.val + 1 < n)]

lemma vcell_fst_lt {u : ℕ} {x : Point n} (h : x.1.val < u) (h0 : x.1.val ≠ 0) :
    (vcell u x).1.val + 1 = x.1.val := by
  rw [vcell_of_lt h]
  show x.1.val - 1 + 1 = x.1.val
  omega

lemma vcell_fst_ge {u : ℕ} {x : Point n} (h : u ≤ x.1.val) (hlast : x.1.val ≠ n - 1) :
    x.1.val + 1 = (vcell u x).1.val := by
  rw [vcell_of_ge h hlast]

lemma hcell_snd_lt {v : ℕ} {x : Point n} (h : x.2.val < v) (h0 : x.2.val ≠ 0) :
    (hcell v x).2.val + 1 = x.2.val := by
  rw [hcell_of_lt h]
  show x.2.val - 1 + 1 = x.2.val
  omega

lemma hcell_snd_ge {v : ℕ} {x : Point n} (h : v ≤ x.2.val) (hlast : x.2.val ≠ n - 1) :
    x.2.val + 1 = (hcell v x).2.val := by
  rw [hcell_of_ge h hlast]

lemma vcell_eq_of_lt {u : ℕ} {x z : Point n} (h : x.1.val < u) (h0 : x.1.val ≠ 0)
    (hz : z.1.val + 1 = x.1.val) (h2 : x.2 = z.2) : vcell u x = z := by
  rw [vcell_of_lt h]
  apply Prod.ext
  · apply Fin.ext
    show x.1.val - 1 = z.1.val
    omega
  · simpa using h2

lemma vcell_eq_of_ge {u : ℕ} {x z : Point n} (h : u ≤ x.1.val) (hlast : x.1.val ≠ n - 1)
    (hz : x.1.val + 1 = z.1.val) (h2 : x.2 = z.2) : vcell u x = z := by
  rw [vcell_of_ge h hlast]
  apply Prod.ext
  · apply Fin.ext
    show x.1.val + 1 = z.1.val
    exact hz
  · simpa using h2

lemma hcell_eq_of_lt {v : ℕ} {x z : Point n} (h : x.2.val < v) (h0 : x.2.val ≠ 0)
    (hz : z.2.val + 1 = x.2.val) (h1 : x.1 = z.1) : hcell v x = z := by
  rw [hcell_of_lt h]
  apply Prod.ext
  · simpa using h1
  · apply Fin.ext
    show x.2.val - 1 = z.2.val
    omega

lemma hcell_eq_of_ge {v : ℕ} {x z : Point n} (h : v ≤ x.2.val) (hlast : x.2.val ≠ n - 1)
    (hz : x.2.val + 1 = z.2.val) (h1 : x.1 = z.1) : hcell v x = z := by
  rw [hcell_of_ge h hlast]
  apply Prod.ext
  · simpa using h1
  · apply Fin.ext
    show x.2.val + 1 = z.2.val
    exact hz

/-! ## The flag sets -/

/-- The set of vertical flags of the black cells. -/
def VF (u : ℕ) (B : Finset (Point n)) : Finset (Point n) :=
  (B.filter (fun x => x.1.val ≠ 0 ∧ x.1.val ≠ n - 1)).image (vcell u)

/-- The set of horizontal flags of the black cells. -/
def HF (v : ℕ) (B : Finset (Point n)) : Finset (Point n) :=
  (B.filter (fun x => x.2.val ≠ 0 ∧ x.2.val ≠ n - 1)).image (hcell v)

/-- The black cells in the first or last row. -/
def badRows (B : Finset (Point n)) : Finset (Point n) :=
  B.filter (fun x => x.1.val = 0 ∨ x.1.val = n - 1)

/-- The black cells in the first or last column. -/
def badCols (B : Finset (Point n)) : Finset (Point n) :=
  B.filter (fun x => x.2.val = 0 ∨ x.2.val = n - 1)

lemma mem_VF {u : ℕ} {B : Finset (Point n)} {z : Point n} :
    z ∈ VF u B ↔ ∃ x ∈ B, x.1.val ≠ 0 ∧ x.1.val ≠ n - 1 ∧ vcell u x = z := by
  unfold VF
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxB, h0, hl⟩ := Finset.mem_filter.mp hx
    exact ⟨x, hxB, h0, hl, rfl⟩
  · rintro ⟨x, hxB, h0, hl, rfl⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hxB, h0, hl⟩, rfl⟩

lemma mem_HF {v : ℕ} {B : Finset (Point n)} {z : Point n} :
    z ∈ HF v B ↔ ∃ x ∈ B, x.2.val ≠ 0 ∧ x.2.val ≠ n - 1 ∧ hcell v x = z := by
  unfold HF
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxB, h0, hl⟩ := Finset.mem_filter.mp hx
    exact ⟨x, hxB, h0, hl, rfl⟩
  · rintro ⟨x, hxB, h0, hl, rfl⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hxB, h0, hl⟩, rfl⟩

lemma mem_VF_iff_isVFlag {u : ℕ} (hu1 : 1 ≤ u) (hun : u ≤ n - 1) {B : Finset (Point n)}
    {z : Point n} : z ∈ VF u B ↔ ∃ x ∈ B, IsVFlag u x z := by
  rw [mem_VF]
  constructor
  · rintro ⟨x, hxB, h0, hl, hz⟩
    have hs : x.2 = z.2 := by
      rw [← vcell_snd u x, hz]
    by_cases h : x.1.val < u
    · have hv : z.1.val + 1 = x.1.val := by
        rw [← hz, vcell_fst_lt h h0]
      exact ⟨x, hxB, hs, Or.inl ⟨h, hv⟩⟩
    · have hge : u ≤ x.1.val := by omega
      have hv : x.1.val + 1 = z.1.val := by
        rw [← hz, vcell_fst_ge hge hl]
      exact ⟨x, hxB, hs, Or.inr ⟨hge, hv⟩⟩
  · rintro ⟨x, hxB, hs, hV⟩
    have h0 : x.1.val ≠ 0 := by
      rcases hV with ⟨hlt, heq⟩ | ⟨hge, heq⟩ <;> omega
    have hl : x.1.val ≠ n - 1 := by
      rcases hV with ⟨hlt, heq⟩ | ⟨hge, heq⟩
      · omega
      · have := z.1.isLt; omega
    refine ⟨x, hxB, h0, hl, ?_⟩
    by_cases h : x.1.val < u
    · rcases hV with ⟨hlt, heq⟩ | ⟨hge, heq⟩
      · exact vcell_eq_of_lt h h0 heq hs
      · omega
    · have hge : u ≤ x.1.val := by omega
      rcases hV with ⟨hlt, heq⟩ | ⟨hge', heq⟩
      · omega
      · exact vcell_eq_of_ge hge hl heq hs

lemma mem_HF_iff_isHFlag {v : ℕ} (hv1 : 1 ≤ v) (hvn : v ≤ n - 1) {B : Finset (Point n)}
    {z : Point n} : z ∈ HF v B ↔ ∃ x ∈ B, IsHFlag v x z := by
  rw [mem_HF]
  constructor
  · rintro ⟨x, hxB, h0, hl, hz⟩
    have hs : x.1 = z.1 := by
      rw [← hcell_fst v x, hz]
    by_cases h : x.2.val < v
    · have hv : z.2.val + 1 = x.2.val := by
        rw [← hz, hcell_snd_lt h h0]
      exact ⟨x, hxB, hs, Or.inl ⟨h, hv⟩⟩
    · have hge : v ≤ x.2.val := by omega
      have hv : x.2.val + 1 = z.2.val := by
        rw [← hz, hcell_snd_ge hge hl]
      exact ⟨x, hxB, hs, Or.inr ⟨hge, hv⟩⟩
  · rintro ⟨x, hxB, hs, hH⟩
    have h0 : x.2.val ≠ 0 := by
      rcases hH with ⟨hlt, heq⟩ | ⟨hge, heq⟩ <;> omega
    have hl : x.2.val ≠ n - 1 := by
      rcases hH with ⟨hlt, heq⟩ | ⟨hge, heq⟩
      · omega
      · have := z.2.isLt; omega
    refine ⟨x, hxB, h0, hl, ?_⟩
    by_cases h : x.2.val < v
    · rcases hH with ⟨hlt, heq⟩ | ⟨hge, heq⟩
      · exact hcell_eq_of_lt h h0 heq hs
      · omega
    · have hge : v ≤ x.2.val := by omega
      rcases hH with ⟨hlt, heq⟩ | ⟨hge', heq⟩
      · omega
      · exact hcell_eq_of_ge hge hl heq hs

lemma VF_card {u : ℕ} {B : Finset (Point n)} (hcard : B.card = n)
    (hinjcol : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q) :
    (VF u B).card + (badRows B).card = n := by
  have hinjOn : Set.InjOn (vcell u) (↑(B.filter (fun x => x.1.val ≠ 0 ∧ x.1.val ≠ n - 1)) : Set (Point n)) := by
    intro x hx y hy hxy
    have h1 : x.2 = y.2 := by
      rw [← vcell_snd u x, ← vcell_snd u y, hxy]
    exact hinjcol x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 h1
  have himg : (VF u B).card = (B.filter (fun x => x.1.val ≠ 0 ∧ x.1.val ≠ n - 1)).card := by
    unfold VF
    rw [Finset.card_image_of_injOn hinjOn]
  have hbad : badRows B = B.filter (fun x => ¬ (x.1.val ≠ 0 ∧ x.1.val ≠ n - 1)) := by
    unfold badRows
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro (h | h) ⟨h0, hl⟩
      · exact h0 h
      · exact hl h
    · intro h
      by_cases h0 : x.1.val = 0
      · exact Or.inl h0
      · by_cases hl : x.1.val = n - 1
        · exact Or.inr hl
        · exact absurd ⟨h0, hl⟩ h
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := B) (p := fun x : Point n => x.1.val ≠ 0 ∧ x.1.val ≠ n - 1)
  rw [himg, hbad, hsplit, hcard]

lemma HF_card {v : ℕ} {B : Finset (Point n)} (hcard : B.card = n)
    (hinjrow : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q) :
    (HF v B).card + (badCols B).card = n := by
  have hinjOn : Set.InjOn (hcell v) (↑(B.filter (fun x => x.2.val ≠ 0 ∧ x.2.val ≠ n - 1)) : Set (Point n)) := by
    intro x hx y hy hxy
    have h1 : x.1 = y.1 := by
      rw [← hcell_fst v x, ← hcell_fst v y, hxy]
    exact hinjrow x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 h1
  have himg : (HF v B).card = (B.filter (fun x => x.2.val ≠ 0 ∧ x.2.val ≠ n - 1)).card := by
    unfold HF
    rw [Finset.card_image_of_injOn hinjOn]
  have hbad : badCols B = B.filter (fun x => ¬ (x.2.val ≠ 0 ∧ x.2.val ≠ n - 1)) := by
    unfold badCols
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro (h | h) ⟨h0, hl⟩
      · exact h0 h
      · exact hl h
    · intro h
      by_cases h0 : x.2.val = 0
      · exact Or.inl h0
      · by_cases hl : x.2.val = n - 1
        · exact Or.inr hl
        · exact absurd ⟨h0, hl⟩ h
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := B) (p := fun x : Point n => x.2.val ≠ 0 ∧ x.2.val ≠ n - 1)
  rw [himg, hbad, hsplit, hcard]

lemma badRows_card_le_two {B : Finset (Point n)}
    (hinjrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q) :
    (badRows B).card ≤ 2 := by
  have hsub : badRows B ⊆
      B.filter (fun x => x.1.val = 0) ∪ B.filter (fun x => x.1.val = n - 1) := by
    intro x hx
    obtain ⟨hxB, hx⟩ := Finset.mem_filter.mp hx
    rcases hx with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxB, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxB, h⟩)
  have h1 : (B.filter (fun x => x.1.val = 0)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    exact hinjrow p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
      (by rw [(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2])
  have h2 : (B.filter (fun x => x.1.val = n - 1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    exact hinjrow p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
      (by rw [(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2])
  calc (badRows B).card
      ≤ (B.filter (fun x => x.1.val = 0) ∪ B.filter (fun x => x.1.val = n - 1)).card :=
        Finset.card_le_card hsub
    _ ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ 1 + 1 := by omega
    _ = 2 := rfl

lemma badCols_card_le_two {B : Finset (Point n)}
    (hinjcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q) :
    (badCols B).card ≤ 2 := by
  have hsub : badCols B ⊆
      B.filter (fun x => x.2.val = 0) ∪ B.filter (fun x => x.2.val = n - 1) := by
    intro x hx
    obtain ⟨hxB, hx⟩ := Finset.mem_filter.mp hx
    rcases hx with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxB, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxB, h⟩)
  have h1 : (B.filter (fun x => x.2.val = 0)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    exact hinjcol p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
      (by rw [(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2])
  have h2 : (B.filter (fun x => x.2.val = n - 1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    exact hinjcol p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
      (by rw [(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2])
  calc (badCols B).card
      ≤ (B.filter (fun x => x.2.val = 0) ∪ B.filter (fun x => x.2.val = n - 1)).card :=
        Finset.card_le_card hsub
    _ ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ 1 + 1 := by omega
    _ = 2 := rfl

/-! ## Chain cells -/

section Chains

variable {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}

/-- A strictly monotone chain's indices are ordered as its rows. -/
lemma index_lt_of_row_lt {f : Fin L → Fin n} (hf : ∀ i j : Fin L, i < j → f i < f j)
    {i j : Fin L} (h : f i < f j) : i < j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact hlt
  · subst heq
    exact absurd h (lt_irrefl _)
  · exact absurd (hf j i hgt) (not_lt.mpr (le_of_lt h))

/-- An increasing chain cell above the cut has its column left of the cut. -/
lemma chainI_col_lt {u v : ℕ}
    (hcutI : ∀ i : Fin L, (row i).val < u ↔ (col i).val < v)
    {x : Point n} (hx : ∃ i : Fin L, (row i, col i) = x) (h : x.1.val < u) :
    x.2.val < v := by
  obtain ⟨i, hi⟩ := hx
  have h1 : (row i).val = x.1.val := congrArg (fun p : Point n => p.1.val) hi
  have h2 : (col i).val = x.2.val := congrArg (fun p : Point n => p.2.val) hi
  have := (hcutI i).mp (by rw [h1]; exact h)
  rwa [h2] at this

/-- An increasing chain cell below the cut has its column right of the cut. -/
lemma chainI_col_ge {u v : ℕ}
    (hcutI : ∀ i : Fin L, (row i).val < u ↔ (col i).val < v)
    {x : Point n} (hx : ∃ i : Fin L, (row i, col i) = x) (h : u ≤ x.1.val) :
    v ≤ x.2.val := by
  obtain ⟨i, hi⟩ := hx
  have h1 : (row i).val = x.1.val := congrArg (fun p : Point n => p.1.val) hi
  have h2 : (col i).val = x.2.val := congrArg (fun p : Point n => p.2.val) hi
  have hnlt : ¬ (row i).val < u := by rw [h1]; omega
  have hnv : ¬ (col i).val < v := fun hh => hnlt ((hcutI i).mpr hh)
  rw [h2] at hnv
  omega

/-- A decreasing chain cell above the cut has its column right of the cut. -/
lemma chainJ_col_ge {u v : ℕ}
    (hcutJ : ∀ j : Fin D, (row2 j).val < u ↔ v ≤ (col2 j).val)
    {x : Point n} (hx : ∃ j : Fin D, (row2 j, col2 j) = x) (h : x.1.val < u) :
    v ≤ x.2.val := by
  obtain ⟨j, hj⟩ := hx
  have h1 : (row2 j).val = x.1.val := congrArg (fun p : Point n => p.1.val) hj
  have h2 : (col2 j).val = x.2.val := congrArg (fun p : Point n => p.2.val) hj
  have := (hcutJ j).mp (by rw [h1]; exact h)
  rwa [h2] at this

/-- A decreasing chain cell below the cut has its column left of the cut. -/
lemma chainJ_col_lt {u v : ℕ}
    (hcutJ : ∀ j : Fin D, (row2 j).val < u ↔ v ≤ (col2 j).val)
    {x : Point n} (hx : ∃ j : Fin D, (row2 j, col2 j) = x) (h : u ≤ x.1.val) :
    x.2.val < v := by
  obtain ⟨j, hj⟩ := hx
  have h1 : (row2 j).val = x.1.val := congrArg (fun p : Point n => p.1.val) hj
  have h2 : (col2 j).val = x.2.val := congrArg (fun p : Point n => p.2.val) hj
  have hnlt : ¬ (row2 j).val < u := by rw [h1]; omega
  have hnv : ¬ v ≤ (col2 j).val := fun hh => hnlt ((hcutJ j).mpr hh)
  rw [h2] at hnv
  omega

/-- Monotonicity of an increasing chain, in the form used below. -/
lemma chainI_mono
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {x y : Point n} (hy : ∃ i : Fin L, (row i, col i) = y)
    (hx : ∃ i : Fin L, (row i, col i) = x) (h : y.1.val < x.1.val) : y.2.val < x.2.val := by
  obtain ⟨i, hi⟩ := hy
  obtain ⟨i', hi'⟩ := hx
  have hr : (row i).val < (row i').val := by
    have h1 : (row i).val = y.1.val := congrArg (fun p : Point n => p.1.val) hi
    have h2 : (row i').val = x.1.val := congrArg (fun p : Point n => p.1.val) hi'
    rw [h1, h2]; exact h
  have hidx : i < i' := index_lt_of_row_lt hrow hr
  have hcol' : (col i).val < (col i').val := hcol i i' hidx
  have h1 : (col i).val = y.2.val := congrArg (fun p : Point n => p.2.val) hi
  have h2 : (col i').val = x.2.val := congrArg (fun p : Point n => p.2.val) hi'
  rw [h1, h2] at hcol'
  exact hcol'

/-- Monotonicity of a decreasing chain, in the form used below. -/
lemma chainJ_mono
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {x y : Point n} (hy : ∃ j : Fin D, (row2 j, col2 j) = y)
    (hx : ∃ j : Fin D, (row2 j, col2 j) = x) (h : y.1.val < x.1.val) : x.2.val < y.2.val := by
  obtain ⟨i, hi⟩ := hy
  obtain ⟨i', hi'⟩ := hx
  have hr : (row2 i).val < (row2 i').val := by
    have h1 : (row2 i).val = y.1.val := congrArg (fun p : Point n => p.1.val) hi
    have h2 : (row2 i').val = x.1.val := congrArg (fun p : Point n => p.1.val) hi'
    rw [h1, h2]; exact h
  have hidx : i < i' := index_lt_of_row_lt hrow2 hr
  have hcol' : (col2 i').val < (col2 i).val := hcol2 i i' hidx
  have h1 : (col2 i).val = y.2.val := congrArg (fun p : Point n => p.2.val) hi
  have h2 : (col2 i').val = x.2.val := congrArg (fun p : Point n => p.2.val) hi'
  rw [h1, h2] at hcol'
  exact hcol'

/-- **Lemma 3.1**: a vertical flag of a chain cell never equals a horizontal flag of a
chain cell. -/
theorem no_vh_collision {u v : ℕ}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hcutI : ∀ i : Fin L, (row i).val < u ↔ (col i).val < v)
    (hcutJ : ∀ j : Fin D, (row2 j).val < u ↔ v ≤ (col2 j).val)
    {x y z : Point n}
    (hx : (∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x))
    (hy : (∃ i : Fin L, (row i, col i) = y) ∨ (∃ j : Fin D, (row2 j, col2 j) = y))
    (hV : IsVFlag u x z) (hH : IsHFlag v y z) : False := by
  obtain ⟨hx2, hxV⟩ := hV
  obtain ⟨hy1, hyH⟩ := hH
  have hx2v : x.2.val = z.2.val := congrArg Fin.val hx2
  have hy1v : y.1.val = z.1.val := congrArg Fin.val hy1
  rcases hxV with ⟨hxa, hxr⟩ | ⟨hxb, hxr⟩ <;> rcases hyH with ⟨hya, hyc⟩ | ⟨hyb, hyc⟩
  · -- `x` above the cut, `y` left of it: `y.1 < x.1`, `x.2 < y.2`
    have hrowlt : y.1.val < x.1.val := by omega
    have hcollt : x.2.val < y.2.val := by omega
    rcases hy with hyI | hyJ
    · have hy2lt : y.2.val < v := chainI_col_lt hcutI hyI (by omega)
      rcases hx with hxI | hxJ
      · have hm := chainI_mono hrow hcol hyI hxI hrowlt
        omega
      · have hx2ge : v ≤ x.2.val := chainJ_col_ge hcutJ hxJ (by omega)
        omega
    · have hy2ge : v ≤ y.2.val := chainJ_col_ge hcutJ hyJ (by omega)
      omega
  · -- `x` above the cut, `y` right of it: `y.1 < x.1`, `y.2 < x.2`
    have hrowlt : y.1.val < x.1.val := by omega
    have hcollt : y.2.val < x.2.val := by omega
    rcases hy with hyI | hyJ
    · have hy2lt : y.2.val < v := chainI_col_lt hcutI hyI (by omega)
      omega
    · rcases hx with hxI | hxJ
      · have hx2lt : x.2.val < v := chainI_col_lt hcutI hxI (by omega)
        omega
      · have hm := chainJ_mono hrow2 hcol2 hyJ hxJ hrowlt
        omega
  · -- `x` below the cut, `y` left of it: `x.1 < y.1`, `x.2 < y.2`
    have hrowlt : x.1.val < y.1.val := by omega
    have hcollt : x.2.val < y.2.val := by omega
    rcases hy with hyI | hyJ
    · have hy2ge : v ≤ y.2.val := chainI_col_ge hcutI hyI (by omega)
      omega
    · rcases hx with hxI | hxJ
      · have hx2ge : v ≤ x.2.val := chainI_col_ge hcutI hxI (by omega)
        omega
      · have hm := chainJ_mono hrow2 hcol2 hxJ hyJ hrowlt
        omega
  · -- `x` below the cut, `y` right of it: `x.1 < y.1`, `y.2 < x.2`
    have hrowlt : x.1.val < y.1.val := by omega
    have hcollt : y.2.val < x.2.val := by omega
    rcases hy with hyI | hyJ
    · have hy2ge : v ≤ y.2.val := chainI_col_ge hcutI hyI (by omega)
      rcases hx with hxI | hxJ
      · have hm := chainI_mono hrow hcol hxI hyI hrowlt
        omega
      · have hx2lt : x.2.val < v := chainJ_col_lt hcutJ hxJ (by omega)
        omega
    · have hy2lt : y.2.val < v := chainJ_col_lt hcutJ hyJ (by omega)
      omega

end Chains

/-- A vertical flag and a horizontal flag of the same black cell cannot coincide. -/
lemma not_vh_same_source {u v : ℕ} {x z : Point n} (hV : IsVFlag u x z)
    (hH : IsHFlag v x z) : False := by
  obtain ⟨hx2, hxV⟩ := hV
  obtain ⟨hx1, hxH⟩ := hH
  have h1 : x.1.val = z.1.val := congrArg Fin.val hx1
  rcases hxV with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

/-- A cell lying on one of the two chains. -/
def OnChains {L D : ℕ} (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n)
    (x : Point n) : Prop :=
  (∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x)

end Submission.Obl.SlackTwo__slot_count
