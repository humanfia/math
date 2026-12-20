import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingStructure
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackLD5.partition`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackLD5__partition`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackLD5__partition/`
belong to this obligation.

## Strategy

The board `all_black` is `n` cells with no two in a row and no two in a column, it is covered by
the increasing chain `I = (row, col)` and the decreasing chain `J = (row2, col2)`, and
`L + D = n`.  Since an increasing and a decreasing chain share at most one cell
(`Submission.Lib.FoolingStructure.chainSet_inter_card_le_one`), the cover forces `I` and `J` to be
disjoint: `|I ∪ J| = L + D = n = |all_black|`.

From `I ⊔ J = all_black`:

* every row is an `I`-row or a `J`-row (and the two kinds are distinct), and likewise for the
  columns;
* the rows below a row `r` are therefore split into the `I`-rows below `r` and the `J`-rows below
  `r`; counting them gives the four identities of the statement.

The counting itself is `card_rows_below_split`, `card_cols_below_split` (a disjoint-union
decomposition of the elements of `Fin n` below a threshold) together with `card_inc_below` and
`card_dec_below` (the indices of a monotone chain below a given index).
-/

namespace Submission.Obl.FoolingSlackLD5__partition

open Finset

variable {n : ℕ}

/-! ## Counting the elements of `Fin m` below or above an index -/

/-- The elements of `Fin m` strictly below `b` are counted by `b`. -/
lemma card_univ_filter_lt {m : ℕ} (b : Fin m) :
    ((Finset.univ : Finset (Fin m)).filter (fun x => x < b)).card = b.val := by
  have h : (Finset.univ : Finset (Fin m)).filter (fun x => x < b) = Finset.Iio b := by
    ext x; simp [Finset.mem_Iio]
  rw [h]; exact Fin.card_Iio b

/-- The elements of `Fin m` strictly above `b` are counted by `m - 1 - b`. -/
lemma card_univ_filter_gt {m : ℕ} (b : Fin m) :
    ((Finset.univ : Finset (Fin m)).filter (fun x => b < x)).card = m - 1 - b.val := by
  have h : (Finset.univ : Finset (Fin m)).filter (fun x => b < x) = Finset.Ioi b := by
    ext x; simp [Finset.mem_Ioi]
  rw [h]; exact Fin.card_Ioi b

/-! ## Indices of a monotone chain below a given index -/

/-- For a strictly increasing map on `Fin L`, the indices whose image is below `f i` are the
indices below `i`. -/
lemma card_inc_below {L : ℕ} {f : Fin L → Fin n}
    (hf : ∀ i j : Fin L, i < j → f i < f j) (i : Fin L) :
    ((Finset.univ : Finset (Fin L)).filter (fun i' => (f i').val < (f i).val)).card = i.val := by
  have h : ((Finset.univ : Finset (Fin L)).filter (fun i' => (f i').val < (f i).val))
      = ((Finset.univ : Finset (Fin L)).filter (fun i' => i' < i)) := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h'
      exact Submission.Lib.FoolingStructure.lt_of_lt_of_monotone hf h'
    · intro h'
      exact hf i' i h'
  rw [h, card_univ_filter_lt i]

/-- For a strictly decreasing map on `Fin D`, the indices whose image is below `f j` are the
indices above `j`. -/
lemma card_dec_below {D : ℕ} {f : Fin D → Fin n}
    (hf : ∀ i j : Fin D, i < j → f j < f i) (j : Fin D) :
    ((Finset.univ : Finset (Fin D)).filter (fun j' => (f j').val < (f j).val)).card
      = D - 1 - j.val := by
  have h : ((Finset.univ : Finset (Fin D)).filter (fun j' => (f j').val < (f j).val))
      = ((Finset.univ : Finset (Fin D)).filter (fun j' => j < j')) := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h'
      rcases lt_trichotomy j' j with hlt | heq | hgt
      · exact absurd h' (not_lt.mpr (le_of_lt (hf j' j hlt)))
      · rcases heq with rfl; exact absurd h' (lt_irrefl _)
      · exact hgt
    · intro h'
      exact hf j j' h'
  rw [h, card_univ_filter_gt j]

/-! ## Splitting the rows (and the columns) below a threshold along the two chains -/

/-- The rows below `r` split into the rows of the increasing chain below `r` and the rows of the
decreasing chain below `r`. -/
lemma card_rows_below_split {L D : ℕ} {row : Fin L → Fin n} {row2 : Fin D → Fin n}
    (hcover : ∀ s : Fin n, (∃ i : Fin L, row i = s) ∨ (∃ j : Fin D, row2 j = s))
    (hinj : Function.Injective row) (hinj2 : Function.Injective row2)
    (hdisj : ∀ i j, row i ≠ row2 j) (r : Fin n) :
    r.val = ((Finset.univ : Finset (Fin L)).filter (fun i => (row i).val < r.val)).card
          + ((Finset.univ : Finset (Fin D)).filter (fun j => (row2 j).val < r.val)).card := by
  classical
  set A : Finset (Fin L) := (Finset.univ).filter (fun i => (row i).val < r.val) with hA
  set B : Finset (Fin D) := (Finset.univ).filter (fun j => (row2 j).val < r.val) with hB
  set S : Finset (Fin n) := (Finset.univ).filter (fun s => s.val < r.val) with hS
  have hScard : S.card = r.val := by
    rw [hS]; exact card_univ_filter_lt r
  have hS_eq : S = A.image row ∪ B.image row2 := by
    ext s
    simp only [hS, hA, hB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    constructor
    · intro hs
      rcases hcover s with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨i, hs, rfl⟩
      · exact Or.inr ⟨j, hs, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact hi
      · exact hj
  have hAcard : (A.image row).card = A.card := Finset.card_image_of_injective A hinj
  have hBcard : (B.image row2).card = B.card := Finset.card_image_of_injective B hinj2
  have hdisj' : Disjoint (A.image row) (B.image row2) := by
    rw [Finset.disjoint_left]
    intro s hs hs'
    simp only [Finset.mem_image] at hs hs'
    obtain ⟨i, -, rfl⟩ := hs
    obtain ⟨j, -, hj⟩ := hs'
    exact hdisj i j hj.symm
  have hSe : S.card = A.card + B.card := by
    rw [hS_eq, Finset.card_union_of_disjoint hdisj', hAcard, hBcard]
  omega

/-- The columns below `r` split into the columns of the increasing chain below `r` and the
columns of the decreasing chain below `r`. -/
lemma card_cols_below_split {L D : ℕ} {col : Fin L → Fin n} {col2 : Fin D → Fin n}
    (hcover : ∀ s : Fin n, (∃ i : Fin L, col i = s) ∨ (∃ j : Fin D, col2 j = s))
    (hinj : Function.Injective col) (hinj2 : Function.Injective col2)
    (hdisj : ∀ i j, col i ≠ col2 j) (r : Fin n) :
    r.val = ((Finset.univ : Finset (Fin L)).filter (fun i => (col i).val < r.val)).card
          + ((Finset.univ : Finset (Fin D)).filter (fun j => (col2 j).val < r.val)).card := by
  classical
  set A : Finset (Fin L) := (Finset.univ).filter (fun i => (col i).val < r.val) with hA
  set B : Finset (Fin D) := (Finset.univ).filter (fun j => (col2 j).val < r.val) with hB
  set S : Finset (Fin n) := (Finset.univ).filter (fun s => s.val < r.val) with hS
  have hScard : S.card = r.val := by
    rw [hS]; exact card_univ_filter_lt r
  have hS_eq : S = A.image col ∪ B.image col2 := by
    ext s
    simp only [hS, hA, hB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    constructor
    · intro hs
      rcases hcover s with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨i, hs, rfl⟩
      · exact Or.inr ⟨j, hs, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact hi
      · exact hj
  have hAcard : (A.image col).card = A.card := Finset.card_image_of_injective A hinj
  have hBcard : (B.image col2).card = B.card := Finset.card_image_of_injective B hinj2
  have hdisj' : Disjoint (A.image col) (B.image col2) := by
    rw [Finset.disjoint_left]
    intro s hs hs'
    simp only [Finset.mem_image] at hs hs'
    obtain ⟨i, -, rfl⟩ := hs
    obtain ⟨j, -, hj⟩ := hs'
    exact hdisj i j hj.symm
  have hSe : S.card = A.card + B.card := by
    rw [hS_eq, Finset.card_union_of_disjoint hdisj', hAcard, hBcard]
  omega

/-- Of two complementary conditions `c < f j` and `f j < c` (the value `c` itself is never
taken), the two filters over `Fin D` cover everything. -/
lemma card_above_add_below {D : ℕ} (f : Fin D → ℕ) (c : ℕ) (hne : ∀ j, f j ≠ c) :
    ((Finset.univ : Finset (Fin D)).filter (fun j => c < f j)).card
  + ((Finset.univ : Finset (Fin D)).filter (fun j => f j < c)).card = D := by
  classical
  have hdisj : Disjoint ((Finset.univ : Finset (Fin D)).filter (fun j => c < f j))
                        ((Finset.univ : Finset (Fin D)).filter (fun j => f j < c)) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    omega
  have hunion : ((Finset.univ : Finset (Fin D)).filter (fun j => c < f j))
      ∪ ((Finset.univ : Finset (Fin D)).filter (fun j => f j < c)) = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      rcases lt_trichotomy (f j) c with h | h | h
      · exact Or.inr h
      · exact absurd h (hne j)
      · exact Or.inl h
  have h := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

end Submission.Obl.FoolingSlackLD5__partition

namespace Submission.FoolingSlackLD5

open Submission.Obl.FoolingSlackLD5__partition
open Submission.Lib.FoolingStructure

theorem partition : ∀ (n : ℕ), 9 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → 5 ≤ L ∧ 5 ≤ D → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) ∧ (∀ i : Fin L, (Finset.univ.filter (fun j : Fin D => (row2 j).val < (row i).val)).card = (row i).val - i.val) ∧ (∀ j : Fin D, (Finset.univ.filter (fun i : Fin L => (row i).val < (row2 j).val)).card = (row2 j).val - j.val) ∧ (∀ i : Fin L, (Finset.univ.filter (fun j : Fin D => (col i).val < (col2 j).val)).card = D + i.val - (col i).val) ∧ (∀ j : Fin D, (Finset.univ.filter (fun i : Fin L => (col i).val < (col2 j).val)).card = (col2 j).val - (D - 1 - j.val)) := by
  intro n hn all_black hcard hrowinj hcolinj L D row col row2 col2
    hmem hrow hcol hmem2 hrow2 hcol2 hmaxL hmaxD hLD hcover h5
  classical
  -- ## The chains are injective on their indices
  have hinjrow : Function.Injective row := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij (ne_of_lt (hrow i j hlt))
    · exact heq
    · exact absurd hij.symm (ne_of_lt (hrow j i hgt))
  have hinjrow2 : Function.Injective row2 := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij (ne_of_lt (hrow2 i j hlt))
    · exact heq
    · exact absurd hij.symm (ne_of_lt (hrow2 j i hgt))
  have hinjcol : Function.Injective col := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij (ne_of_lt (hcol i j hlt))
    · exact heq
    · exact absurd hij.symm (ne_of_lt (hcol j i hgt))
  have hinjcol2 : Function.Injective col2 := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij.symm (ne_of_lt (hcol2 i j hlt))
    · exact heq
    · exact absurd hij (ne_of_lt (hcol2 j i hgt))
  -- ## The two chains cover the board
  have hsup : all_black ⊆ chainSet row col ∪ chainSet row2 col2 := by
    intro x hx
    rcases hcover x hx with ⟨i, hi⟩ | ⟨j, hj⟩
    · rw [← hi]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · rw [← hj]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hge : all_black.card ≤ (chainSet row col ∪ chainSet row2 col2).card :=
    Finset.card_le_card hsup
  have hunion : chainSet row col ∪ chainSet row2 col2 = all_black :=
    Finset.eq_of_subset_of_card_le (chainSet_union_subset hmem hmem2) hge
  have hcardU : (chainSet row col ∪ chainSet row2 col2).card = n := by rw [hunion, hcard]
  have hcardI : (chainSet row col).card = L := chainSet_card hrow col
  have hcardJ : (chainSet row2 col2).card = D := chainSet_card hrow2 col2
  -- ## and are therefore disjoint (an increasing and a decreasing chain meet in at most one cell)
  have hinter0 : (chainSet row col ∩ chainSet row2 col2).card = 0 := by
    have h := Finset.card_union_add_card_inter (chainSet row col) (chainSet row2 col2)
    rw [hcardU, hcardI, hcardJ, hLD] at h
    omega
  have hinter : chainSet row col ∩ chainSet row2 col2 = ∅ := Finset.card_eq_zero.mp hinter0
  have hdisjCell : ∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j) := by
    intro i j hij
    have hmem' : (row i, col i) ∈ chainSet row col ∩ chainSet row2 col2 := by
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · rw [hij]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    rw [hinter] at hmem'
    exact absurd hmem' (Finset.notMem_empty _)
  -- ## Every row and every column is an `I`-row/column or a `J`-row/column
  have hinjrowFin : ∀ p ∈ all_black, ∀ q ∈ all_black, p.1 = q.1 → p = q := by
    intro p hp q hq hpq
    exact hrowinj p hp q hq (by rw [hpq])
  have hinjcolFin : ∀ p ∈ all_black, ∀ q ∈ all_black, p.2 = q.2 → p = q := by
    intro p hp q hq hpq
    exact hcolinj p hp q hq (by rw [hpq])
  have hexrow : ∀ s : Fin n, (∃ i : Fin L, row i = s) ∨ (∃ j : Fin D, row2 j = s) := by
    intro s
    obtain ⟨c, hc⟩ := exists_black_row (B := all_black) hcard hinjrowFin s
    rcases hcover (s, c) hc with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨i, by simpa using congrArg Prod.fst hi⟩
    · exact Or.inr ⟨j, by simpa using congrArg Prod.fst hj⟩
  have hexcol : ∀ s : Fin n, (∃ i : Fin L, col i = s) ∨ (∃ j : Fin D, col2 j = s) := by
    intro s
    obtain ⟨r, hr⟩ := exists_black_col (B := all_black) hcard hinjcolFin s
    rcases hcover (r, s) hr with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨i, by simpa using congrArg Prod.snd hi⟩
    · exact Or.inr ⟨j, by simpa using congrArg Prod.snd hj⟩
  -- ## Rows (columns) of `I` and of `J` are distinct
  have hdisjRow : ∀ i j, row i ≠ row2 j := by
    intro i j h
    have h1 : (row2 j, col2 j) = (row i, col i) :=
      eq_of_mem_row (hmem i) hinjrowFin (hmem2 j) (by simpa using h.symm)
    exact hdisjCell i j h1.symm
  have hdisjCol : ∀ i j, col i ≠ col2 j := by
    intro i j h
    have h1 : (row2 j, col2 j) = (row i, col i) :=
      eq_of_mem_col (hmem i) hinjcolFin (hmem2 j) (by simpa using h.symm)
    exact hdisjCell i j h1.symm
  -- ## The four count identities
  refine ⟨hdisjCell, ?_, ?_, ?_, ?_⟩
  · -- (C1) `#{J-rows below a_i} = a_i - i`
    intro i
    have h := card_rows_below_split (n := n) hexrow hinjrow hinjrow2 hdisjRow (row i)
    rw [card_inc_below hrow i] at h
    omega
  · -- (C2) `#{I-rows below b_j} = b_j - j`
    intro j
    have h := card_rows_below_split (n := n) hexrow hinjrow hinjrow2 hdisjRow (row2 j)
    rw [card_inc_below hrow2 j] at h
    omega
  · -- (C3) `#{J-columns above p_i} = D + i - p_i`
    intro i
    have h := card_cols_below_split (n := n) hexcol hinjcol hinjcol2 hdisjCol (col i)
    rw [card_inc_below hcol i] at h
    have hcompl : ((Finset.univ : Finset (Fin D)).filter
          (fun j => (col i).val < (col2 j).val)).card
        + ((Finset.univ : Finset (Fin D)).filter
          (fun j => (col2 j).val < (col i).val)).card = D :=
      card_above_add_below (fun j => (col2 j).val) ((col i).val)
        (fun j hc => hdisjCol i j (Fin.ext hc).symm)
    omega
  · -- (C4) `#{I-columns below q_j} = q_j - (D - 1 - j)`
    intro j
    have h := card_cols_below_split (n := n) hexcol hinjcol hinjcol2 hdisjCol (col2 j)
    rw [card_dec_below hcol2 j] at h
    omega

end Submission.FoolingSlackLD5
