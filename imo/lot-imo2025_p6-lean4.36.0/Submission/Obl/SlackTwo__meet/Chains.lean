import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Lib.FoolingStructure
import Submission.Lib.FoolingSlots
import Submission.Obl.SlackTwo__meet.Basic

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Two chains through a cross cell

The row sets of a maximum increasing chain `I` and a maximum decreasing chain `J` of a
permutation board, meeting in one cell, cover `L + D - 1 = n - 2` rows; hence there are exactly
two *free rows* whose black cell lies on neither chain.
-/

namespace Submission.Obl.SlackTwo__meet

open Imo2025P6
open Submission.Lib.FoolingSlots

variable {n : ℕ} [NeZero n]

/-- The set of rows of a chain. -/
def chainRows {k : ℕ} (row : Fin k → Fin n) : Finset (Fin n) := Finset.univ.image row

theorem chainRows_card {k : ℕ} {row : Fin k → Fin n}
    (hrow : ∀ i j : Fin k, i < j → row i < row j) : (chainRows row).card = k := by
  rw [chainRows, Finset.card_image_of_injOn]
  · simp
  · intro i _ j _ hij
    rcases eq_or_ne i j with rfl | hne
    · rfl
    · rcases lt_or_gt_of_ne hne with h | h
      · exact absurd hij (ne_of_lt (hrow i j h))
      · exact absurd hij (ne_of_gt (hrow j i h))

theorem mem_chainRows {k : ℕ} {row : Fin k → Fin n} {r : Fin n} :
    r ∈ chainRows row ↔ ∃ i, row i = r := by
  simp [chainRows]

/-- Two chains of a permutation board (one increasing, one decreasing) pass through at most
one common row: in a common row they share the row's black cell, and two chains share at most
one cell. -/
theorem chainRows_inter_le_one {L D : ℕ} {σ : Fin n → Fin n}
    {row : Fin L → Fin n} {col : Fin L → Fin n} {row2 : Fin D → Fin n} {col2 : Fin D → Fin n}
    {B : Finset (Point n)}
    (hI : ∀ i, (row i, col i) ∈ B) (hJ : ∀ j, (row2 j, col2 j) ∈ B)
    (hσ : ∀ (r c : Fin n), (r, c) ∈ B → c = σ r)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i) :
    (chainRows row ∩ chainRows row2).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro r hr r' hr'
  simp only [Finset.mem_inter, mem_chainRows] at hr hr'
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hr
  obtain ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩ := hr'
  by_contra hne
  have hcell : ∀ (a : Fin L) (b : Fin D), row a = row2 b →
      (row a, col a) = (row2 b, col2 b) := by
    intro a b hab
    have h1 : col a = σ (row a) := hσ _ _ (hI a)
    have h2 : col2 b = σ (row2 b) := hσ _ _ (hJ b)
    rw [h1, h2, hab]
  have h1 : (row i, col i) = (row2 j, col2 j) := hcell i j (by rw [hi, hj])
  have h2 : (row i', col i') = (row2 j', col2 j') := hcell i' j' (by rw [hi', hj'])
  have hdistinct : (row i, col i) ≠ (row i', col i') := by
    intro h
    exact hne (by rw [← hi, ← hi']; exact congrArg Prod.fst h)
  have h2mem : (row i', col i') ∈ chainSet row col ∩ chainSet row2 col2 := by
    rw [Finset.mem_inter]
    exact ⟨Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩,
      h2 ▸ Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩⟩
  have h1mem : (row i, col i) ∈ chainSet row col ∩ chainSet row2 col2 := by
    rw [Finset.mem_inter]
    exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
      h1 ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  have hle := chainSet_inter_card_le_one hrow hcol hrow2 hcol2
  have h2card : 1 < (chainSet row col ∩ chainSet row2 col2).card := by
    rw [Finset.one_lt_card]
    exact ⟨_, h1mem, _, h2mem, hdistinct⟩
  omega

/-- The union of the two row sets. -/
def coveredRows {L D : ℕ} (row : Fin L → Fin n) (row2 : Fin D → Fin n) : Finset (Fin n) :=
  chainRows row ∪ chainRows row2

theorem coveredRows_card {L D : ℕ} {σ : Fin n → Fin n}
    {row : Fin L → Fin n} {col : Fin L → Fin n} {row2 : Fin D → Fin n} {col2 : Fin D → Fin n}
    {B : Finset (Point n)}
    (hI : ∀ i, (row i, col i) ∈ B) (hJ : ∀ j, (row2 j, col2 j) ∈ B)
    (hσ : ∀ (r c : Fin n), (r, c) ∈ B → c = σ r)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hmeet : ∃ i j, row i = row2 j) :
    (coveredRows row row2).card = L + D - 1 := by
  have h1 : (chainRows row).card = L := chainRows_card hrow
  have h2 : (chainRows row2).card = D := chainRows_card hrow2
  have h3 : (chainRows row ∩ chainRows row2).card ≤ 1 :=
    chainRows_inter_le_one hI hJ hσ hrow hcol hrow2 hcol2
  have h4 : 1 ≤ (chainRows row ∩ chainRows row2).card := by
    obtain ⟨i, j, hij⟩ := hmeet
    rw [Finset.one_le_card]
    refine ⟨row i, ?_⟩
    rw [Finset.mem_inter, mem_chainRows, mem_chainRows]
    exact ⟨⟨i, rfl⟩, ⟨j, hij.symm⟩⟩
  have hunion := Finset.card_union_add_card_inter (chainRows row) (chainRows row2)
  rw [coveredRows]
  omega

/-- The free rows: rows whose black cell lies on neither chain. -/
def freeRows {L D : ℕ} (row : Fin L → Fin n) (row2 : Fin D → Fin n) : Finset (Fin n) :=
  Finset.univ \ coveredRows row row2

theorem freeRows_card {L D : ℕ} {σ : Fin n → Fin n}
    {row : Fin L → Fin n} {col : Fin L → Fin n} {row2 : Fin D → Fin n} {col2 : Fin D → Fin n}
    {B : Finset (Point n)}
    (hI : ∀ i, (row i, col i) ∈ B) (hJ : ∀ j, (row2 j, col2 j) ∈ B)
    (hσ : ∀ (r c : Fin n), (r, c) ∈ B → c = σ r)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hmeet : ∃ i j, row i = row2 j) (hLD : L + D = n - 1) :
    (freeRows row row2).card = 2 := by
  have hcov : (coveredRows row row2).card = n - 2 := by
    rw [coveredRows_card hI hJ hσ hrow hcol hrow2 hcol2 hmeet]; omega
  obtain ⟨i, j, -⟩ := hmeet
  have hL : 0 < L := i.pos
  have hD : 0 < D := j.pos
  have hsub : coveredRows row row2 ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  calc (freeRows row row2).card
      = (Finset.univ : Finset (Fin n)).card - (coveredRows row row2).card := by
        rw [freeRows]; exact Finset.card_sdiff_of_subset hsub
    _ = n - (n - 2) := by rw [Finset.card_univ, Fintype.card_fin, hcov]
    _ = 2 := by omega

theorem mem_freeRows {L D : ℕ} (row : Fin L → Fin n) (row2 : Fin D → Fin n) {r : Fin n} :
    r ∈ freeRows row row2 ↔ r ∉ chainRows row ∧ r ∉ chainRows row2 := by
  simp [freeRows, coveredRows]

theorem mem_freeRows' {L D : ℕ} {row : Fin L → Fin n} {row2 : Fin D → Fin n} {r : Fin n} :
    r ∈ freeRows row row2 ↔ (∀ i, row i ≠ r) ∧ (∀ j, row2 j ≠ r) := by
  rw [mem_freeRows, mem_chainRows, mem_chainRows]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i he => h1 ⟨i, he⟩, fun j he => h2 ⟨j, he⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun ⟨i, hi⟩ => h1 i hi, fun ⟨j, hj⟩ => h2 j hj⟩

/-- Every row is a row of `I`, a row of `J`, or a free row. -/
theorem row_trichotomy {L D : ℕ} {row : Fin L → Fin n} {row2 : Fin D → Fin n} {r : Fin n} :
    (∃ i, row i = r) ∨ (∃ j, row2 j = r) ∨ r ∈ freeRows row row2 := by
  rcases em (∃ i, row i = r) with h | h
  · exact Or.inl h
  rcases em (∃ j, row2 j = r) with h2 | h2
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (by rw [mem_freeRows]; simp [mem_chainRows, h, h2]))

end Submission.Obl.SlackTwo__meet
