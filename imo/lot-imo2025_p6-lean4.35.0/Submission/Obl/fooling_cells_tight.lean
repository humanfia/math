import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingTight__degree_exists
import Submission.Obl.FoolingTight__degree_separated
set_option linter.unusedVariables false

/-!
# `Submission.fooling_cells_tight`

Glue for the split of o059.  The two children are

* `Submission.FoolingTight.degree_exists`  — the degree set exists (permutation combinatorics),
* `Submission.FoolingTight.degree_separated` — in the tight case the degree set is separated.

The theorem below only applies them and transfers the cardinality `2 * n - 2` of the degree
set to the frozen value `n - 1 + L + D - 2` using `L + D = n + 1`.
-/

theorem Submission.fooling_cells_tight : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∃ S : Finset (Imo2025P6.Point n), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = n - 1 + L + D - 2 := by
  intro n inst h2 all_black hcard hinj1 hinj2 L D row col row2 col2
    hmemL hrowL hcolL hmemD hrowD hcolD hmaxL hmaxD hLD
  obtain ⟨S, hScard, hSwhite, hleft, hright, habove, hbelow⟩ :=
    Submission.FoolingTight.degree_exists n h2 all_black hcard hinj1 hinj2
  refine ⟨S, hSwhite, ?_, ?_⟩
  · exact Submission.FoolingTight.degree_separated n h2 all_black hcard hinj1 hinj2
      L D row col row2 col2 hmemL hrowL hcolL hmemD hrowD hcolD hmaxL hmaxD hLD
      S hScard hSwhite hleft hright habove hbelow
  · omega
