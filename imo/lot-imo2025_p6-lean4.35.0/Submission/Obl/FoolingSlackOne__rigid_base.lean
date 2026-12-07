import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackOne__rigid_structure
import Submission.Obl.FoolingSlackOne__rigid_min_chain
import Submission.Obl.FoolingSlackOne__rigid_base_shape
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackOne.rigid_base`

The base case `n = 8` of the rigid induction.

* `Submission.FoolingSlackOne.rigid_min_chain` (o081, reused): `4 ≤ L` and `4 ≤ D`, hence
  `L = D = 4` because `L + D = 8`.
* `Submission.FoolingSlackOne.rigid_base_shape` (o104, the remaining child): with `L = D = 4`
  the board is one of the two rigid boards `(2,3,7,6,1,0,4,5)` and its transpose
  `(5,4,0,1,6,7,3,2)`.
* `rigid_base_witness_aux` (proved here, in the glue): each of the two boards has a separated
  set of 13 white cells; the witnesses are the explicit sets `wit1`, `wit2` below, checked by
  `decide`.
-/

namespace Submission.Obl.FoolingSlackOne__rigid_base

/-- The 13-cell witness for the board `(2,3,7,6,1,0,4,5)` (`PROOF.md` §4). -/
private def wit1 : Finset (Imo2025P6.Point 8) := ({((0 : Fin 8), (1 : Fin 8)), ((0 : Fin 8), (3 : Fin 8)), ((1 : Fin 8), (2 : Fin 8)), ((1 : Fin 8), (7 : Fin 8)), ((2 : Fin 8), (6 : Fin 8)), ((3 : Fin 8), (3 : Fin 8)), ((3 : Fin 8), (7 : Fin 8)), ((4 : Fin 8), (0 : Fin 8)), ((5 : Fin 8), (1 : Fin 8)), ((6 : Fin 8), (0 : Fin 8)), ((6 : Fin 8), (5 : Fin 8)), ((7 : Fin 8), (4 : Fin 8)), ((7 : Fin 8), (6 : Fin 8))} : Finset (Imo2025P6.Point 8))

/-- The 13-cell witness for the transposed board `(5,4,0,1,6,7,3,2)`; it is the transpose of
`wit1`. -/
private def wit2 : Finset (Imo2025P6.Point 8) := ({((0 : Fin 8), (4 : Fin 8)), ((0 : Fin 8), (6 : Fin 8)), ((1 : Fin 8), (0 : Fin 8)), ((1 : Fin 8), (5 : Fin 8)), ((2 : Fin 8), (1 : Fin 8)), ((3 : Fin 8), (0 : Fin 8)), ((3 : Fin 8), (3 : Fin 8)), ((4 : Fin 8), (7 : Fin 8)), ((5 : Fin 8), (6 : Fin 8)), ((6 : Fin 8), (2 : Fin 8)), ((6 : Fin 8), (7 : Fin 8)), ((7 : Fin 8), (1 : Fin 8)), ((7 : Fin 8), (3 : Fin 8))} : Finset (Imo2025P6.Point 8))

/-- **The two explicit separated sets of size 13.** This is the statement of the former child
`FoolingSlackOne.rigid_base_witness` (o105), now proved in the glue: `wit1` works for the board
`(2,3,7,6,1,0,4,5)` and `wit2` for its transpose. Each of the three conjuncts is decidable and
is checked by `decide`. -/
theorem rigid_base_witness_aux : (∃ S : Finset (Imo2025P6.Point 8), (∀ z ∈ S, z ∉ ({((0 : Fin 8), (2 : Fin 8)), ((1 : Fin 8), (3 : Fin 8)), ((2 : Fin 8), (7 : Fin 8)), ((3 : Fin 8), (6 : Fin 8)), ((4 : Fin 8), (1 : Fin 8)), ((5 : Fin 8), (0 : Fin 8)), ((6 : Fin 8), (4 : Fin 8)), ((7 : Fin 8), (5 : Fin 8))} : Finset (Imo2025P6.Point 8))) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ ({((0 : Fin 8), (2 : Fin 8)), ((1 : Fin 8), (3 : Fin 8)), ((2 : Fin 8), (7 : Fin 8)), ((3 : Fin 8), (6 : Fin 8)), ((4 : Fin 8), (1 : Fin 8)), ((5 : Fin 8), (0 : Fin 8)), ((6 : Fin 8), (4 : Fin 8)), ((7 : Fin 8), (5 : Fin 8))} : Finset (Imo2025P6.Point 8)), min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = 13) ∧ (∃ S : Finset (Imo2025P6.Point 8), (∀ z ∈ S, z ∉ ({((0 : Fin 8), (5 : Fin 8)), ((1 : Fin 8), (4 : Fin 8)), ((2 : Fin 8), (0 : Fin 8)), ((3 : Fin 8), (1 : Fin 8)), ((4 : Fin 8), (6 : Fin 8)), ((5 : Fin 8), (7 : Fin 8)), ((6 : Fin 8), (3 : Fin 8)), ((7 : Fin 8), (2 : Fin 8))} : Finset (Imo2025P6.Point 8))) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ ({((0 : Fin 8), (5 : Fin 8)), ((1 : Fin 8), (4 : Fin 8)), ((2 : Fin 8), (0 : Fin 8)), ((3 : Fin 8), (1 : Fin 8)), ((4 : Fin 8), (6 : Fin 8)), ((5 : Fin 8), (7 : Fin 8)), ((6 : Fin 8), (3 : Fin 8)), ((7 : Fin 8), (2 : Fin 8))} : Finset (Imo2025P6.Point 8)), min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = 13) := by
  constructor
  · refine ⟨wit1, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨wit2, ?_, ?_, ?_⟩ <;> decide

end Submission.Obl.FoolingSlackOne__rigid_base

theorem Submission.FoolingSlackOne.rigid_base : ∀ (all_black : Finset (Imo2025P6.Point 8)), all_black.card = 8 → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin 8) (row2 col2 : Fin D → Fin 8), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin 8), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin 8), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = 8 → (∀ x : Imo2025P6.Point 8, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → (∀ x : Imo2025P6.Point 8, x ∈ all_black → ¬ ((∃ (row' : Fin L → Fin 8) (col' : Fin L → Fin 8), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin D → Fin 8) (col' : Fin D → Fin 8), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ x)))) → ∃ S : Finset (Imo2025P6.Point 8), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = 8 - 1 + L + D - 2 := by
  intro all_black hcard hrow hcol L D row col row2 col2
    hmemI hrowI hcolI hmemJ hrowJ hcolJ hmaxL hmaxD hsum hcover hess
  -- o081: both chains have length at least 4; with L + D = 8 they have length 4.
  have hmin := Submission.FoolingSlackOne.rigid_min_chain 8 (by norm_num) all_black hcard hrow hcol
    L D row col row2 col2 hmemI hrowI hcolI hmemJ hrowJ hcolJ hmaxL hmaxD hsum hess
  obtain ⟨h4L, h4D⟩ := hmin
  have hL : L = 4 := by omega
  have hD : D = 4 := by omega
  subst L
  subst D
  -- The classification of the n = 8 rigid boards.
  have hshape := Submission.FoolingSlackOne.rigid_base_shape all_black hcard hrow hcol
    4 4 row col row2 col2 hmemI hrowI hcolI hmemJ hrowJ hcolJ hmaxL hmaxD hsum hcover hess rfl rfl
  rcases hshape with h | h
  · rw [h]
    obtain ⟨S, hw, hs, hc⟩ := Submission.Obl.FoolingSlackOne__rigid_base.rigid_base_witness_aux.1
    exact ⟨S, hw, hs, by omega⟩
  · rw [h]
    obtain ⟨S, hw, hs, hc⟩ := Submission.Obl.FoolingSlackOne__rigid_base.rigid_base_witness_aux.2
    exact ⟨S, hw, hs, by omega⟩
