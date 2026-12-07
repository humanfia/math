import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# Helpers for the glue of `FoolingSlackOne.rigid_step_LD5`

The inward-flag set of the LD5 construction (session x0287's construction, see `PROOF.md`):
for every black cell of the board its two neighbours pointing into the quadrant of the cell.
`FlagPred` describes this set and `flagSet` is the set itself; the glue uses them to instantiate
the children of the split.  `box_comm` is the symmetry of the closed bounding box.
-/

namespace Submission.Obl.FoolingSlackOne__rigid_step_LD5

open Imo2025P6

variable {n L D : ℕ}

/-- `z` is an *inward flag*: one of the two cells adjacent to a black cell of one of the two
chains, on the sides pointing into the quadrant of that black cell. -/
def FlagPred (row : Fin L → Fin n) (col : Fin L → Fin n)
    (row2 : Fin D → Fin n) (col2 : Fin D → Fin n) (k m : ℕ) (z : Point n) : Prop :=
  ((∃ i : Fin L, i.val < k ∧ z.1.val + 1 = (row i).val ∧ z.2 = col i) ∨
   (∃ i : Fin L, i.val < k ∧ z.1 = row i ∧ z.2.val + 1 = (col i).val) ∨
   (∃ i : Fin L, k ≤ i.val ∧ (row i).val + 1 = z.1.val ∧ z.2 = col i) ∨
   (∃ i : Fin L, k ≤ i.val ∧ z.1 = row i ∧ (col i).val + 1 = z.2.val) ∨
   (∃ j : Fin D, j.val < m ∧ z.1.val + 1 = (row2 j).val ∧ z.2 = col2 j) ∨
   (∃ j : Fin D, j.val < m ∧ z.1 = row2 j ∧ (col2 j).val + 1 = z.2.val) ∨
   (∃ j : Fin D, m ≤ j.val ∧ (row2 j).val + 1 = z.1.val ∧ z.2 = col2 j) ∨
   (∃ j : Fin D, m ≤ j.val ∧ z.1 = row2 j ∧ z.2.val + 1 = (col2 j).val))

/-- The inward-flag set. -/
noncomputable def flagSet (row : Fin L → Fin n) (col : Fin L → Fin n)
    (row2 : Fin D → Fin n) (col2 : Fin D → Fin n) (k m : ℕ) : Finset (Point n) := by
  classical
  exact Finset.univ.filter (fun z => FlagPred row col row2 col2 k m z)

lemma mem_flagSet (row : Fin L → Fin n) (col : Fin L → Fin n)
    (row2 : Fin D → Fin n) (col2 : Fin D → Fin n) (k m : ℕ) (z : Point n) :
    z ∈ flagSet row col row2 col2 k m ↔ FlagPred row col row2 col2 k m z := by
  classical
  simp [flagSet]

/-- The closed bounding box relation is symmetric. -/
lemma box_comm {z z' b : Point n}
    (h : min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧
      min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) :
    min z'.1.val z.1.val ≤ b.1.val ∧ b.1.val ≤ max z'.1.val z.1.val ∧
      min z'.2.val z.2.val ≤ b.2.val ∧ b.2.val ≤ max z'.2.val z.2.val := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [min_comm]
  · rwa [max_comm]
  · rwa [min_comm]
  · rwa [max_comm]

end Submission.Obl.FoolingSlackOne__rigid_step_LD5
