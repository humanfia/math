import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Lib.FoolingSlots
import Submission.Obl.SlackTwo__meet.Basic

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# The slot set of a cross cell

For a permutation `σ : Fin n → Fin n` and a cross cell `(rstar, cstar)` with `σ rstar = cstar`,
we define
* the `ownSlots`: in every row `r ≠ rstar` the horizontal neighbour of the black cell on the
  side **away** from `cstar`, when it exists;
* the `crossSlots`: in every row `r ≠ rstar` the cell `(r, σ (crossRow rstar r))`;
* the `crossRowSlots`: `(rstar, cstar - 1)` and `(rstar, cstar + 1)`, when on the board.

The multiset of slots has `2n - 2` cells; the only coincidences are `ownSlot r = crossSlot r`.
-/

namespace Submission.Obl.SlackTwo__meet

open Imo2025P6
open Submission.Lib.FoolingSlots

variable {n : ℕ} [NeZero n]

/-- The column of the own slot of row `r` (meaningful only when the row is in `ownRowSet`). -/
def ownColVal (σ : Fin n → Fin n) (cstar : Fin n) (r : Fin n) : ℕ :=
  if (σ r).val < cstar.val then (σ r).val - 1 else (σ r).val + 1

/-- The rows whose own slot is on the board. -/
def ownRowSet (σ : Fin n → Fin n) (rstar cstar : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun r : Fin n =>
    r ≠ rstar ∧
      (((σ r).val < cstar.val ∧ 0 < (σ r).val) ∨
       (cstar.val < (σ r).val ∧ (σ r).val + 1 < n))

theorem ownRowSet_spec (σ : Fin n → Fin n) (rstar cstar : Fin n) {r : Fin n}
    (h : r ∈ ownRowSet σ rstar cstar) :
    r ≠ rstar ∧
      (((σ r).val < cstar.val ∧ 0 < (σ r).val) ∨
       (cstar.val < (σ r).val ∧ (σ r).val + 1 < n)) := by
  simpa [ownRowSet] using h

theorem ownColVal_lt (σ : Fin n → Fin n) (rstar cstar : Fin n) {r : Fin n}
    (h : r ∈ ownRowSet σ rstar cstar) : ownColVal σ cstar r < n := by
  have hspec := ownRowSet_spec σ rstar cstar h
  have hlt := (σ r).isLt
  unfold ownColVal
  split_ifs with h1
  · omega
  · obtain ⟨-, hd | hd⟩ := hspec
    · obtain ⟨h1', h0⟩ := hd; omega
    · obtain ⟨-, h2⟩ := hd; omega

/-- The own flag of row `r` (for a row with an own slot). -/
def ownCell (σ : Fin n → Fin n) (rstar cstar : Fin n)
    (r : {r : Fin n // r ∈ ownRowSet σ rstar cstar}) : Point n :=
  (r.1, ⟨ownColVal σ cstar r.1, ownColVal_lt σ rstar cstar r.2⟩)

/-- The own slots of a board. -/
def ownSlots (σ : Fin n → Fin n) (rstar cstar : Fin n) : Finset (Point n) :=
  (ownRowSet σ rstar cstar).attach.image (ownCell σ rstar cstar)

/-- The cross flags of the rows other than the cross row. -/
def crossSlots (σ : Fin n → Fin n) (rstar : Fin n) : Finset (Point n) :=
  (Finset.univ.erase rstar).image (fun r => (r, σ (crossRow rstar r)))

/-- The two cells of the cross row next to the cross cell. -/
def crossRowSlots (rstar cstar : Fin n) : Finset (Point n) :=
  Finset.univ.filter fun z : Point n =>
    z.1 = rstar ∧ z.2 ≠ cstar ∧
      ((z.2.val + 1 = cstar.val) ∨ (cstar.val + 1 = z.2.val))

/-- The full slot set. -/
def slotSet (σ : Fin n → Fin n) (rstar cstar : Fin n) : Finset (Point n) :=
  ownSlots σ rstar cstar ∪ crossSlots σ rstar ∪ crossRowSlots rstar cstar

theorem ownCell_fst (σ : Fin n → Fin n) (rstar cstar : Fin n)
    (r : {r : Fin n // r ∈ ownRowSet σ rstar cstar}) : (ownCell σ rstar cstar r).1 = r.1 := rfl

theorem ownCell_injective (σ : Fin n → Fin n) (rstar cstar : Fin n) :
    Function.Injective (ownCell σ rstar cstar) := by
  intro r r' h
  have h1 : r.1 = r'.1 := by
    have := congrArg Prod.fst h
    simpa [ownCell] using this
  exact Subtype.ext h1

theorem ownSlots_card (σ : Fin n → Fin n) (rstar cstar : Fin n) :
    (ownSlots σ rstar cstar).card = (ownRowSet σ rstar cstar).card := by
  rw [ownSlots, Finset.card_image_of_injective]
  · simp
  · exact ownCell_injective σ rstar cstar

/-- `ownSlots` are white: their column is a neighbour of the black column. -/
theorem ownSlots_white (σ : Fin n → Fin n) (hσ : Function.Injective σ) (rstar cstar : Fin n) :
    ∀ z ∈ ownSlots σ rstar cstar, z.2 ≠ σ z.1 := by
  intro z hz
  simp only [ownSlots, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have hspec := ownRowSet_spec σ rstar cstar hr
  simp only [ownCell]
  unfold ownColVal
  split_ifs with h1
  · intro heq
    have h2 : (σ r).val - 1 = (σ r).val := congrArg Fin.val heq
    omega
  · intro heq
    have h2 : (σ r).val + 1 = (σ r).val := congrArg Fin.val heq
    omega

/-- Membership in `crossSlots`. -/
theorem mem_crossSlots (σ : Fin n → Fin n) (rstar : Fin n) {z : Point n} :
    z ∈ crossSlots σ rstar ↔ z.1 ≠ rstar ∧ z.2 = σ (crossRow rstar z.1) := by
  unfold crossSlots
  rw [Finset.mem_image]
  constructor
  · rintro ⟨r, hr, hrz⟩
    rw [Finset.mem_erase] at hr
    refine ⟨?_, ?_⟩
    · rw [← hrz]; exact hr.1
    · rw [← hrz]
  · rintro ⟨h1, h2⟩
    refine ⟨z.1, ?_, Prod.ext rfl h2.symm⟩
    rw [Finset.mem_erase]
    exact ⟨h1, Finset.mem_univ _⟩

/-- `crossSlots` are white: the column is the black column of a different row. -/
theorem crossSlots_white (σ : Fin n → Fin n) (hσ : Function.Injective σ) (rstar : Fin n) :
    ∀ z ∈ crossSlots σ rstar, z.2 ≠ σ z.1 := by
  intro z hz
  rw [mem_crossSlots] at hz
  obtain ⟨hr, hcol⟩ := hz
  have hne : crossRow rstar z.1 ≠ z.1 := by
    rcases lt_trichotomy z.1.val rstar.val with h | h | h
    · intro he
      have h1 := crossRow_of_lt (rstar := rstar) (r := z.1) h
      rw [he] at h1
      omega
    · exact absurd (Fin.ext h) hr
    · intro he
      have h1 := crossRow_of_gt (rstar := rstar) (r := z.1) h
      rw [he] at h1
      omega
  intro heq
  apply hne
  apply hσ
  rw [← hcol, heq]

theorem crossSlots_card (σ : Fin n → Fin n) (hσ : Function.Injective σ) (rstar : Fin n) :
    (crossSlots σ rstar).card = n - 1 := by
  rw [crossSlots, Finset.card_image_of_injOn]
  · simp
  · intro r _ r' _ h
    exact congrArg Prod.fst h

end Submission.Obl.SlackTwo__meet
