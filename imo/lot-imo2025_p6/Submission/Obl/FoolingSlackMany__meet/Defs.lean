import Mathlib
import ChallengeDeps
set_option autoImplicit false

/-!
# The slot construction at the shared cross cell (helper module for o091)

Notation for the glue of `Submission.FoolingSlackMany.meet`.  `B` is the permutation
board (given as the graph of `σ`), `x* = (rstar, cstar)` is the shared cell of the given
maximum increasing and maximum decreasing chains.

* `CrossAbove` / `CrossBelow`: the *cross flag* of a row above resp. below `rstar`, i.e.
  the cell of that row lying in the column of the black cell of the next row towards `rstar`.
* `OwnAbove` / `OwnBelow`: the *own flag* of a row, the horizontal neighbour of that row's
  black cell on the side away from `cstar`.
* `NearLeft` / `NearRight`: the two horizontal neighbours of `x*` in row `rstar`.
* `slotSet`: the union of all of these (`2n - 2 - d` cells, `d` the coincidences).
* `dAbove` / `dBelow`: the number of rows above resp. below `rstar` whose own flag and cross
  flag coincide.
* `outAbove` / `outBelow`: the number of rows above resp. below `rstar` that lie on neither
  of the two given chains (the number of slots to delete on that side).
-/

namespace Submission.Obl.FoolingSlackMany__meet

open Imo2025P6

variable {n : ℕ}

/-- A set of `n` cells with no two in the same row meets every row. -/
theorem exists_black_row {B : Finset (Point n)} (hcard : B.card = n)
    (hinj : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q) (r : Fin n) : ∃ c : Fin n, (r, c) ∈ B := by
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

/-- Some black cell lies in the closed bounding box of `z` and `z'`. -/
def Sep (B : Finset (Point n)) (z z' : Point n) : Prop :=
  ∃ b : Point n, b ∈ B ∧ min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧
    min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val

lemma Sep.symm {B : Finset (Point n)} {z z' : Point n} (h : Sep B z z') : Sep B z' z := by
  obtain ⟨b, hb, h1, h2, h3, h4⟩ := h
  refine ⟨b, hb, ?_, ?_, ?_, ?_⟩
  · rw [min_comm]; exact h1
  · rw [max_comm]; exact h2
  · rw [min_comm]; exact h3
  · rw [max_comm]; exact h4

/-- The cross flag of a row above the cross row: it lies in the column of the black cell of the
next row towards the cross row. -/
def CrossAbove (σ : Fin n → Fin n) (rstar : Fin n) (z : Point n) : Prop :=
  z.1.val < rstar.val ∧ ∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s

/-- The cross flag of a row below the cross row. -/
def CrossBelow (σ : Fin n → Fin n) (rstar : Fin n) (z : Point n) : Prop :=
  rstar.val < z.1.val ∧ ∃ s : Fin n, s.val + 1 = z.1.val ∧ z.2 = σ s

/-- The own flag of a row above the cross row: the horizontal neighbour of the row's black cell
on the side away from the cross column. -/
def OwnAbove (σ : Fin n → Fin n) (rstar cstar : Fin n) (z : Point n) : Prop :=
  z.1.val < rstar.val ∧
    ((z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cstar.val) ∨
     ((σ z.1).val + 1 = z.2.val ∧ cstar.val < (σ z.1).val))

/-- The own flag of a row below the cross row. -/
def OwnBelow (σ : Fin n → Fin n) (rstar cstar : Fin n) (z : Point n) : Prop :=
  rstar.val < z.1.val ∧
    ((z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cstar.val) ∨
     ((σ z.1).val + 1 = z.2.val ∧ cstar.val < (σ z.1).val))

/-- The left neighbour of the cross cell. -/
def NearLeft (rstar cstar : Fin n) (z : Point n) : Prop :=
  z.1 = rstar ∧ z.2.val + 1 = cstar.val

/-- The right neighbour of the cross cell. -/
def NearRight (rstar cstar : Fin n) (z : Point n) : Prop :=
  z.1 = rstar ∧ cstar.val + 1 = z.2.val

/-- The slot set: cross flags, own flags and the two neighbours of the cross cell. -/
def Slot (σ : Fin n → Fin n) (rstar cstar : Fin n) (z : Point n) : Prop :=
  CrossAbove σ rstar z ∨ CrossBelow σ rstar z ∨ OwnAbove σ rstar cstar z ∨
    OwnBelow σ rstar cstar z ∨ NearLeft rstar cstar z ∨ NearRight rstar cstar z

/-- The slot set as a finset. -/
noncomputable def slotSet (σ : Fin n → Fin n) (rstar cstar : Fin n) : Finset (Point n) := by
  classical
  exact Finset.univ.filter (fun z => Slot σ rstar cstar z)

lemma mem_slotSet {σ : Fin n → Fin n} {rstar cstar : Fin n} {z : Point n} :
    z ∈ slotSet σ rstar cstar ↔ Slot σ rstar cstar z := by
  classical
  simp [slotSet]

/-- The number of rows above `rstar` whose own flag and cross flag coincide. -/
def dAbove (σ : Fin n → Fin n) (rstar cstar : Fin n) : ℕ :=
  (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧
    ((∃ s : Fin n, s.val = r.val + 1 ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val) ∨
     (∃ s : Fin n, s.val = r.val + 1 ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val)))).card

/-- The number of rows below `rstar` whose own flag and cross flag coincide. -/
def dBelow (σ : Fin n → Fin n) (rstar cstar : Fin n) : ℕ :=
  (Finset.univ.filter (fun r : Fin n => rstar.val < r.val ∧
    ((∃ s : Fin n, s.val + 1 = r.val ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val) ∨
     (∃ s : Fin n, s.val + 1 = r.val ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val)))).card

/-- The number of rows above `rstar` not on either of the two given chains. -/
def outAbove {L D : ℕ} (row : Fin L → Fin n) (row2 : Fin D → Fin n) (rstar : Fin n) : ℕ :=
  rstar.val - (Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val)).card -
    (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val)).card

/-- The number of rows below `rstar` not on either of the two given chains. -/
def outBelow {L D : ℕ} (row : Fin L → Fin n) (row2 : Fin D → Fin n) (rstar : Fin n) : ℕ :=
  (n - 1 - rstar.val) - (Finset.univ.filter (fun i : Fin L => rstar.val < (row i).val)).card -
    (Finset.univ.filter (fun j : Fin D => rstar.val < (row2 j).val)).card

end Submission.Obl.FoolingSlackMany__meet
