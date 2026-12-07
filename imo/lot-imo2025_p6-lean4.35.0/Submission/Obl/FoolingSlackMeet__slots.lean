import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingSlots
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `Submission.FoolingSlackMeet.slots`

Slot bookkeeping at the shared cross cell `x* = (rstar, cstar)` of an increasing and a
decreasing chain of a permutation board `B` (given by its column map `σ`).

* `CrossAbove` / `CrossBelow`: the cross flag of a row above resp. below the cross row.
* `OwnRel` / `OwnAbove` / `OwnBelow`: the own flag of a row (the horizontal neighbour of the
  row's black cell on the side away from the cross column).
* `NearLeft` / `NearRight`: the two horizontal neighbours of the cross cell.
* `Slot`: the union of all of these.
* `Sep`: two cells are separated when a black cell lies in their closed bounding box.
-/

namespace Submission.Obl.FoolingSlackMeet__slots

open Imo2025P6
open Submission.Lib.FoolingSlots
open Submission.Lib.Fooling (BetweenBox)

variable {n : ℕ}

/-- The cross flag of a row above the cross row: the cell of the row in the column of the black
cell one row further towards the cross row. -/
def CrossAbove (σ : Fin n → Fin n) (rstar : Fin n) (z : Point n) : Prop :=
  z.1.val < rstar.val ∧ ∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s

/-- The cross flag of a row below the cross row. -/
def CrossBelow (σ : Fin n → Fin n) (rstar : Fin n) (z : Point n) : Prop :=
  rstar.val < z.1.val ∧ ∃ s : Fin n, s.val + 1 = z.1.val ∧ z.2 = σ s

/-- The own flag relation of a row `r` and a column `c`: `c` is the horizontal neighbour of
the black cell of row `r` on the side away from the cross column. -/
abbrev OwnRel (σ : Fin n → Fin n) (cstar : Fin n) (r c : Fin n) : Prop :=
  (c.val + 1 = (σ r).val ∧ (σ r).val < cstar.val) ∨
    ((σ r).val + 1 = c.val ∧ cstar.val < (σ r).val)

/-- The own flag of a row above the cross row. -/
def OwnAbove (σ : Fin n → Fin n) (rstar cstar : Fin n) (z : Point n) : Prop :=
  z.1.val < rstar.val ∧ OwnRel σ cstar z.1 z.2

/-- The own flag of a row below the cross row. -/
def OwnBelow (σ : Fin n → Fin n) (rstar cstar : Fin n) (z : Point n) : Prop :=
  rstar.val < z.1.val ∧ OwnRel σ cstar z.1 z.2

/-- The left neighbour of the cross cell. -/
abbrev NearLeft (rstar cstar : Fin n) (z : Point n) : Prop :=
  z.1 = rstar ∧ z.2.val + 1 = cstar.val

/-- The right neighbour of the cross cell. -/
abbrev NearRight (rstar cstar : Fin n) (z : Point n) : Prop :=
  z.1 = rstar ∧ cstar.val + 1 = z.2.val

/-- The slot predicate. -/
def Slot (σ : Fin n → Fin n) (rstar cstar : Fin n) (z : Point n) : Prop :=
  CrossAbove σ rstar z ∨ CrossBelow σ rstar z ∨ OwnAbove σ rstar cstar z ∨
    OwnBelow σ rstar cstar z ∨ NearLeft rstar cstar z ∨ NearRight rstar cstar z

/-- A cross flag in either direction. -/
def Cross (σ : Fin n → Fin n) (rstar : Fin n) (z : Point n) : Prop :=
  CrossAbove σ rstar z ∨ CrossBelow σ rstar z

/-- An own flag in either direction. -/
def Own (σ : Fin n → Fin n) (rstar cstar : Fin n) (z : Point n) : Prop :=
  OwnAbove σ rstar cstar z ∨ OwnBelow σ rstar cstar z

/-- A cell next to the cross cell. -/
abbrev Near (rstar cstar : Fin n) (z : Point n) : Prop :=
  NearLeft rstar cstar z ∨ NearRight rstar cstar z

/-- Two cells are separated when a black cell of `B` lies in their closed bounding box. -/
def Sep (B : Finset (Point n)) (z z' : Point n) : Prop :=
  ∃ b : Point n, b ∈ B ∧ BetweenBox z z' b

/-- Separation is symmetric. -/
lemma Sep.symm {B : Finset (Point n)} {z z' : Point n} (h : Sep B z z') : Sep B z' z := by
  obtain ⟨b, hb, hbox⟩ := h
  exact ⟨b, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩

/-- The slot set. -/
noncomputable def slotSet (σ : Fin n → Fin n) (rstar cstar : Fin n) : Finset (Point n) := by
  classical
  exact Finset.univ.filter (fun z => Slot σ rstar cstar z)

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

/-- The number of rows above `rstar` not on either of the two chains. -/
def outAbove {L D : ℕ} (row : Fin L → Fin n) (row2 : Fin D → Fin n) (rstar : Fin n) : ℕ :=
  rstar.val - (Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val)).card -
    (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val)).card

/-- The number of rows below `rstar` not on either of the two chains. -/
def outBelow {L D : ℕ} (row : Fin L → Fin n) (row2 : Fin D → Fin n) (rstar : Fin n) : ℕ :=
  (n - 1 - rstar.val) - (Finset.univ.filter (fun i : Fin L => rstar.val < (row i).val)).card -
    (Finset.univ.filter (fun j : Fin D => rstar.val < (row2 j).val)).card

lemma mem_slotSet {σ : Fin n → Fin n} {rstar cstar : Fin n} {z : Point n} :
    z ∈ slotSet σ rstar cstar ↔ Slot σ rstar cstar z := by
  simp [slotSet]

/-- The slot predicate splits into cross flags, own flags and the neighbours of the cross
cell. -/
lemma slot_iff {σ : Fin n → Fin n} {rstar cstar : Fin n} {z : Point n} :
    Slot σ rstar cstar z ↔ Cross σ rstar z ∨ Own σ rstar cstar z ∨ Near rstar cstar z := by
  simp only [Slot, Cross, Own, Near]
  tauto

/-- At the cross row there is no own flag (the own flag is defined on the side away from the
cross column, which is the row's own black column). -/
lemma ownRel_rstar_false {σ : Fin n → Fin n} {rstar cstar : Fin n} (hcstar : cstar = σ rstar)
    (c : Fin n) : ¬ OwnRel σ cstar rstar c := by
  intro h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hcstar] at h2
    exact absurd h2 (lt_irrefl _)
  · rw [hcstar] at h2
    exact absurd h2 (lt_irrefl _)

/-- The own flag of a row is unique. -/
lemma ownRel_unique {σ : Fin n → Fin n} {cstar : Fin n} {r c c' : Fin n}
    (h : OwnRel σ cstar r c) (h' : OwnRel σ cstar r c') : c = c' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
    exact Fin.ext (by omega)

variable [NeZero n]

/-- A cross-above cell is the cross flag of its row. -/
lemma crossAbove_eq_crossFlag {σ : Fin n → Fin n} {rstar : Fin n} {z : Point n}
    (h : CrossAbove σ rstar z) : z = crossFlag σ rstar z.1 := by
  obtain ⟨hzr, s, hs, hzs⟩ := h
  have hcs : crossRow rstar z.1 = s := Fin.ext (by rw [crossRow_of_lt hzr, hs])
  apply Prod.ext
  · rfl
  · rw [crossFlag_snd, hcs, ← hzs]

/-- A cross-below cell is the cross flag of its row. -/
lemma crossBelow_eq_crossFlag {σ : Fin n → Fin n} {rstar : Fin n} {z : Point n}
    (h : CrossBelow σ rstar z) : z = crossFlag σ rstar z.1 := by
  obtain ⟨hzr, s, hs, hzs⟩ := h
  have hcs : crossRow rstar z.1 = s := Fin.ext (by rw [crossRow_of_gt hzr]; omega)
  apply Prod.ext
  · rfl
  · rw [crossFlag_snd, hcs, ← hzs]

/-- The cross flags of the rows above the cross row. -/
def crossAboveSet (σ : Fin n → Fin n) (rstar : Fin n) : Finset (Point n) :=
  (Finset.Iio rstar).image (fun r => crossFlag σ rstar r)

/-- The cross flags of the rows below the cross row. -/
def crossBelowSet (σ : Fin n → Fin n) (rstar : Fin n) : Finset (Point n) :=
  (Finset.Ioi rstar).image (fun r => crossFlag σ rstar r)

lemma mem_crossAboveSet {σ : Fin n → Fin n} {rstar : Fin n} {z : Point n} :
    z ∈ crossAboveSet σ rstar ↔ CrossAbove σ rstar z := by
  constructor
  · intro h
    obtain ⟨r, hr, hrz⟩ := Finset.mem_image.mp h
    rw [Finset.mem_Iio] at hr
    have hz1 : z.1 = r := by rw [← hrz]; rfl
    have hz2 : z.2 = σ (crossRow rstar r) := by rw [← hrz]; rfl
    refine ⟨?_, crossRow rstar r, ?_, ?_⟩
    · rw [hz1]; exact hr
    · rw [hz1, crossRow_of_lt hr]
    · exact hz2
  · intro h
    obtain ⟨hzr, s, hs, hzs⟩ := h
    have hcf := crossAbove_eq_crossFlag ⟨hzr, s, hs, hzs⟩
    refine Finset.mem_image.mpr ⟨z.1, ?_, ?_⟩
    · rw [Finset.mem_Iio]; exact hzr
    · exact hcf.symm

lemma mem_crossBelowSet {σ : Fin n → Fin n} {rstar : Fin n} {z : Point n} :
    z ∈ crossBelowSet σ rstar ↔ CrossBelow σ rstar z := by
  constructor
  · intro h
    obtain ⟨r, hr, hrz⟩ := Finset.mem_image.mp h
    rw [Finset.mem_Ioi] at hr
    have hz1 : z.1 = r := by rw [← hrz]; rfl
    have hz2 : z.2 = σ (crossRow rstar r) := by rw [← hrz]; rfl
    refine ⟨?_, crossRow rstar r, ?_, ?_⟩
    · rw [hz1]; exact hr
    · rw [hz1, crossRow_of_gt hr]; omega
    · exact hz2
  · intro h
    obtain ⟨hzr, s, hs, hzs⟩ := h
    have hcf := crossBelow_eq_crossFlag ⟨hzr, s, hs, hzs⟩
    refine Finset.mem_image.mpr ⟨z.1, ?_, ?_⟩
    · rw [Finset.mem_Ioi]; exact hzr
    · exact hcf.symm

/-- A cross-above cell lies in the set of cross flags. -/
lemma crossAbove_mem_crossFlags {σ : Fin n → Fin n} {rstar : Fin n} {z : Point n}
    (h : CrossAbove σ rstar z) : z ∈ crossFlags σ rstar := by
  have hzr : z.1.val < rstar.val := h.1
  have hne : z.1 ≠ rstar := by
    intro he
    rw [he] at hzr
    exact absurd hzr (lt_irrefl _)
  refine Finset.mem_image.mpr ⟨z.1, ?_, ?_⟩
  · simp [Finset.mem_erase, hne]
  · exact (crossAbove_eq_crossFlag h).symm

/-- A cross-below cell lies in the set of cross flags. -/
lemma crossBelow_mem_crossFlags {σ : Fin n → Fin n} {rstar : Fin n} {z : Point n}
    (h : CrossBelow σ rstar z) : z ∈ crossFlags σ rstar := by
  have hzr : rstar.val < z.1.val := h.1
  have hne : z.1 ≠ rstar := by
    intro he
    rw [he] at hzr
    exact absurd hzr (lt_irrefl _)
  refine Finset.mem_image.mpr ⟨z.1, ?_, ?_⟩
  · simp [Finset.mem_erase, hne]
  · exact (crossBelow_eq_crossFlag h).symm

/-- Every cross flag is a cross-above or cross-below cell. -/
lemma cross_of_mem_crossFlags {σ : Fin n → Fin n} {rstar : Fin n} {z : Point n}
    (h : z ∈ crossFlags σ rstar) : Cross σ rstar z := by
  obtain ⟨r, hr, hrz⟩ := Finset.mem_image.mp h
  simp only [Finset.mem_erase] at hr
  have hne : r ≠ rstar := hr.1
  have hrv : r.val ≠ rstar.val := fun hv => hne (Fin.ext hv)
  have hz1 : z.1 = r := by rw [← hrz]; rfl
  have hz2 : z.2 = σ (crossRow rstar r) := by rw [← hrz]; rfl
  rcases lt_or_gt_of_ne hrv with hlt | hgt
  · left
    refine ⟨?_, crossRow rstar r, ?_, ?_⟩
    · rw [hz1]; exact hlt
    · rw [hz1, crossRow_of_lt hlt]
    · exact hz2
  · right
    refine ⟨?_, crossRow rstar r, ?_, ?_⟩
    · rw [hz1]; exact hgt
    · rw [hz1, crossRow_of_gt hgt]; omega
    · exact hz2

/-- The left neighbour of the cross cell is unique. -/
lemma nearLeft_unique {rstar cstar : Fin n} {z z' : Point n}
    (h : NearLeft rstar cstar z) (h' : NearLeft rstar cstar z') : z = z' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  exact Prod.ext (h1.trans h1'.symm) (Fin.ext (by omega))

/-- The right neighbour of the cross cell is unique. -/
lemma nearRight_unique {rstar cstar : Fin n} {z z' : Point n}
    (h : NearRight rstar cstar z) (h' : NearRight rstar cstar z') : z = z' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  exact Prod.ext (h1.trans h1'.symm) (Fin.ext (by omega))

/-! ## Separation criteria for pairs of slots -/

/-- Two cross flags are separated. -/
lemma sep_cross_cross {B : Finset (Point n)} {σ : Fin n → Fin n} {rstar : Fin n} {z z' : Point n}
    (hmem : ∀ r : Fin n, (r, σ r) ∈ B)
    (hz : Cross σ rstar z) (hz' : Cross σ rstar z') (hne : z ≠ z') : Sep B z z' := by
  have h1 : z ∈ crossFlags σ rstar := by
    rcases hz with h | h
    · exact crossAbove_mem_crossFlags h
    · exact crossBelow_mem_crossFlags h
  have h2 : z' ∈ crossFlags σ rstar := by
    rcases hz' with h | h
    · exact crossAbove_mem_crossFlags h
    · exact crossBelow_mem_crossFlags h
  have hsep : Submission.Lib.Fooling.Separated B (crossFlags σ rstar) :=
    crossFlags_separated (B := B) (σ := σ) hmem rstar
  exact hsep z h1 z' h2 hne

/-- Two own flags are separated. -/
lemma sep_own_own_slot {B : Finset (Point n)} {σ : Fin n → Fin n} {rstar cstar : Fin n}
    {z z' : Point n} (hmem : ∀ r : Fin n, (r, σ r) ∈ B) (hσ : Function.Injective σ)
    (hz : Own σ rstar cstar z) (hz' : Own σ rstar cstar z') (hne : z ≠ z') : Sep B z z' := by
  have hzr : OwnRel σ cstar z.1 z.2 := by
    rcases hz with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · exact h
  have hz'r : OwnRel σ cstar z'.1 z'.2 := by
    rcases hz' with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · exact h
  have hrow : z.1 ≠ z'.1 := by
    intro h1
    apply hne
    have h2 : z.2 = z'.2 := by
      have h' : OwnRel σ cstar z'.1 z.2 := by rwa [h1] at hzr
      exact ownRel_unique h' hz'r
    exact Prod.ext h1 h2
  exact sep_own_own hmem hσ hrow hzr hz'r

/-- A cross flag above its row is separated from every cell in a row strictly below its row. -/
lemma sep_ca_far {B : Finset (Point n)} {σ : Fin n → Fin n} {rstar : Fin n} {z z' : Point n}
    (hmem : ∀ r : Fin n, (r, σ r) ∈ B)
    (hz : CrossAbove σ rstar z) (hlt : z.1.val < z'.1.val) : Sep B z z' := by
  have hcf : crossFlag σ rstar z.1 = z := (crossAbove_eq_crossFlag hz).symm
  have hfar : (z.1.val < rstar.val ∧ z.1.val + 1 ≤ z'.1.val) ∨
      (rstar.val < z.1.val ∧ z'.1.val + 1 ≤ z.1.val) := Or.inl ⟨hz.1, by omega⟩
  obtain ⟨b, hb, hbox⟩ :=
    sep_crossFlag_of_far (B := B) (σ := σ) hmem (z := z') (r := z'.1) (r' := z.1) rfl hfar
  rw [hcf] at hbox
  exact ⟨b, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩

/-- A cross flag below its row is separated from every cell in a row strictly above its row. -/
lemma sep_cb_far {B : Finset (Point n)} {σ : Fin n → Fin n} {rstar : Fin n} {z z' : Point n}
    (hmem : ∀ r : Fin n, (r, σ r) ∈ B)
    (hz : CrossBelow σ rstar z) (hlt : z'.1.val < z.1.val) : Sep B z z' := by
  have hcf : crossFlag σ rstar z.1 = z := (crossBelow_eq_crossFlag hz).symm
  have hfar : (z.1.val < rstar.val ∧ z.1.val + 1 ≤ z'.1.val) ∨
      (rstar.val < z.1.val ∧ z'.1.val + 1 ≤ z.1.val) := Or.inr ⟨hz.1, by omega⟩
  obtain ⟨b, hb, hbox⟩ :=
    sep_crossFlag_of_far (B := B) (σ := σ) hmem (z := z') (r := z'.1) (r' := z.1) rfl hfar
  rw [hcf] at hbox
  exact ⟨b, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩

/-- An own flag is separated from a cell next to the cross cell. -/
lemma sep_own_near {B : Finset (Point n)} {σ : Fin n → Fin n} {rstar cstar : Fin n}
    {z z' : Point n} (hmem : ∀ r : Fin n, (r, σ r) ∈ B) (hσ : Function.Injective σ)
    (hcstar : cstar = σ rstar) (hz : Own σ rstar cstar z) (hz' : Near rstar cstar z') :
    Sep B z z' := by
  have hzr : OwnRel σ cstar z.1 z.2 := by
    rcases hz with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · exact h
  have hzn : z.1 ≠ rstar := by
    intro h
    exact ownRel_rstar_false hcstar z.2 (h ▸ hzr)
  rw [hcstar] at hzr
  rcases hz' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hc : z'.2.val + 1 = (σ rstar).val := by rw [← hcstar]; exact h2
    obtain ⟨b, hb, hbox⟩ := sep_crossRow_cell (B := B) (σ := σ) hmem hσ (Or.inl hc) hzn hzr
    have hcomm := Submission.Lib.Fooling.betweenBox_comm hbox
    exact ⟨b, hb, by simpa [BetweenBox, h1, Prod.mk.eta] using hcomm⟩
  · have hc : (σ rstar).val + 1 = z'.2.val := by rw [← hcstar]; exact h2
    obtain ⟨b, hb, hbox⟩ := sep_crossRow_cell (B := B) (σ := σ) hmem hσ (Or.inr hc) hzn hzr
    have hcomm := Submission.Lib.Fooling.betweenBox_comm hbox
    exact ⟨b, hb, by simpa [BetweenBox, h1, Prod.mk.eta] using hcomm⟩

/-- Two distinct cells next to the cross cell are separated. -/
lemma sep_near_near {B : Finset (Point n)} {σ : Fin n → Fin n} {rstar cstar : Fin n}
    {z z' : Point n} (hmem : ∀ r : Fin n, (r, σ r) ∈ B) (hcstar : cstar = σ rstar)
    (hz : Near rstar cstar z) (hz' : Near rstar cstar z') (hne : z ≠ z') : Sep B z z' := by
  have hxB : (rstar, cstar) ∈ B := by
    simpa [hcstar] using hmem rstar
  rcases hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩ <;> rcases hz' with ⟨hz1', hz2'⟩ | ⟨hz1', hz2'⟩
  · exfalso
    exact hne (nearLeft_unique ⟨hz1, hz2⟩ ⟨hz1', hz2'⟩)
  · refine ⟨(rstar, cstar), hxB, ?_⟩
    simp only [BetweenBox]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨(rstar, cstar), hxB, ?_⟩
    simp only [BetweenBox]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · exfalso
    exact hne (nearRight_unique ⟨hz1, hz2⟩ ⟨hz1', hz2'⟩)


/-! ## Classification of the non-separated pairs of slots -/

/-- Every pair of distinct non-separated slots is a same-side cross/own pair with the cross
flag at least as close to the cross row as the own flag. -/
lemma classify {B : Finset (Point n)} {σ : Fin n → Fin n} {rstar cstar : Fin n} {z z' : Point n}
    (hmem : ∀ r : Fin n, (r, σ r) ∈ B) (hσ : Function.Injective σ) (hcstar : cstar = σ rstar)
    (hz : Slot σ rstar cstar z) (hz' : Slot σ rstar cstar z') (hne : z ≠ z')
    (hns : ¬ Sep B z z') :
    (CrossBelow σ rstar z ∧ OwnBelow σ rstar cstar z' ∧ z.1.val ≤ z'.1.val) ∨
    (CrossBelow σ rstar z' ∧ OwnBelow σ rstar cstar z ∧ z'.1.val ≤ z.1.val) ∨
    (CrossAbove σ rstar z ∧ OwnAbove σ rstar cstar z' ∧ z'.1.val ≤ z.1.val) ∨
    (CrossAbove σ rstar z' ∧ OwnAbove σ rstar cstar z ∧ z.1.val ≤ z'.1.val) := by
  rcases slot_iff.mp hz with hC | hO | hN
  · rcases slot_iff.mp hz' with hC' | hO' | hN'
    · exact absurd (sep_cross_cross hmem hC hC' hne) hns
    · rcases hC with hCA | hCB
      · rcases hO' with hOA' | hOB'
        · by_cases hle : z'.1.val ≤ z.1.val
          · exact Or.inr (Or.inr (Or.inl ⟨hCA, hOA', hle⟩))
          · push_neg at hle
            exact absurd (sep_ca_far hmem hCA hle) hns
        · have h1 := hCA.1
          have h2 := hOB'.1
          exact absurd (sep_ca_far hmem hCA (by omega)) hns
      · rcases hO' with hOA' | hOB'
        · have h1 := hCB.1
          have h2 := hOA'.1
          exact absurd (sep_cb_far hmem hCB (by omega)) hns
        · by_cases hle : z.1.val ≤ z'.1.val
          · exact Or.inl ⟨hCB, hOB', hle⟩
          · push_neg at hle
            exact absurd (sep_cb_far hmem hCB hle) hns
    · rcases hN' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hC with hCA | hCB
        · exact absurd (sep_ca_far hmem hCA (by rw [h1]; exact hCA.1)) hns
        · exact absurd (sep_cb_far hmem hCB (by rw [h1]; exact hCB.1)) hns
      · rcases hC with hCA | hCB
        · exact absurd (sep_ca_far hmem hCA (by rw [h1]; exact hCA.1)) hns
        · exact absurd (sep_cb_far hmem hCB (by rw [h1]; exact hCB.1)) hns
  · rcases slot_iff.mp hz' with hC' | hO' | hN'
    · rcases hO with hOA | hOB
      · rcases hC' with hCA' | hCB'
        · by_cases hle : z.1.val ≤ z'.1.val
          · exact Or.inr (Or.inr (Or.inr ⟨hCA', hOA, hle⟩))
          · push_neg at hle
            exact absurd (Sep.symm (sep_ca_far hmem hCA' hle)) hns
        · have h1 := hOA.1
          have h2 := hCB'.1
          exact absurd (Sep.symm (sep_cb_far hmem hCB' (by omega))) hns
      · rcases hC' with hCA' | hCB'
        · have h1 := hOB.1
          have h2 := hCA'.1
          exact absurd (Sep.symm (sep_ca_far hmem hCA' (by omega))) hns
        · by_cases hle : z'.1.val ≤ z.1.val
          · exact Or.inr (Or.inl ⟨hCB', hOB, hle⟩)
          · push_neg at hle
            exact absurd (Sep.symm (sep_cb_far hmem hCB' hle)) hns
    · exact absurd (sep_own_own_slot hmem hσ hO hO' hne) hns
    · exact absurd (sep_own_near hmem hσ hcstar hO hN') hns
  · rcases slot_iff.mp hz' with hC' | hO' | hN'
    · rcases hN with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hC' with hCA' | hCB'
        · exact absurd (Sep.symm (sep_ca_far hmem hCA' (by rw [h1]; exact hCA'.1))) hns
        · exact absurd (Sep.symm (sep_cb_far hmem hCB' (by rw [h1]; exact hCB'.1))) hns
      · rcases hC' with hCA' | hCB'
        · exact absurd (Sep.symm (sep_ca_far hmem hCA' (by rw [h1]; exact hCA'.1))) hns
        · exact absurd (Sep.symm (sep_cb_far hmem hCB' (by rw [h1]; exact hCB'.1))) hns
    · exact absurd (Sep.symm (sep_own_near hmem hσ hcstar hO' hN)) hns
    · exact absurd (sep_near_near hmem hcstar hN hN' hne) hns


/-! ## Whiteness of the slots -/

/-- Every slot is white. -/
lemma slot_not_mem {B : Finset (Point n)} {σ : Fin n → Fin n} {rstar cstar : Fin n}
    (hgraph : ∀ r c : Fin n, (r, c) ∈ B ↔ c = σ r) (hσ : Function.Injective σ)
    (hcstar : cstar = σ rstar) :
    ∀ z : Point n, Slot σ rstar cstar z → z ∉ B := by
  intro z hz hzB
  have hcol : z.2 = σ z.1 := (hgraph z.1 z.2).mp hzB
  rcases hz with ⟨hz1, s, hs, hzs⟩ | ⟨hz1, s, hs, hzs⟩ | ⟨hz1, hrel⟩ | ⟨hz1, hrel⟩ |
    ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
  · -- cross above: `σ s = σ z.1` with `s = z.1 + 1`
    have hseq : s = z.1 := hσ (by rw [← hzs, hcol])
    have : s.val = z.1.val := by rw [hseq]
    omega
  · -- cross below
    have hseq : s = z.1 := hσ (by rw [← hzs, hcol])
    have : s.val = z.1.val := by rw [hseq]
    omega
  · -- own above
    rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hcol] at h1; omega
    · rw [hcol] at h1; omega
  · -- own below
    rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hcol] at h1; omega
    · rw [hcol] at h1; omega
  · -- left neighbour
    have h2 : z.2 = cstar := by rw [hcol, hz1, ← hcstar]
    rw [h2] at hz2
    omega
  · -- right neighbour
    have h2 : z.2 = cstar := by rw [hcol, hz1, ← hcstar]
    rw [h2] at hz2
    omega


/-! ## The slack split -/

/-- The two chains' rows above the cross row are distinct, so the number of chain cells above
the cross row is at most the number of rows above it. -/
lemma chain_rows_above_le {B : Finset (Point n)} {σ : Fin n → Fin n} {rstar cstar : Fin n}
    {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hgraph : ∀ r c : Fin n, (r, c) ∈ B ↔ c = σ r) (hcstar : cstar = σ rstar)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    {i0 : Fin L} {j0 : Fin D} (hi0 : row i0 = rstar) (hj0 : row2 j0 = rstar) :
    i0.val + j0.val ≤ rstar.val := by
  classical
  have hrowinj : Function.Injective row := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hij (ne_of_lt (hrow i j h))
    · exact absurd hij.symm (ne_of_lt (hrow j i h))
  have hrow2inj : Function.Injective row2 := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hij (ne_of_lt (hrow2 i j h))
    · exact absurd hij.symm (ne_of_lt (hrow2 j i h))
  have hrowuniq : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q := by
    intro p hp q hq hpq
    have hp2 : p.2 = σ p.1 := (hgraph p.1 p.2).mp hp
    have hq2 : q.2 = σ q.1 := (hgraph q.1 q.2).mp hq
    exact Prod.ext hpq (by rw [hp2, hq2, hpq])
  have hxmem : (rstar, cstar) ∈ chainSet row col ∩ chainSet row2 col2 := by
    refine Finset.mem_inter.mpr ⟨?_, ?_⟩
    · rw [chainSet]
      refine Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, ?_⟩
      have hci : col i0 = cstar := by
        have h := (hgraph (row i0) (col i0)).mp (hmem i0)
        rw [hi0] at h
        exact h.trans hcstar.symm
      exact Prod.ext hi0 hci
    · rw [chainSet]
      refine Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, ?_⟩
      have hcj : col2 j0 = cstar := by
        have h := (hgraph (row2 j0) (col2 j0)).mp (hmem2 j0)
        rw [hj0] at h
        exact h.trans hcstar.symm
      exact Prod.ext hj0 hcj
  have hchain := chainSet_inter_card_le_one hrow hcol hrow2 hcol2
  have hsub : ((Finset.Iio i0).image row) ∪ ((Finset.Iio j0).image row2) ⊆ Finset.Iio rstar := by
    intro r hr
    rw [Finset.mem_union] at hr
    rw [Finset.mem_Iio]
    rcases hr with hr | hr
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_Iio] at hi
      rw [← hi0]
      exact hrow i i0 hi
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_Iio] at hj
      rw [← hj0]
      exact hrow2 j j0 hj
  have hdisj : Disjoint ((Finset.Iio i0).image row) ((Finset.Iio j0).image row2) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    obtain ⟨i, hi, hri⟩ := Finset.mem_image.mp hr1
    obtain ⟨j, hj, hrj⟩ := Finset.mem_image.mp hr2
    rw [Finset.mem_Iio] at hi hj
    have hcells : (row i, col i) = (row2 j, col2 j) := by
      apply hrowuniq _ (hmem i) _ (hmem2 j)
      rw [hri, hrj]
    have hcell1 : (row i, col i) ∈ chainSet row col ∩ chainSet row2 col2 := by
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · rw [chainSet]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      · rw [chainSet]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hcells.symm⟩
    have hne_cell : (row i, col i) ≠ (rstar, cstar) := by
      intro heq
      have h1 : (row i).val = rstar.val := congrArg (fun p => p.1.val) heq
      have h2 : row i < rstar := by rw [← hi0]; exact hrow i i0 hi
      exact absurd (Fin.ext h1) (ne_of_lt h2)
    have h2card : 1 < (chainSet row col ∩ chainSet row2 col2).card :=
      Finset.one_lt_card.mpr
        ⟨(rstar, cstar), hxmem, (row i, col i), hcell1, fun h => hne_cell h.symm⟩
    omega
  have hc1 : ((Finset.Iio i0).image row).card = i0.val := by
    rw [Finset.card_image_of_injOn]
    · rw [Fin.card_Iio]
    · intro i _ j _ h
      exact hrowinj h
  have hc2 : ((Finset.Iio j0).image row2).card = j0.val := by
    rw [Finset.card_image_of_injOn]
    · rw [Fin.card_Iio]
    · intro i _ j _ h
      exact hrow2inj h
  have hcu : (((Finset.Iio i0).image row) ∪ ((Finset.Iio j0).image row2)).card =
      i0.val + j0.val := by
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]
  have hle : (((Finset.Iio i0).image row) ∪ ((Finset.Iio j0).image row2)).card ≤ rstar.val := by
    have h := Finset.card_le_card hsub
    rwa [Fin.card_Iio] at h
  omega

/-- The two chains' rows below the cross row are distinct, so the number of chain cells below
the cross row is at most the number of rows below it. -/
lemma chain_rows_below_le {B : Finset (Point n)} {σ : Fin n → Fin n} {rstar cstar : Fin n}
    {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hgraph : ∀ r c : Fin n, (r, c) ∈ B ↔ c = σ r) (hcstar : cstar = σ rstar)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    {i0 : Fin L} {j0 : Fin D} (hi0 : row i0 = rstar) (hj0 : row2 j0 = rstar) :
    (L - 1 - i0.val) + (D - 1 - j0.val) ≤ n - 1 - rstar.val := by
  classical
  have hrowinj : Function.Injective row := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hij (ne_of_lt (hrow i j h))
    · exact absurd hij.symm (ne_of_lt (hrow j i h))
  have hrow2inj : Function.Injective row2 := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hij (ne_of_lt (hrow2 i j h))
    · exact absurd hij.symm (ne_of_lt (hrow2 j i h))
  have hrowuniq : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q := by
    intro p hp q hq hpq
    have hp2 : p.2 = σ p.1 := (hgraph p.1 p.2).mp hp
    have hq2 : q.2 = σ q.1 := (hgraph q.1 q.2).mp hq
    exact Prod.ext hpq (by rw [hp2, hq2, hpq])
  have hxmem : (rstar, cstar) ∈ chainSet row col ∩ chainSet row2 col2 := by
    refine Finset.mem_inter.mpr ⟨?_, ?_⟩
    · rw [chainSet]
      refine Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, ?_⟩
      have hci : col i0 = cstar := by
        have h := (hgraph (row i0) (col i0)).mp (hmem i0)
        rw [hi0] at h
        exact h.trans hcstar.symm
      exact Prod.ext hi0 hci
    · rw [chainSet]
      refine Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, ?_⟩
      have hcj : col2 j0 = cstar := by
        have h := (hgraph (row2 j0) (col2 j0)).mp (hmem2 j0)
        rw [hj0] at h
        exact h.trans hcstar.symm
      exact Prod.ext hj0 hcj
  have hchain := chainSet_inter_card_le_one hrow hcol hrow2 hcol2
  have hsub : ((Finset.Ioi i0).image row) ∪ ((Finset.Ioi j0).image row2) ⊆ Finset.Ioi rstar := by
    intro r hr
    rw [Finset.mem_union] at hr
    rw [Finset.mem_Ioi]
    rcases hr with hr | hr
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_Ioi] at hi
      rw [← hi0]
      exact hrow i0 i hi
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_Ioi] at hj
      rw [← hj0]
      exact hrow2 j0 j hj
  have hdisj : Disjoint ((Finset.Ioi i0).image row) ((Finset.Ioi j0).image row2) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    obtain ⟨i, hi, hri⟩ := Finset.mem_image.mp hr1
    obtain ⟨j, hj, hrj⟩ := Finset.mem_image.mp hr2
    rw [Finset.mem_Ioi] at hi hj
    have hcells : (row i, col i) = (row2 j, col2 j) := by
      apply hrowuniq _ (hmem i) _ (hmem2 j)
      rw [hri, hrj]
    have hcell1 : (row i, col i) ∈ chainSet row col ∩ chainSet row2 col2 := by
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · rw [chainSet]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      · rw [chainSet]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hcells.symm⟩
    have hne_cell : (row i, col i) ≠ (rstar, cstar) := by
      intro heq
      have h1 : (row i).val = rstar.val := congrArg (fun p => p.1.val) heq
      have h2 : rstar < row i := by rw [← hi0]; exact hrow i0 i hi
      exact absurd (Fin.ext h1) (ne_of_gt h2)
    have h2card : 1 < (chainSet row col ∩ chainSet row2 col2).card :=
      Finset.one_lt_card.mpr
        ⟨(rstar, cstar), hxmem, (row i, col i), hcell1, fun h => hne_cell h.symm⟩
    omega
  have hc1 : ((Finset.Ioi i0).image row).card = L - 1 - i0.val := by
    rw [Finset.card_image_of_injOn]
    · rw [Fin.card_Ioi]
    · intro i _ j _ h
      exact hrowinj h
  have hc2 : ((Finset.Ioi j0).image row2).card = D - 1 - j0.val := by
    rw [Finset.card_image_of_injOn]
    · rw [Fin.card_Ioi]
    · intro i _ j _ h
      exact hrow2inj h
  have hcu : (((Finset.Ioi i0).image row) ∪ ((Finset.Ioi j0).image row2)).card =
      (L - 1 - i0.val) + (D - 1 - j0.val) := by
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]
  have hle : (((Finset.Ioi i0).image row) ∪ ((Finset.Ioi j0).image row2)).card ≤
      n - 1 - rstar.val := by
    have h := Finset.card_le_card hsub
    rwa [Fin.card_Ioi] at h
  omega

/-- **The slack split**: the rows above the cross row off both chains plus the rows below it
off both chains make up `n + 1 - L - D`. -/
lemma slack_identity {B : Finset (Point n)} {σ : Fin n → Fin n} {rstar cstar : Fin n}
    {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hgraph : ∀ r c : Fin n, (r, c) ∈ B ↔ c = σ r) (hcstar : cstar = σ rstar)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hxI : ∃ i : Fin L, row i = rstar) (hxJ : ∃ j : Fin D, row2 j = rstar) :
    outAbove row row2 rstar + outBelow row row2 rstar = n + 1 - L - D := by
  classical
  obtain ⟨i0, hi0⟩ := hxI
  obtain ⟨j0, hj0⟩ := hxJ
  have hA : (Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val)).card = i0.val := by
    have hset : Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val) = Finset.Iio i0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      constructor
      · intro h
        rw [← hi0] at h
        exact lt_of_lt_of_monotone hrow h
      · intro h
        rw [← hi0]
        exact hrow i i0 h
    rw [hset, Fin.card_Iio]
  have hB : (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val)).card = j0.val := by
    have hset : Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val) = Finset.Iio j0 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      constructor
      · intro h
        rw [← hj0] at h
        exact lt_of_lt_of_monotone hrow2 h
      · intro h
        rw [← hj0]
        exact hrow2 j j0 h
    rw [hset, Fin.card_Iio]
  have hC : (Finset.univ.filter (fun i : Fin L => rstar.val < (row i).val)).card =
      L - 1 - i0.val := by
    have hset : Finset.univ.filter (fun i : Fin L => rstar.val < (row i).val) = Finset.Ioi i0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
      constructor
      · intro h
        rw [← hi0] at h
        exact lt_of_lt_of_monotone hrow h
      · intro h
        rw [← hi0]
        exact hrow i0 i h
    rw [hset, Fin.card_Ioi]
  have hD : (Finset.univ.filter (fun j : Fin D => rstar.val < (row2 j).val)).card =
      D - 1 - j0.val := by
    have hset : Finset.univ.filter (fun j : Fin D => rstar.val < (row2 j).val) = Finset.Ioi j0 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
      constructor
      · intro h
        rw [← hj0] at h
        exact lt_of_lt_of_monotone hrow2 h
      · intro h
        rw [← hj0]
        exact hrow2 j0 j h
    rw [hset, Fin.card_Ioi]
  have hb1 := chain_rows_above_le hgraph hcstar hmem hcol hmem2 hrow2 hcol2 hrow hi0 hj0
  have hb2 := chain_rows_below_le hgraph hcstar hmem hcol hmem2 hrow2 hcol2 hrow hi0 hj0
  simp only [outAbove, outBelow, hA, hB, hC, hD]
  omega


/-! ## The own-flag set, the near set and the cross-flag set -/

/-- The set of own flags (in every row where the own flag exists). -/
noncomputable def ownSet (σ : Fin n → Fin n) (cstar : Fin n) : Finset (Point n) := by
  classical
  exact Finset.univ.filter (fun z => OwnRel σ cstar z.1 z.2)

/-- The two cells next to the cross cell. -/
noncomputable def nearSet (rstar cstar : Fin n) : Finset (Point n) := by
  classical
  exact Finset.univ.filter (fun z => Near rstar cstar z)

lemma mem_ownSet {σ : Fin n → Fin n} {cstar : Fin n} {z : Point n} :
    z ∈ ownSet σ cstar ↔ OwnRel σ cstar z.1 z.2 := by
  classical
  simp [ownSet]

lemma mem_nearSet {rstar cstar : Fin n} {z : Point n} :
    z ∈ nearSet rstar cstar ↔ Near rstar cstar z := by
  classical
  simp [nearSet]

/-- A row has an own flag when the horizontal neighbour of its black cell on the side away
from the cross column lies on the board. -/
abbrev hasOwn (σ : Fin n → Fin n) (cstar : Fin n) (r : Fin n) : Prop :=
  ∃ c : Fin n, OwnRel σ cstar r c

/-- The own flag of a row (a dummy value in rows without one). -/
noncomputable def ownFlag (σ : Fin n → Fin n) (cstar : Fin n) (r : Fin n) : Point n := by
  classical
  exact if h : hasOwn σ cstar r then (r, Classical.choose h) else (r, 0)

lemma ownFlag_fst (σ : Fin n → Fin n) (cstar : Fin n) (r : Fin n) :
    (ownFlag σ cstar r).1 = r := by
  unfold ownFlag
  split <;> rfl

lemma ownFlag_val {σ : Fin n → Fin n} {cstar : Fin n} {r : Fin n}
    (h : hasOwn σ cstar r) : ownFlag σ cstar r = (r, Classical.choose h) := by
  unfold ownFlag
  rw [dif_pos h]

lemma ownRel_hasOwn {σ : Fin n → Fin n} {cstar : Fin n} {r c : Fin n}
    (h : OwnRel σ cstar r c) : hasOwn σ cstar r := ⟨c, h⟩

lemma ownFlag_ownRel {σ : Fin n → Fin n} {cstar : Fin n} {r : Fin n}
    (h : hasOwn σ cstar r) : OwnRel σ cstar r (ownFlag σ cstar r).2 := by
  rw [ownFlag_val h]
  exact Classical.choose_spec h

lemma ownSet_eq_image (σ : Fin n → Fin n) (cstar : Fin n) :
    ownSet σ cstar = (Finset.univ.filter (fun r => hasOwn σ cstar r)).image (ownFlag σ cstar) := by
  classical
  ext z
  constructor
  · intro hz
    have hrel : OwnRel σ cstar z.1 z.2 := mem_ownSet.mp hz
    have hh : hasOwn σ cstar z.1 := ⟨z.2, hrel⟩
    refine Finset.mem_image.mpr ⟨z.1, ?_, ?_⟩
    · simp [Finset.mem_filter, hh]
    · rw [ownFlag_val hh]
      exact Prod.ext rfl (ownRel_unique (Classical.choose_spec hh) hrel)
  · intro hz
    obtain ⟨r, hr, hrz⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_filter] at hr
    rw [← hrz, mem_ownSet, ownFlag_fst]
    exact ownFlag_ownRel hr.2

lemma ownSet_card (σ : Fin n → Fin n) (cstar : Fin n) :
    (ownSet σ cstar).card = (Finset.univ.filter (fun r => hasOwn σ cstar r)).card := by
  classical
  rw [ownSet_eq_image, Finset.card_image_of_injOn]
  intro r _ r' _ h
  have h1 : (ownFlag σ cstar r).1 = (ownFlag σ cstar r').1 := congrArg Prod.fst h
  rw [ownFlag_fst, ownFlag_fst] at h1
  exact h1

/-- Every slot is a cross flag, an own flag or a cell next to the cross cell. -/
lemma slotSet_eq (σ : Fin n → Fin n) (rstar cstar : Fin n) (hcstar : cstar = σ rstar) :
    slotSet σ rstar cstar = crossFlags σ rstar ∪ ownSet σ cstar ∪ nearSet rstar cstar := by
  classical
  ext z
  rw [mem_slotSet]
  constructor
  · intro hz
    rcases slot_iff.mp hz with hC | hO | hN
    · rw [Finset.mem_union, Finset.mem_union]
      refine Or.inl (Or.inl ?_)
      rcases hC with h | h
      · exact crossAbove_mem_crossFlags h
      · exact crossBelow_mem_crossFlags h
    · rw [Finset.mem_union, Finset.mem_union]
      refine Or.inl (Or.inr ?_)
      rw [mem_ownSet]
      rcases hO with ⟨-, h⟩ | ⟨-, h⟩
      · exact h
      · exact h
    · rw [Finset.mem_union, Finset.mem_union]
      exact Or.inr (mem_nearSet.mpr hN)
  · intro hz
    rw [Finset.mem_union, Finset.mem_union] at hz
    rcases hz with (hA | hB) | hC
    · exact slot_iff.mpr (Or.inl (cross_of_mem_crossFlags hA))
    · have hrel : OwnRel σ cstar z.1 z.2 := mem_ownSet.mp hB
      have hne : z.1 ≠ rstar := by
        intro h
        exact ownRel_rstar_false hcstar z.2 (h ▸ hrel)
      rcases lt_or_gt_of_ne hne with h | h
      · exact slot_iff.mpr (Or.inr (Or.inl (Or.inl ⟨h, hrel⟩)))
      · exact slot_iff.mpr (Or.inr (Or.inl (Or.inr ⟨h, hrel⟩)))
    · exact slot_iff.mpr (Or.inr (Or.inr (mem_nearSet.mp hC)))


/-! ## Counting: the coincidences of the own and cross flags -/

/-- The coincidence condition above the cross row. -/
abbrev coinAbove (σ : Fin n → Fin n) (rstar cstar : Fin n) (r : Fin n) : Prop :=
  (∃ s : Fin n, s.val = r.val + 1 ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val) ∨
    (∃ s : Fin n, s.val = r.val + 1 ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val)

/-- The coincidence condition below the cross row. -/
abbrev coinBelow (σ : Fin n → Fin n) (rstar cstar : Fin n) (r : Fin n) : Prop :=
  (∃ s : Fin n, s.val + 1 = r.val ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val) ∨
    (∃ s : Fin n, s.val + 1 = r.val ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val)

lemma dAbove_eq (σ : Fin n → Fin n) (rstar cstar : Fin n) :
    dAbove σ rstar cstar =
      (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧
        coinAbove σ rstar cstar r)).card := rfl

lemma dBelow_eq (σ : Fin n → Fin n) (rstar cstar : Fin n) :
    dBelow σ rstar cstar =
      (Finset.univ.filter (fun r : Fin n => rstar.val < r.val ∧
        coinBelow σ rstar cstar r)).card := rfl

/-- Above the cross row the coincidence with the cross flag is exactly the own-flag relation
at the cross flag's column. -/
lemma coinAbove_iff {σ : Fin n → Fin n} {rstar cstar : Fin n} {r : Fin n}
    (hlt : r.val < rstar.val) :
    coinAbove σ rstar cstar r ↔ OwnRel σ cstar r (σ (crossRow rstar r)) := by
  have hcr : (crossRow rstar r).val = r.val + 1 := crossRow_of_lt hlt
  constructor
  · rintro (⟨s, hs, h1, h2⟩ | ⟨s, hs, h1, h2⟩)
    · left
      have hcs : crossRow rstar r = s := Fin.ext (by rw [hcr, hs])
      rw [hcs]; exact ⟨h1, h2⟩
    · right
      have hcs : crossRow rstar r = s := Fin.ext (by rw [hcr, hs])
      rw [hcs]; exact ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨crossRow rstar r, hcr, h1, h2⟩
    · exact Or.inr ⟨crossRow rstar r, hcr, h1, h2⟩

/-- Below the cross row the coincidence with the cross flag is exactly the own-flag relation
at the cross flag's column. -/
lemma coinBelow_iff {σ : Fin n → Fin n} {rstar cstar : Fin n} {r : Fin n}
    (hgt : rstar.val < r.val) :
    coinBelow σ rstar cstar r ↔ OwnRel σ cstar r (σ (crossRow rstar r)) := by
  have hcr : (crossRow rstar r).val = r.val - 1 := crossRow_of_gt hgt
  constructor
  · rintro (⟨s, hs, h1, h2⟩ | ⟨s, hs, h1, h2⟩)
    · left
      have hcs : crossRow rstar r = s := Fin.ext (by omega)
      rw [hcs]; exact ⟨h1, h2⟩
    · right
      have hcs : crossRow rstar r = s := Fin.ext (by omega)
      rw [hcs]; exact ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨crossRow rstar r, by omega, h1, h2⟩
    · exact Or.inr ⟨crossRow rstar r, by omega, h1, h2⟩

/-- The cells that are both a cross flag and an own flag: exactly one per coincidence row. -/
lemma crossFlags_inter_ownSet_card (σ : Fin n → Fin n) (rstar cstar : Fin n)
    (hσ : Function.Injective σ) :
    (crossFlags σ rstar ∩ ownSet σ cstar).card = dAbove σ rstar cstar + dBelow σ rstar cstar := by
  classical
  set coinRows : Finset (Fin n) :=
    Finset.univ.filter (fun r : Fin n => (r.val < rstar.val ∧ coinAbove σ rstar cstar r) ∨
      (rstar.val < r.val ∧ coinBelow σ rstar cstar r)) with hcoin
  have himg : crossFlags σ rstar ∩ ownSet σ cstar =
      coinRows.image (fun r => crossFlag σ rstar r) := by
    ext z
    constructor
    · intro hz
      rw [Finset.mem_inter] at hz
      obtain ⟨r, hr, hrz⟩ := Finset.mem_image.mp hz.1
      rw [Finset.mem_erase] at hr
      have hrel : OwnRel σ cstar r (σ (crossRow rstar r)) := by
        have hz2 := mem_ownSet.mp hz.2
        rw [← hrz, crossFlag_fst, crossFlag_snd] at hz2
        exact hz2
      have hrv : r.val ≠ rstar.val := fun hv => hr.1 (Fin.ext hv)
      rcases lt_or_gt_of_ne hrv with hlt | hgt
      · refine Finset.mem_image.mpr ⟨r, ?_, hrz⟩
        rw [hcoin, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Or.inl ⟨hlt, (coinAbove_iff hlt).mpr hrel⟩⟩
      · refine Finset.mem_image.mpr ⟨r, ?_, hrz⟩
        rw [hcoin, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Or.inr ⟨hgt, (coinBelow_iff hgt).mpr hrel⟩⟩
    · intro hz
      obtain ⟨r, hr, hrz⟩ := Finset.mem_image.mp hz
      rw [hcoin, Finset.mem_filter] at hr
      rw [Finset.mem_inter]
      constructor
      · rw [← hrz]
        refine Finset.mem_image.mpr ⟨r, ?_, rfl⟩
        rw [Finset.mem_erase]
        rcases hr.2 with ⟨hlt, -⟩ | ⟨hgt, -⟩
        · exact ⟨fun h => absurd (h ▸ hlt) (lt_irrefl _), Finset.mem_univ r⟩
        · exact ⟨fun h => absurd (h ▸ hgt) (lt_irrefl _), Finset.mem_univ r⟩
      · rw [← hrz, mem_ownSet, crossFlag_fst, crossFlag_snd]
        rcases hr.2 with ⟨hlt, hc⟩ | ⟨hgt, hc⟩
        · exact (coinAbove_iff hlt).mp hc
        · exact (coinBelow_iff hgt).mp hc
  rw [himg, Finset.card_image_of_injOn]
  · have hsplit : coinRows =
        (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ coinAbove σ rstar cstar r)) ∪
        (Finset.univ.filter (fun r : Fin n => rstar.val < r.val ∧ coinBelow σ rstar cstar r)) := by
      ext r
      simp only [hcoin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [hsplit, Finset.card_union_of_disjoint, dAbove_eq, dBelow_eq]
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rw [Finset.mem_filter] at hr1 hr2
    omega
  · intro r _ r' _ h
    have h1 : (crossFlag σ rstar r).1 = (crossFlag σ rstar r').1 := congrArg Prod.fst h
    rw [crossFlag_fst, crossFlag_fst] at h1
    exact h1


/-! ## Counting: the own flags and the near cells -/

/-- A row has an own flag exactly when the black cell of the row is neither in the cross column
nor at an edge on the side away from it. -/
lemma hasOwn_iff {σ : Fin n → Fin n} {cstar : Fin n} {r : Fin n} :
    hasOwn σ cstar r ↔
      (1 ≤ (σ r).val ∧ (σ r).val < cstar.val) ∨
        ((σ r).val + 1 < n ∧ cstar.val < (σ r).val) := by
  constructor
  · rintro ⟨c, hcase⟩
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr ⟨by omega, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨⟨(σ r).val - 1, by omega⟩, ?_⟩
      refine Or.inl ⟨?_, h2⟩
      simp only [Fin.val_mk]
      omega
    · refine ⟨⟨(σ r).val + 1, by omega⟩, ?_⟩
      refine Or.inr ⟨?_, h2⟩
      simp only [Fin.val_mk]

/-- In every row other than the cross row, the own flag is missing exactly when the row's black
column is `0` or `n - 1`. -/
lemma not_hasOwn_iff {σ : Fin n → Fin n} {rstar cstar : Fin n} (hσ : Function.Injective σ)
    (hcstar : cstar = σ rstar) {r : Fin n} (hr : r ≠ rstar) :
    ¬ hasOwn σ cstar r ↔ (σ r).val = 0 ∨ (σ r).val = n - 1 := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have h1 : 1 ≤ (σ r).val := by omega
    have h2 : (σ r).val + 1 < n := by
      have := (σ r).isLt
      omega
    have hne : (σ r).val ≠ cstar.val := by
      intro hv
      exact hr (hσ (Fin.ext (by rw [hv, hcstar])))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h (hasOwn_iff.mpr (Or.inl ⟨h1, hlt⟩))
    · exact h (hasOwn_iff.mpr (Or.inr ⟨h2, hgt⟩))
  · intro hc
    have hclt : cstar.val < n := cstar.isLt
    intro hh
    rcases hc with h0 | hlast
    · rcases hasOwn_iff.mp hh with ⟨h1, -⟩ | ⟨-, h2⟩
      · omega
      · omega
    · rcases hasOwn_iff.mp hh with ⟨-, h2⟩ | ⟨h1, -⟩
      · omega
      · omega

/-- The cross row has no own flag. -/
lemma not_hasOwn_rstar {σ : Fin n → Fin n} {rstar cstar : Fin n} (hcstar : cstar = σ rstar) :
    ¬ hasOwn σ cstar rstar := by
  rintro ⟨c, hc⟩
  exact ownRel_rstar_false hcstar c hc

/-- The number of cells next to the cross cell. -/
lemma nearSet_card {rstar cstar : Fin n} (hn2 : 2 ≤ n) :
    (nearSet rstar cstar).card =
      (if cstar.val = 0 then 0 else 1) + (if cstar.val = n - 1 then 0 else 1) := by
  classical
  have hclt : cstar.val < n := cstar.isLt
  by_cases h0 : cstar.val = 0
  · have hn1 : cstar.val ≠ n - 1 := by omega
    have hset : nearSet rstar cstar = {(rstar, (⟨1, by omega⟩ : Fin n))} := by
      ext z
      rw [mem_nearSet, Finset.mem_singleton]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · omega
        · exact Prod.ext h1 (Fin.ext (by simp only [Fin.val_mk]; omega))
      · intro hz
        rw [hz]
        exact Or.inr ⟨rfl, by simp [h0]⟩
    rw [hset, Finset.card_singleton, if_pos h0, if_neg hn1]
  · by_cases hn1 : cstar.val = n - 1
    · have hset : nearSet rstar cstar = {(rstar, (⟨n - 2, by omega⟩ : Fin n))} := by
        ext z
        rw [mem_nearSet, Finset.mem_singleton]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Prod.ext h1 (Fin.ext (by simp only [Fin.val_mk]; omega))
          · omega
        · intro hz
          rw [hz]
          exact Or.inl ⟨rfl, by simp; omega⟩
      rw [hset, Finset.card_singleton, if_neg h0, if_pos hn1]
    · have hset : nearSet rstar cstar =
          {(rstar, (⟨cstar.val - 1, by omega⟩ : Fin n)),
           (rstar, (⟨cstar.val + 1, by omega⟩ : Fin n))} := by
        ext z
        rw [mem_nearSet, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left
            exact Prod.ext h1 (Fin.ext (by simp only [Fin.val_mk]; omega))
          · right
            exact Prod.ext h1 (Fin.ext (by simp only [Fin.val_mk]; omega))
        · rintro (h | h)
          · rw [h]
            exact Or.inl ⟨rfl, by simp; omega⟩
          · rw [h]
            exact Or.inr ⟨rfl, by simp⟩
      rw [hset, Finset.card_pair (by
        intro h
        have h' : (⟨cstar.val - 1, by omega⟩ : Fin n).val = (⟨cstar.val + 1, by omega⟩ : Fin n).val :=
          congrArg (fun p : Point n => p.2.val) h
        simp only at h'
        omega), if_neg h0, if_neg hn1]
      try omega

/-- The rows without an own flag are the cross row and the rows of columns `0` and `n - 1`
(when these are not the cross column); so there is exactly one more of them than there are
cells next to the cross cell. -/
lemma missRows_card {σ : Fin n → Fin n} {rstar cstar : Fin n} (hσ : Function.Injective σ)
    (hcstar : cstar = σ rstar) (hn2 : 2 ≤ n) :
    (Finset.univ.filter (fun r => ¬ hasOwn σ cstar r)).card =
      1 + (nearSet rstar cstar).card := by
  classical
  have hsurj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ
  obtain ⟨row0, hrow0⟩ := hsurj 0
  obtain ⟨rowL, hrowL⟩ := hsurj ⟨n - 1, by omega⟩
  have hclt : cstar.val < n := cstar.isLt
  -- `cstar = 0` would force `row0 = rstar`
  have hrow0_eq : cstar.val = 0 → row0 = rstar := by
    intro h0
    apply hσ
    apply Fin.ext
    rw [hrow0, ← hcstar]
    simp [h0]
  -- `cstar = n - 1` would force `rowL = rstar`
  have hrowL_eq : cstar.val = n - 1 → rowL = rstar := by
    intro hn1
    apply hσ
    apply Fin.ext
    rw [hrowL, ← hcstar]
    simp [hn1]
  by_cases h0 : cstar.val = 0
  · have hn1 : cstar.val ≠ n - 1 := by omega
    have hset : (Finset.univ.filter (fun r => ¬ hasOwn σ cstar r)) = {rstar, rowL} := by
      ext r
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hr⟩
        by_cases hr1 : r = rstar
        · exact Or.inl hr1
        · right
          rcases (not_hasOwn_iff hσ hcstar hr1).mp hr with hc | hc
          · exact absurd (by
              apply hσ
              apply Fin.ext
              rw [hc, ← hcstar]
              simp [h0]) hr1
          · apply hσ
            apply Fin.ext
            rw [hc, hrowL]
      · rintro (h | h)
        · rw [h]
          exact ⟨Finset.mem_univ _, not_hasOwn_rstar hcstar⟩
        · rw [h]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hne : rowL ≠ rstar := by
            intro he
            have h1 : cstar.val = n - 1 := by rw [hcstar, ← he, hrowL]
            omega
          exact (not_hasOwn_iff hσ hcstar hne).mpr (Or.inr (by rw [hrowL]))
    rw [hset, Finset.card_pair (by
      intro h
      have h1 : cstar.val = n - 1 := by rw [hcstar, h, hrowL]
      omega), nearSet_card hn2, if_pos h0, if_neg hn1]
  · by_cases hn1 : cstar.val = n - 1
    · have hset : (Finset.univ.filter (fun r => ¬ hasOwn σ cstar r)) = {rstar, row0} := by
        ext r
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨-, hr⟩
          by_cases hr1 : r = rstar
          · exact Or.inl hr1
          · right
            rcases (not_hasOwn_iff hσ hcstar hr1).mp hr with hc | hc
            · apply hσ
              apply Fin.ext
              rw [hc, hrow0]
              simp
            · exact absurd (by
                apply hσ
                apply Fin.ext
                rw [hc, ← hcstar]
                simp [hn1]) hr1
        · rintro (h | h)
          · rw [h]
            exact ⟨Finset.mem_univ _, not_hasOwn_rstar hcstar⟩
          · rw [h]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hne : row0 ≠ rstar := by
              intro he
              have h1 : cstar.val = 0 := by rw [hcstar, ← he, hrow0]; simp
              omega
            exact (not_hasOwn_iff hσ hcstar hne).mpr (Or.inl (by simp [hrow0]))
      rw [hset, Finset.card_pair (by
        intro h
        have h1 : cstar.val = 0 := by rw [hcstar, h, hrow0]; simp
        omega), nearSet_card hn2, if_neg h0, if_pos hn1]
    · have hset : (Finset.univ.filter (fun r => ¬ hasOwn σ cstar r)) = {rstar, row0, rowL} := by
        ext r
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨-, hr⟩
          by_cases hr1 : r = rstar
          · exact Or.inl hr1
          · rcases (not_hasOwn_iff hσ hcstar hr1).mp hr with hc | hc
            · right; left
              apply hσ
              apply Fin.ext
              rw [hc, hrow0]
              simp
            · right; right
              apply hσ
              apply Fin.ext
              rw [hc, hrowL]
        · rintro (h | h | h)
          · rw [h]
            exact ⟨Finset.mem_univ _, not_hasOwn_rstar hcstar⟩
          · rw [h]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hne : row0 ≠ rstar := by
              intro he
              exact h0 (by rw [hcstar, ← he, hrow0]; simp)
            exact (not_hasOwn_iff hσ hcstar hne).mpr (Or.inl (by simp [hrow0]))
          · rw [h]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hne : rowL ≠ rstar := by
              intro he
              exact hn1 (by rw [hcstar, ← he, hrowL])
            exact (not_hasOwn_iff hσ hcstar hne).mpr (Or.inr (by simp [hrowL]))
      have h1 : rstar ∉ ({row0, rowL} : Finset (Fin n)) := by
        rw [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact h0 (by rw [hcstar, h, hrow0]; simp)
        · exact hn1 (by rw [hcstar, h, hrowL])
      have h2 : row0 ≠ rowL := by
        intro h
        have hv : (0 : Fin n) = ⟨n - 1, by omega⟩ := by rw [← hrow0, h, hrowL]
        have hv' := congrArg (fun x : Fin n => x.val) hv
        simp only [Fin.val_mk, Fin.val_zero] at hv'
        omega
      rw [hset, Finset.card_insert_of_notMem h1, Finset.card_pair h2,
        nearSet_card hn2, if_neg h0, if_neg hn1]

/-- A cross flag never lies in the cross row. -/
lemma fst_ne_rstar_of_mem_crossFlags {σ : Fin n → Fin n} {rstar : Fin n} {z : Point n}
    (h : z ∈ crossFlags σ rstar) : z.1 ≠ rstar := by
  obtain ⟨r, hr, hrz⟩ := Finset.mem_image.mp h
  rw [Finset.mem_erase] at hr
  intro hz
  apply hr.1
  rw [← hrz, crossFlag_fst] at hz
  exact hz

/-- A cell next to the cross cell lies in the cross row. -/
lemma fst_of_near {rstar cstar : Fin n} {z : Point n} (h : Near rstar cstar z) : z.1 = rstar := by
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact h1
  · exact h1

/-- The number of slots. -/
lemma slotSet_card (σ : Fin n → Fin n) (rstar cstar : Fin n) (hσ : Function.Injective σ)
    (hcstar : cstar = σ rstar) (hn2 : 2 ≤ n) :
    (slotSet σ rstar cstar).card =
      2 * n - 2 - (dAbove σ rstar cstar + dBelow σ rstar cstar) := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun r => hasOwn σ cstar r)
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  have hmiss := missRows_card (σ := σ) (rstar := rstar) (cstar := cstar) hσ hcstar hn2
  have hA := crossFlags_card (σ := σ) rstar
  have hB := ownSet_card σ cstar
  have hAB := crossFlags_inter_ownSet_card σ rstar cstar hσ
  have hown : (ownSet σ cstar).card =
      n - (Finset.univ.filter (fun r => ¬ hasOwn σ cstar r)).card := by
    rw [hB]
    omega
  have hdAB : dAbove σ rstar cstar + dBelow σ rstar cstar ≤ n - 1 := by
    rw [← hAB]
    exact le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hA)
  rw [slotSet_eq σ rstar cstar hcstar]
  have hAC : Disjoint (crossFlags σ rstar) (nearSet rstar cstar) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact fst_ne_rstar_of_mem_crossFlags hz1 (fst_of_near (mem_nearSet.mp hz2))
  have hBC : Disjoint (ownSet σ cstar) (nearSet rstar cstar) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hrel : OwnRel σ cstar z.1 z.2 := mem_ownSet.mp hz1
    have hne : z.1 ≠ rstar := by
      intro h
      exact ownRel_rstar_false hcstar z.2 (h ▸ hrel)
    exact hne (fst_of_near (mem_nearSet.mp hz2))
  have hABC : Disjoint (crossFlags σ rstar ∪ ownSet σ cstar) (nearSet rstar cstar) :=
    Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hinter : (crossFlags σ rstar ∪ ownSet σ cstar) ∩ nearSet rstar cstar = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp hABC
  rw [Finset.card_union]
  rw [Finset.card_union]
  rw [hinter, Finset.card_empty]
  rw [hA, hown, hAB, hmiss]
  omega


end Submission.Obl.FoolingSlackMeet__slots

open Submission.Obl.FoolingSlackMeet__slots
open Imo2025P6 Submission.Lib.FoolingSlots Submission.Lib.Fooling

theorem Submission.FoolingSlackMeet.slots : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)) (σ : Fin n → Fin n) (rstar cstar : Fin n) (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ (r : Fin n) (c : Fin n), (r, c) ∈ B ↔ c = σ r) → Function.Injective σ → cstar = σ rstar → (∀ i : Fin L, (row i, col i) ∈ B) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ B) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∃ i : Fin L, row i = rstar) → (∃ j : Fin D, row2 j = rstar) → ∀ (S0 : Finset (Imo2025P6.Point n)), (∀ z : Imo2025P6.Point n, z ∈ S0 ↔ (z.1.val < rstar.val ∧ (∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s) ∨ rstar.val < z.1.val ∧ (∃ s : Fin n, s.val + 1 = z.1.val ∧ z.2 = σ s) ∨ z.1.val < rstar.val ∧ ((z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cstar.val) ∨ ((σ z.1).val + 1 = z.2.val ∧ cstar.val < (σ z.1).val)) ∨ rstar.val < z.1.val ∧ ((z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cstar.val) ∨ ((σ z.1).val + 1 = z.2.val ∧ cstar.val < (σ z.1).val)) ∨ z.1 = rstar ∧ z.2.val + 1 = cstar.val ∨ z.1 = rstar ∧ cstar.val + 1 = z.2.val)) → (∀ z : Imo2025P6.Point n, z ∈ S0 → z ∉ B) ∧ ((rstar.val - (Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val)).card - (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val)).card) + ((n - 1 - rstar.val) - (Finset.univ.filter (fun i : Fin L => rstar.val < (row i).val)).card - (Finset.univ.filter (fun j : Fin D => rstar.val < (row2 j).val)).card) = n + 1 - L - D) ∧ ((Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ (((∃ s : Fin n, s.val = r.val + 1 ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val)) ∨ ((∃ s : Fin n, s.val = r.val + 1 ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val))))).card + (Finset.univ.filter (fun r : Fin n => rstar.val < r.val ∧ (((∃ s : Fin n, s.val + 1 = r.val ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val)) ∨ ((∃ s : Fin n, s.val + 1 = r.val ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val))))).card + S0.card = 2 * n - 2) ∧ (∀ z : Imo2025P6.Point n, z ∈ S0 → ∀ z' : Imo2025P6.Point n, z' ∈ S0 → z ≠ z' → ¬ (∃ b : Imo2025P6.Point n, b ∈ B ∧ min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) → ((rstar.val < z.1.val ∧ (∃ s : Fin n, s.val + 1 = z.1.val ∧ z.2 = σ s) ∧ rstar.val < z'.1.val ∧ ((z'.2.val + 1 = (σ z'.1).val ∧ (σ z'.1).val < cstar.val) ∨ ((σ z'.1).val + 1 = z'.2.val ∧ cstar.val < (σ z'.1).val)) ∧ z.1.val ≤ z'.1.val) ∨ (rstar.val < z'.1.val ∧ (∃ s : Fin n, s.val + 1 = z'.1.val ∧ z'.2 = σ s) ∧ rstar.val < z.1.val ∧ ((z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cstar.val) ∨ ((σ z.1).val + 1 = z.2.val ∧ cstar.val < (σ z.1).val)) ∧ z'.1.val ≤ z.1.val) ∨ (z.1.val < rstar.val ∧ (∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s) ∧ z'.1.val < rstar.val ∧ ((z'.2.val + 1 = (σ z'.1).val ∧ (σ z'.1).val < cstar.val) ∨ ((σ z'.1).val + 1 = z'.2.val ∧ cstar.val < (σ z'.1).val)) ∧ z'.1.val ≤ z.1.val) ∨ (z'.1.val < rstar.val ∧ (∃ s : Fin n, s.val = z'.1.val + 1 ∧ z'.2 = σ s) ∧ z.1.val < rstar.val ∧ ((z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cstar.val) ∨ ((σ z.1).val + 1 = z.2.val ∧ cstar.val < (σ z.1).val)) ∧ z.1.val ≤ z'.1.val))) := by
  intro n inst h2 B σ rstar cstar L D row col row2 col2
    hgraph hσ hcstar hmem hrowI hcolI hmem2 hrow2 hcol2 hxI hxJ S0 hS0
  have hS0eq : S0 = slotSet σ rstar cstar := by
    ext z
    rw [hS0 z, mem_slotSet]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- every slot is white
    intro z hz
    rw [hS0eq] at hz
    exact slot_not_mem hgraph hσ hcstar z (mem_slotSet.mp hz)
  · -- the slack split
    exact slack_identity hgraph hcstar hmem hrowI hcolI hmem2 hrow2 hcol2 hxI hxJ
  · -- the cardinality of the slot set
    have hcard := slotSet_card σ rstar cstar hσ hcstar h2
    have hA := crossFlags_card (σ := σ) rstar
    have hAB := crossFlags_inter_ownSet_card σ rstar cstar hσ
    have hdAB : dAbove σ rstar cstar + dBelow σ rstar cstar ≤ n - 1 := by
      rw [← hAB]
      exact le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hA)
    rw [hS0eq]
    show dAbove σ rstar cstar + dBelow σ rstar cstar + (slotSet σ rstar cstar).card = 2 * n - 2
    omega
  · -- the classification of the non-separated pairs
    intro z hz z' hz' hne hns
    rw [hS0eq] at hz hz'
    have hns' : ¬ Sep B z z' := hns
    have hmemσ : ∀ r : Fin n, (r, σ r) ∈ B := fun r => (hgraph r (σ r)).mpr rfl
    rcases classify hmemσ hσ hcstar (mem_slotSet.mp hz) (mem_slotSet.mp hz') hne hns' with
      ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩
    · obtain ⟨h11, h12⟩ := h1
      obtain ⟨h21, h22⟩ := h2'
      exact Or.inl ⟨h11, h12, h21, h22, h3⟩
    · obtain ⟨h11, h12⟩ := h1
      obtain ⟨h21, h22⟩ := h2'
      exact Or.inr (Or.inl ⟨h11, h12, h21, h22, h3⟩)
    · obtain ⟨h11, h12⟩ := h1
      obtain ⟨h21, h22⟩ := h2'
      exact Or.inr (Or.inr (Or.inl ⟨h11, h12, h21, h22, h3⟩))
    · obtain ⟨h11, h12⟩ := h1
      obtain ⟨h21, h22⟩ := h2'
      exact Or.inr (Or.inr (Or.inr ⟨h11, h12, h21, h22, h3⟩))
