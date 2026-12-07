import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Lib.FoolingSlots

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-!
# Helpers for `Submission.SlackTwo.disjoint_sep`

The slot set `S0` of a cut `(u,v)` for a permutation board `B` consists of the centre
`(u-1,v-1)` together with the *vertical* and *horizontal* flags of the black cells, where a
flag points away from the cut.  This module collects:

* the flag predicates and the closed-bounding-box predicate (the latter is
  `Submission.Lib.Fooling.BetweenBox`);
* the elementary separation lemmas: two vertical flags, two horizontal flags, the centre
  against a flag, and a vertical against a horizontal flag of the *same* source;
* the construction of the unique black cell `x0` off the two chains (the free cell).
-/

namespace Submission.Obl.SlackTwo__disjoint_sep

open Imo2025P6

variable {n : ℕ}

/-- The centre cell of the cut. -/
def IsCentre (u v : ℕ) (z : Point n) : Prop :=
  z.1.val + 1 = u ∧ z.2.val + 1 = v

/-- `z` is the vertical flag of the black cell `x`: in the column of `x`, one row above it if
`x` is above the cut and one row below it otherwise. -/
def IsVFlag (u : ℕ) (x z : Point n) : Prop :=
  x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨
    (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))

/-- `z` is the horizontal flag of the black cell `x`: in the row of `x`, one column left of it
if `x` is left of the cut and one column right of it otherwise. -/
def IsHFlag (v : ℕ) (x z : Point n) : Prop :=
  x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨
    (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))

/-- `x` is a cell of one of the two chains. -/
def ChainCell {L D : ℕ} (row : Fin L → Fin n) (col : Fin L → Fin n)
    (row2 : Fin D → Fin n) (col2 : Fin D → Fin n) (x : Point n) : Prop :=
  (∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x)

lemma isVFlag_row {u : ℕ} {x z : Point n} (h : IsVFlag u x z) :
    (x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val) :=
  h.2

lemma isHFlag_col {v : ℕ} {x z : Point n} (h : IsHFlag v x z) :
    (x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val) :=
  h.2

/-- A vertical flag is determined by its source. -/
lemma isVFlag_unique {u : ℕ} {x z z' : Point n} (h : IsVFlag u x z)
    (h' : IsVFlag u x z') : z = z' := by
  obtain ⟨hc, hr⟩ := h
  obtain ⟨hc', hr'⟩ := h'
  have hrow : z.1 = z'.1 := by
    apply Fin.ext
    rcases hr with ⟨hxA, h1⟩ | ⟨hxB, h1⟩ <;> rcases hr' with ⟨hxA', h2⟩ | ⟨hxB', h2⟩ <;> omega
  have hcol : z.2 = z'.2 := by rw [← hc, ← hc']
  exact Prod.ext hrow hcol

/-- A horizontal flag is determined by its source. -/
lemma isHFlag_unique {v : ℕ} {x z z' : Point n} (h : IsHFlag v x z)
    (h' : IsHFlag v x z') : z = z' := by
  obtain ⟨hr, hc⟩ := h
  obtain ⟨hr', hc'⟩ := h'
  have hcol : z.2 = z'.2 := by
    apply Fin.ext
    rcases hc with ⟨hxA, h1⟩ | ⟨hxB, h1⟩ <;> rcases hc' with ⟨hxA', h2⟩ | ⟨hxB', h2⟩ <;> omega
  have hrow : z.1 = z'.1 := by rw [← hr, ← hr']
  exact Prod.ext hrow hcol

/-- **Two vertical flags are separated.** -/
theorem sep_vv {B : Finset (Point n)} {u : ℕ} {x y z z' : Point n}
    (hx : x ∈ B) (hy : y ∈ B)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hz : IsVFlag u x z) (hz' : IsVFlag u y z') (hne : z ≠ z') :
    ∃ b ∈ B, Submission.Lib.Fooling.BetweenBox z z' b := by
  have hxy : x ≠ y := by
    rintro rfl
    exact hne (isVFlag_unique hz hz')
  have hrowne : x.1.val ≠ y.1.val := by
    intro h
    exact hxy (hrow x hx y hy h)
  obtain ⟨hzc, hzr⟩ := hz
  obtain ⟨hz'c, hz'r⟩ := hz'
  rcases hzr with ⟨hxA, hzrA⟩ | ⟨hxB, hzrB⟩
  · rcases hz'r with ⟨hyA, hz'rA⟩ | ⟨hyB, hz'rB⟩
    · rcases lt_or_gt_of_ne hrowne with hlt | hgt
      · exact ⟨x, hx, by
          simp only [Submission.Lib.Fooling.BetweenBox]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> omega⟩
      · exact ⟨y, hy, by
          simp only [Submission.Lib.Fooling.BetweenBox]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> omega⟩
    · exact ⟨x, hx, by
        simp only [Submission.Lib.Fooling.BetweenBox]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> omega⟩
  · rcases hz'r with ⟨hyA, hz'rA⟩ | ⟨hyB, hz'rB⟩
    · exact ⟨y, hy, by
        simp only [Submission.Lib.Fooling.BetweenBox]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> omega⟩
    · rcases lt_or_gt_of_ne hrowne with hlt | hgt
      · exact ⟨y, hy, by
          simp only [Submission.Lib.Fooling.BetweenBox]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> omega⟩
      · exact ⟨x, hx, by
          simp only [Submission.Lib.Fooling.BetweenBox]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> omega⟩

/-- **Two horizontal flags are separated.** -/
theorem sep_hh {B : Finset (Point n)} {v : ℕ} {x y z z' : Point n}
    (hx : x ∈ B) (hy : y ∈ B)
    (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (hz : IsHFlag v x z) (hz' : IsHFlag v y z') (hne : z ≠ z') :
    ∃ b ∈ B, Submission.Lib.Fooling.BetweenBox z z' b := by
  have hxy : x ≠ y := by
    rintro rfl
    exact hne (isHFlag_unique hz hz')
  have hcolne : x.2.val ≠ y.2.val := by
    intro h
    exact hxy (hcol x hx y hy h)
  obtain ⟨hzr, hzc⟩ := hz
  obtain ⟨hz'r, hz'c⟩ := hz'
  rcases hzc with ⟨hxA, hzcA⟩ | ⟨hxB, hzcB⟩
  · rcases hz'c with ⟨hyA, hzcA'⟩ | ⟨hyB, hzcB'⟩
    · rcases lt_or_gt_of_ne hcolne with hlt | hgt
      · exact ⟨x, hx, by
          simp only [Submission.Lib.Fooling.BetweenBox]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> omega⟩
      · exact ⟨y, hy, by
          simp only [Submission.Lib.Fooling.BetweenBox]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> omega⟩
    · exact ⟨x, hx, by
        simp only [Submission.Lib.Fooling.BetweenBox]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> omega⟩
  · rcases hz'c with ⟨hyA, hzcA'⟩ | ⟨hyB, hzcB'⟩
    · exact ⟨y, hy, by
        simp only [Submission.Lib.Fooling.BetweenBox]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> omega⟩
    · rcases lt_or_gt_of_ne hcolne with hlt | hgt
      · exact ⟨y, hy, by
          simp only [Submission.Lib.Fooling.BetweenBox]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> omega⟩
      · exact ⟨x, hx, by
          simp only [Submission.Lib.Fooling.BetweenBox]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> omega⟩

/-- **The centre against a vertical flag**: the flag's source lies in the box. -/
theorem sep_centre_v {B : Finset (Point n)} {u v : ℕ} {x z z' : Point n}
    (hx : x ∈ B) (hz : IsCentre u v z) (hz' : IsVFlag u x z') :
    ∃ b ∈ B, Submission.Lib.Fooling.BetweenBox z z' b := by
  obtain ⟨hzu, hzv⟩ := hz
  obtain ⟨hz'c, hz'r⟩ := hz'
  exact ⟨x, hx, by
    simp only [Submission.Lib.Fooling.BetweenBox]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega⟩

/-- **The centre against a horizontal flag**: the flag's source lies in the box. -/
theorem sep_centre_h {B : Finset (Point n)} {u v : ℕ} {x z z' : Point n}
    (hx : x ∈ B) (hz : IsCentre u v z) (hz' : IsHFlag v x z') :
    ∃ b ∈ B, Submission.Lib.Fooling.BetweenBox z z' b := by
  obtain ⟨hzu, hzv⟩ := hz
  obtain ⟨hz'r, hz'c⟩ := hz'
  exact ⟨x, hx, by
    simp only [Submission.Lib.Fooling.BetweenBox]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega⟩

/-- **A vertical against a horizontal flag of the same source**: the source is in the box. -/
theorem sep_same_source {B : Finset (Point n)} {u v : ℕ} {x z z' : Point n}
    (hx : x ∈ B) (hz : IsVFlag u x z) (hz' : IsHFlag v x z') (hne : z ≠ z') :
    ∃ b ∈ B, Submission.Lib.Fooling.BetweenBox z z' b := by
  obtain ⟨hzc, hzr⟩ := hz
  obtain ⟨hz'r, hz'c⟩ := hz'
  exact ⟨x, hx, by
    simp only [Submission.Lib.Fooling.BetweenBox]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega⟩

/-- Membership in the cell set of a chain. -/
lemma mem_chainSet_iff {L : ℕ} {row col : Fin L → Fin n} {x : Point n} :
    x ∈ Submission.Lib.FoolingSlots.chainSet row col ↔ ∃ i : Fin L, (row i, col i) = x := by
  simp [Submission.Lib.FoolingSlots.chainSet]

/-- **The free cell.**  If the two chains are disjoint and `L + D = n - 1`, there is exactly
one black cell off both chains, and it is the only black cell off both chains. -/
theorem exists_free_cell {B : Finset (Point n)} {L D : ℕ}
    {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hn : 1 ≤ n) (hcard : B.card = n)
    (hI_mem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hI_row : ∀ i j : Fin L, i < j → row i < row j)
    (hJ_mem : ∀ j : Fin D, (row2 j, col2 j) ∈ B)
    (hJ_row : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hLD : L + D = n - 1)
    (hdisj : ∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) :
    ∃ x0 : Point n, x0 ∈ B ∧
      ¬ ChainCell row col row2 col2 x0 ∧
      (∀ y ∈ B, ¬ ChainCell row col row2 col2 y → y = x0) := by
  classical
  let I : Finset (Point n) := Submission.Lib.FoolingSlots.chainSet row col
  let J : Finset (Point n) := Submission.Lib.FoolingSlots.chainSet row2 col2
  have hIcard : I.card = L := Submission.Lib.FoolingSlots.chainSet_card hI_row col
  have hJcard : J.card = D := Submission.Lib.FoolingSlots.chainSet_card hJ_row col2
  have hdisj' : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro x hxI hxJ
    obtain ⟨i, hi⟩ := (mem_chainSet_iff.mp hxI)
    obtain ⟨j, hj⟩ := (mem_chainSet_iff.mp hxJ)
    exact hdisj i j (by rw [hi, hj])
  have hunion : (I ∪ J).card = n - 1 := by
    rw [Finset.card_union_of_disjoint hdisj', hIcard, hJcard, hLD]
  have hsub : I ∪ J ⊆ B := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, rfl⟩ := mem_chainSet_iff.mp hx
      exact hI_mem i
    · obtain ⟨j, rfl⟩ := mem_chainSet_iff.mp hx
      exact hJ_mem j
  have hdiff : (B \ (I ∪ J)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hcard, hunion]
    omega
  have hmemiff : ∀ {x : Point n}, ChainCell row col row2 col2 x ↔ x ∈ I ∪ J := by
    intro x
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Finset.mem_union_left _ (mem_chainSet_iff.mpr ⟨i, rfl⟩)
      · exact Finset.mem_union_right _ (mem_chainSet_iff.mpr ⟨j, rfl⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨i, rfl⟩ := mem_chainSet_iff.mp hx
        exact Or.inl ⟨i, rfl⟩
      · obtain ⟨j, rfl⟩ := mem_chainSet_iff.mp hx
        exact Or.inr ⟨j, rfl⟩
  obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp hdiff
  have hx0mem : x0 ∈ B \ (I ∪ J) := by rw [hx0]; exact Finset.mem_singleton_self x0
  refine ⟨x0, (Finset.mem_sdiff.mp hx0mem).1, ?_, ?_⟩
  · intro hc
    exact (Finset.mem_sdiff.mp hx0mem).2 (hmemiff.mp hc)
  · intro y hyB hyc
    have hys : y ∈ B \ (I ∪ J) := Finset.mem_sdiff.mpr ⟨hyB, fun h => hyc (hmemiff.mpr h)⟩
    rw [hx0] at hys
    exact Finset.mem_singleton.mp hys

end Submission.Obl.SlackTwo__disjoint_sep
