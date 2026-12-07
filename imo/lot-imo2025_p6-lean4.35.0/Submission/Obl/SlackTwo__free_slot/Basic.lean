import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Lib.FoolingSlots

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

/-!
# Geometry of the free slot

Auxiliary lemmas for `Submission.SlackTwo.free_slot`.

Setting: `B` is a set of black cells with no two in a row and no two in a column, `row, col`
is an increasing chain of black cells, `row2, col2` a decreasing one, and
`(u, v)` is a cut.  The *vertical flag* `V(x)` of a black cell `x` is its neighbour one row
away from the cut (above if `x` is above the cut, below otherwise); the *horizontal flag*
`H(x)` is its neighbour one column away from the cut (left if `x` is left of the cut, right
otherwise).

The lemmas here show how a flag of one cell is separated from another flag or from the
centre cell `(u-1, v-1)`: in almost every case one of the two source cells lies in the closed
bounding box.  The only case that needs the special structure of a free cell whose other
flag is a chain slot is the mixed vertical/horizontal pair, handled by `mixed_vh` and
`mixed_hv`.
-/

namespace Submission.Obl.SlackTwo__free_slot

open Imo2025P6
open Submission.Lib.Fooling (BetweenBox betweenBox_comm)
open Submission.Lib.FoolingSlots (sep_of_source_between sep_of_row_between lt_of_lt_of_monotone)

variable {n : ℕ}

/-- A black cell `b` in the column of `z`, with its row between the rows of `z` and `z'`
(with `z` above), lies in the box of `z` and `z'`. -/
lemma sepV1 {B : Finset (Point n)} {b z z' : Point n} (hb : b ∈ B) (hcol : b.2 = z.2)
    (h1 : z.1.val ≤ b.1.val) (h2 : b.1.val ≤ z'.1.val) :
    ∃ b' ∈ B, BetweenBox z z' b' :=
  sep_of_source_between hb hcol (Or.inl ⟨h1, h2⟩)

/-- A black cell `b` in the column of `z`, with its row between the rows of `z` and `z'`
(with `z'` above), lies in the box of `z` and `z'`. -/
lemma sepV2 {B : Finset (Point n)} {b z z' : Point n} (hb : b ∈ B) (hcol : b.2 = z.2)
    (h1 : z'.1.val ≤ b.1.val) (h2 : b.1.val ≤ z.1.val) :
    ∃ b' ∈ B, BetweenBox z z' b' :=
  sep_of_source_between hb hcol (Or.inr ⟨h1, h2⟩)

/-- A black cell `b` in the row of `z`, with its column between the columns of `z` and `z'`
(with `z` to the left), lies in the box of `z` and `z'`. -/
lemma sepH1 {B : Finset (Point n)} {b z z' : Point n} (hb : b ∈ B) (hrow : b.1 = z.1)
    (h1 : z.2.val ≤ b.2.val) (h2 : b.2.val ≤ z'.2.val) :
    ∃ b' ∈ B, BetweenBox z z' b' :=
  sep_of_row_between hb hrow (Or.inl ⟨h1, h2⟩)

/-- A black cell `b` in the row of `z`, with its column between the columns of `z` and `z'`
(with `z'` to the left), lies in the box of `z` and `z'`. -/
lemma sepH2 {B : Finset (Point n)} {b z z' : Point n} (hb : b ∈ B) (hrow : b.1 = z.1)
    (h1 : z'.2.val ≤ b.2.val) (h2 : b.2.val ≤ z.2.val) :
    ∃ b' ∈ B, BetweenBox z z' b' :=
  sep_of_row_between hb hrow (Or.inr ⟨h1, h2⟩)

/-! ## The two kinds of flag -/

/-- `z` is the vertical flag of the black cell `x` at the cut `u`: in the column of `x`, one
row above it if `x` is above the cut and one row below it otherwise. -/
def VOf (u : ℕ) (x z : Point n) : Prop :=
  x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨
    (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))

/-- `z` is the horizontal flag of the black cell `x` at the cut `v`: in the row of `x`, one
column left of it if `x` is left of the cut and one column right of it otherwise. -/
def HOf (v : ℕ) (x z : Point n) : Prop :=
  x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨
    (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))

/-- `p` is a cell of one of the two chains. -/
def ChainCell {L D : ℕ} (row : Fin L → Fin n) (col : Fin L → Fin n)
    (row2 : Fin D → Fin n) (col2 : Fin D → Fin n) (p : Point n) : Prop :=
  (∃ i : Fin L, (row i, col i) = p) ∨ (∃ j : Fin D, (row2 j, col2 j) = p)

lemma vof_unique {u : ℕ} {x z z' : Point n} (h : VOf u x z) (h' : VOf u x z') : z = z' := by
  obtain ⟨hc, hd⟩ := h
  obtain ⟨hc', hd'⟩ := h'
  have hzr : z.1 = z'.1 := by
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hd' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Fin.ext (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact Fin.ext (by omega)
  have hzc : z.2 = z'.2 := by rw [← hc, ← hc']
  exact Prod.ext hzr hzc

lemma hof_unique {v : ℕ} {x z z' : Point n} (h : HOf v x z) (h' : HOf v x z') : z = z' := by
  obtain ⟨hc, hd⟩ := h
  obtain ⟨hc', hd'⟩ := h'
  have hzc : z.2 = z'.2 := by
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hd' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Fin.ext (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact Fin.ext (by omega)
  have hzr : z.1 = z'.1 := by rw [← hc, ← hc']
  exact Prod.ext hzr hzc

/-! ## When a cell is not in the box of two others

These are the contrapositives of the trivial membership criteria; they extract the one
inequality that fails when the cell is an endpoint in the other coordinate. -/

/-- If `b` shares its column with the first cell of the pair and sits one row above it, then
`b` outside the box means the second cell is not below `b`. -/
lemma not_box_col_left {b z z' : Point n} (hbc : b.2 = z.2)
    (hz : z.1.val + 1 = b.1.val) (h : ¬ BetweenBox z z' b) : z'.1.val < b.1.val := by
  by_contra hcon
  push_neg at hcon
  refine h ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (min_le_left _ _) (by omega)
  · exact le_trans hcon (le_max_right _ _)
  · rw [hbc]; exact min_le_left _ _
  · rw [hbc]; exact le_max_left _ _

/-- If `b` shares its column with the first cell of the pair and sits one row below it, then
`b` outside the box means the second cell is not above `b`. -/
lemma not_box_col_right {b z z' : Point n} (hbc : b.2 = z.2)
    (hz : b.1.val + 1 = z.1.val) (h : ¬ BetweenBox z z' b) : b.1.val < z'.1.val := by
  by_contra hcon
  push_neg at hcon
  refine h ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (min_le_right _ _) (by omega)
  · exact le_trans (by omega : b.1.val ≤ z.1.val) (le_max_left _ _)
  · rw [hbc]; exact min_le_left _ _
  · rw [hbc]; exact le_max_left _ _

/-- If `b` shares its row with the first cell of the pair and sits one column left of it,
then `b` outside the box means the second cell is not to the right of `b`. -/
lemma not_box_row_left {b z z' : Point n} (hbr : b.1 = z.1)
    (hz : z.2.val + 1 = b.2.val) (h : ¬ BetweenBox z z' b) : z'.2.val < b.2.val := by
  by_contra hcon
  push_neg at hcon
  refine h ⟨?_, ?_, ?_, ?_⟩
  · rw [hbr]; exact min_le_left _ _
  · rw [hbr]; exact le_max_left _ _
  · exact le_trans (min_le_left _ _) (by omega)
  · exact le_trans hcon (le_max_right _ _)

/-- If `b` shares its row with the first cell of the pair and sits one column right of it,
then `b` outside the box means the second cell is not to the left of `b`. -/
lemma not_box_row_right {b z z' : Point n} (hbr : b.1 = z.1)
    (hz : b.2.val + 1 = z.2.val) (h : ¬ BetweenBox z z' b) : b.2.val < z'.2.val := by
  by_contra hcon
  push_neg at hcon
  refine h ⟨?_, ?_, ?_, ?_⟩
  · rw [hbr]; exact min_le_left _ _
  · rw [hbr]; exact le_max_left _ _
  · exact le_trans (min_le_right _ _) (by omega)
  · exact le_trans (by omega : b.2.val ≤ z.2.val) (le_max_left _ _)

/-- If `y` shares its row with the second cell of the pair and is one row above it, then `y`
outside the box means the first cell is not below `y`. -/
lemma not_box2_row_left {y z z' : Point n} (hy : y.1 = z'.1)
    (hz : z'.2.val + 1 = y.2.val) (h : ¬ BetweenBox z z' y) : z.2.val < y.2.val := by
  by_contra hcon
  push_neg at hcon
  refine h ⟨?_, ?_, ?_, ?_⟩
  · rw [hy]; exact min_le_right _ _
  · rw [hy]; exact le_max_right _ _
  · exact le_trans (min_le_right _ _) (by omega)
  · exact le_trans hcon (le_max_left _ _)

/-- If `y` shares its row with the second cell of the pair and is one row below it, then `y`
outside the box means the first cell is not above `y`. -/
lemma not_box2_row_right {y z z' : Point n} (hy : y.1 = z'.1)
    (hz : y.2.val + 1 = z'.2.val) (h : ¬ BetweenBox z z' y) : y.2.val < z.2.val := by
  by_contra hcon
  push_neg at hcon
  refine h ⟨?_, ?_, ?_, ?_⟩
  · rw [hy]; exact min_le_right _ _
  · rw [hy]; exact le_max_right _ _
  · exact le_trans (min_le_left _ _) hcon
  · exact le_trans (by omega : y.2.val ≤ z'.2.val) (le_max_right _ _)

/-- If `y` shares its column with the second cell of the pair and is one row above it, then
`y` outside the box means the first cell is not below `y`. -/
lemma not_box2_col_left {y z z' : Point n} (hy : y.2 = z'.2)
    (hz : z'.1.val + 1 = y.1.val) (h : ¬ BetweenBox z z' y) : z.1.val < y.1.val := by
  by_contra hcon
  push_neg at hcon
  refine h ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (min_le_right _ _) (by omega)
  · exact le_trans hcon (le_max_left _ _)
  · rw [hy]; exact min_le_right _ _
  · rw [hy]; exact le_max_right _ _

/-- If `y` shares its column with the second cell of the pair and is one row below it, then
`y` outside the box means the first cell is not above `y`. -/
lemma not_box2_col_right {y z z' : Point n} (hy : y.2 = z'.2)
    (hz : y.1.val + 1 = z'.1.val) (h : ¬ BetweenBox z z' y) : y.1.val < z.1.val := by
  by_contra hcon
  push_neg at hcon
  refine h ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (min_le_left _ _) hcon
  · exact le_trans (by omega : y.1.val ≤ z'.1.val) (le_max_right _ _)
  · rw [hy]; exact min_le_right _ _
  · rw [hy]; exact le_max_right _ _

/-! ## Pairs not involving a free source -/

/-- Two vertical flags of black cells are separated: one of the two sources lies in the
box. -/
lemma vflag_sep {B : Finset (Point n)} {u : ℕ} {x x' z z' : Point n}
    (hinj : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hx : x ∈ B) (hx' : x' ∈ B) (hz : VOf u x z) (hz' : VOf u x' z') (hne : z ≠ z') :
    ∃ b ∈ B, BetweenBox z z' b := by
  obtain ⟨hzc, hzd⟩ := hz
  obtain ⟨hz'c, hz'd⟩ := hz'
  rcases hzd with ⟨hxA, hx1⟩ | ⟨hxB, hx1⟩ <;> rcases hz'd with ⟨hx'A, hx'1⟩ | ⟨hx'B, hx'1⟩
  · -- both sources above the cut
    have hrowne : x.1.val ≠ x'.1.val := by
      intro h
      apply hne
      have hxx' : x = x' := hinj x hx x' hx' h
      subst hxx'
      exact vof_unique ⟨hzc, Or.inl ⟨hxA, hx1⟩⟩ ⟨hz'c, Or.inl ⟨hx'A, hx'1⟩⟩
    rcases lt_or_gt_of_ne hrowne with hlt | hgt
    · exact sepV1 hx hzc (by omega) (by omega)
    · obtain ⟨b, hb, hbox⟩ : ∃ b ∈ B, BetweenBox z' z b := sepV1 hx' hz'c (by omega) (by omega)
      exact ⟨b, hb, betweenBox_comm hbox⟩
  · -- first source above, second below
    exact sepV1 hx hzc (by omega) (by omega)
  · -- first source below, second above
    obtain ⟨b, hb, hbox⟩ : ∃ b ∈ B, BetweenBox z' z b := sepV1 hx' hz'c (by omega) (by omega)
    exact ⟨b, hb, betweenBox_comm hbox⟩
  · -- both sources below the cut
    have hrowne : x.1.val ≠ x'.1.val := by
      intro h
      apply hne
      have hxx' : x = x' := hinj x hx x' hx' h
      subst hxx'
      exact vof_unique ⟨hzc, Or.inr ⟨hxB, hx1⟩⟩ ⟨hz'c, Or.inr ⟨hx'B, hx'1⟩⟩
    rcases lt_or_gt_of_ne hrowne with hlt | hgt
    · obtain ⟨b, hb, hbox⟩ : ∃ b ∈ B, BetweenBox z' z b := sepV2 hx' hz'c (by omega) (by omega)
      exact ⟨b, hb, betweenBox_comm hbox⟩
    · exact sepV2 hx hzc (by omega) (by omega)

/-- Two horizontal flags of black cells are separated: one of the two sources lies in the
box. -/
lemma hflag_sep {B : Finset (Point n)} {v : ℕ} {x x' z z' : Point n}
    (hinj : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (hx : x ∈ B) (hx' : x' ∈ B) (hz : HOf v x z) (hz' : HOf v x' z') (hne : z ≠ z') :
    ∃ b ∈ B, BetweenBox z z' b := by
  obtain ⟨hzc, hzd⟩ := hz
  obtain ⟨hz'c, hz'd⟩ := hz'
  rcases hzd with ⟨hxA, hx1⟩ | ⟨hxB, hx1⟩ <;> rcases hz'd with ⟨hx'A, hx'1⟩ | ⟨hx'B, hx'1⟩
  · -- both sources left of the cut
    have hcolne : x.2.val ≠ x'.2.val := by
      intro h
      apply hne
      have hxx' : x = x' := hinj x hx x' hx' h
      subst hxx'
      exact hof_unique ⟨hzc, Or.inl ⟨hxA, hx1⟩⟩ ⟨hz'c, Or.inl ⟨hx'A, hx'1⟩⟩
    rcases lt_or_gt_of_ne hcolne with hlt | hgt
    · exact sepH1 hx hzc (by omega) (by omega)
    · obtain ⟨b, hb, hbox⟩ : ∃ b ∈ B, BetweenBox z' z b := sepH1 hx' hz'c (by omega) (by omega)
      exact ⟨b, hb, betweenBox_comm hbox⟩
  · -- first source left, second right
    exact sepH1 hx hzc (by omega) (by omega)
  · -- first source right, second left
    obtain ⟨b, hb, hbox⟩ : ∃ b ∈ B, BetweenBox z' z b := sepH1 hx' hz'c (by omega) (by omega)
    exact ⟨b, hb, betweenBox_comm hbox⟩
  · -- both sources right of the cut
    have hcolne : x.2.val ≠ x'.2.val := by
      intro h
      apply hne
      have hxx' : x = x' := hinj x hx x' hx' h
      subst hxx'
      exact hof_unique ⟨hzc, Or.inr ⟨hxB, hx1⟩⟩ ⟨hz'c, Or.inr ⟨hx'B, hx'1⟩⟩
    rcases lt_or_gt_of_ne hcolne with hlt | hgt
    · obtain ⟨b, hb, hbox⟩ : ∃ b ∈ B, BetweenBox z' z b := sepH2 hx' hz'c (by omega) (by omega)
      exact ⟨b, hb, betweenBox_comm hbox⟩
    · exact sepH2 hx hzc (by omega) (by omega)

/-- The centre cell against a vertical flag: the source of the flag lies in the box. -/
lemma centre_vflag_sep {B : Finset (Point n)} {u v : ℕ} {c x z : Point n}
    (hc : c.1.val + 1 = u ∧ c.2.val + 1 = v)
    (hx : x ∈ B) (hz : VOf u x z) :
    ∃ b ∈ B, BetweenBox c z b := by
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hzc, hzd⟩ := hz
  rcases hzd with ⟨hxA, hx1⟩ | ⟨hxB, hx1⟩
  · obtain ⟨b, hb, hbox⟩ : ∃ b ∈ B, BetweenBox z c b := sepV1 hx hzc (by omega) (by omega)
    exact ⟨b, hb, betweenBox_comm hbox⟩
  · obtain ⟨b, hb, hbox⟩ : ∃ b ∈ B, BetweenBox z c b := sepV2 hx hzc (by omega) (by omega)
    exact ⟨b, hb, betweenBox_comm hbox⟩

/-- The centre cell against a horizontal flag: the source of the flag lies in the box. -/
lemma centre_hflag_sep {B : Finset (Point n)} {u v : ℕ} {c x z : Point n}
    (hc : c.1.val + 1 = u ∧ c.2.val + 1 = v)
    (hx : x ∈ B) (hz : HOf v x z) :
    ∃ b ∈ B, BetweenBox c z b := by
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hzc, hzd⟩ := hz
  rcases hzd with ⟨hxA, hx1⟩ | ⟨hxB, hx1⟩
  · obtain ⟨b, hb, hbox⟩ : ∃ b ∈ B, BetweenBox z c b := sepH1 hx hzc (by omega) (by omega)
    exact ⟨b, hb, betweenBox_comm hbox⟩
  · obtain ⟨b, hb, hbox⟩ : ∃ b ∈ B, BetweenBox z c b := sepH2 hx hzc (by omega) (by omega)
    exact ⟨b, hb, betweenBox_comm hbox⟩

/-- A vertical and a horizontal flag of the same source are separated: the source lies in
the box. -/
lemma vh_same_source {B : Finset (Point n)} {u v : ℕ} {x z z' : Point n}
    (hx : x ∈ B) (hz : VOf u x z) (hz' : HOf v x z') :
    ∃ b ∈ B, BetweenBox z z' b := by
  obtain ⟨hzc, hzd⟩ := hz
  obtain ⟨hz'c, hz'd⟩ := hz'
  rcases hzd with ⟨hxA, hx1⟩ | ⟨hxB, hx1⟩
  · exact sepV1 hx hzc (by omega) (by omega)
  · exact sepV2 hx hzc (by omega) (by omega)

/-! ## A chain cell in a quadrant belongs to a definite chain -/

section ChainQuad

variable {L D : ℕ} {row : Fin L → Fin n} {col : Fin L → Fin n}
  {row2 : Fin D → Fin n} {col2 : Fin D → Fin n} {u v : ℕ}

lemma chain_I_of_NW {p : Point n}
    (hp : ChainCell row col row2 col2 p)
    (hcutJ : ∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val))
    (h1 : p.1.val < u) (h2 : p.2.val < v) :
    ∃ i : Fin L, (row i, col i) = p := by
  rcases hp with h | ⟨j, hj⟩
  · exact h
  · exfalso
    have hr : (row2 j).val = p.1.val := congrArg (fun q : Point n => q.1.val) hj
    have hc : (col2 j).val = p.2.val := congrArg (fun q : Point n => q.2.val) hj
    have h1' : (row2 j).val < u := by omega
    have h2' : (col2 j).val < v := by omega
    have := (hcutJ j).mp h1'
    omega

lemma chain_I_of_SE {p : Point n}
    (hp : ChainCell row col row2 col2 p)
    (hcutJ : ∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val))
    (h1 : u ≤ p.1.val) (h2 : v ≤ p.2.val) :
    ∃ i : Fin L, (row i, col i) = p := by
  rcases hp with h | ⟨j, hj⟩
  · exact h
  · exfalso
    have hr : (row2 j).val = p.1.val := congrArg (fun q : Point n => q.1.val) hj
    have hc : (col2 j).val = p.2.val := congrArg (fun q : Point n => q.2.val) hj
    have h1' : u ≤ (row2 j).val := by omega
    have h2' : v ≤ (col2 j).val := by omega
    have := (hcutJ j).mpr h2'
    omega

lemma chain_J_of_NE {p : Point n}
    (hp : ChainCell row col row2 col2 p)
    (hcutI : ∀ i : Fin L, ((row i).val < u ↔ (col i).val < v))
    (h1 : p.1.val < u) (h2 : v ≤ p.2.val) :
    ∃ j : Fin D, (row2 j, col2 j) = p := by
  rcases hp with ⟨i, hi⟩ | h
  · exfalso
    have hr : (row i).val = p.1.val := congrArg (fun q : Point n => q.1.val) hi
    have hc : (col i).val = p.2.val := congrArg (fun q : Point n => q.2.val) hi
    have h1' : (row i).val < u := by omega
    have h2' : (col i).val < v := (hcutI i).mp h1'
    omega
  · exact h

lemma chain_J_of_SW {p : Point n}
    (hp : ChainCell row col row2 col2 p)
    (hcutI : ∀ i : Fin L, ((row i).val < u ↔ (col i).val < v))
    (h1 : u ≤ p.1.val) (h2 : p.2.val < v) :
    ∃ j : Fin D, (row2 j, col2 j) = p := by
  rcases hp with ⟨i, hi⟩ | h
  · exfalso
    have hr : (row i).val = p.1.val := congrArg (fun q : Point n => q.1.val) hi
    have hc : (col i).val = p.2.val := congrArg (fun q : Point n => q.2.val) hi
    have h1' : u ≤ (row i).val := by omega
    have h2' : (col i).val < v := by omega
    have := (hcutI i).mpr h2'
    omega
  · exact h

/-- Two chain cells northwest of the cut are ordered the same way in rows and columns. -/
lemma chain_NW_lt {p q : Point n}
    (hp : ChainCell row col row2 col2 p) (hq : ChainCell row col row2 col2 q)
    (hcutI : ∀ i : Fin L, ((row i).val < u ↔ (col i).val < v))
    (hcutJ : ∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val))
    (hIrow : ∀ i j : Fin L, i < j → row i < row j)
    (hIcol : ∀ i j : Fin L, i < j → col i < col j)
    (hp1 : p.1.val < u) (hp2 : p.2.val < v) (hq1 : q.1.val < u) (hq2 : q.2.val < v)
    (h : p.1.val < q.1.val) : p.2.val < q.2.val := by
  obtain ⟨i, rfl⟩ := chain_I_of_NW hp hcutJ hp1 hp2
  obtain ⟨i', rfl⟩ := chain_I_of_NW hq hcutJ hq1 hq2
  exact hIcol i i' (lt_of_lt_of_monotone hIrow h)

/-- Two chain cells southeast of the cut are ordered the same way in rows and columns. -/
lemma chain_SE_lt {p q : Point n}
    (hp : ChainCell row col row2 col2 p) (hq : ChainCell row col row2 col2 q)
    (hcutI : ∀ i : Fin L, ((row i).val < u ↔ (col i).val < v))
    (hcutJ : ∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val))
    (hIrow : ∀ i j : Fin L, i < j → row i < row j)
    (hIcol : ∀ i j : Fin L, i < j → col i < col j)
    (hp1 : u ≤ p.1.val) (hp2 : v ≤ p.2.val) (hq1 : u ≤ q.1.val) (hq2 : v ≤ q.2.val)
    (h : p.1.val < q.1.val) : p.2.val < q.2.val := by
  obtain ⟨i, rfl⟩ := chain_I_of_SE hp hcutJ hp1 hp2
  obtain ⟨i', rfl⟩ := chain_I_of_SE hq hcutJ hq1 hq2
  exact hIcol i i' (lt_of_lt_of_monotone hIrow h)

/-- Two chain cells northeast of the cut are ordered oppositely in rows and columns. -/
lemma chain_NE_lt {p q : Point n}
    (hp : ChainCell row col row2 col2 p) (hq : ChainCell row col row2 col2 q)
    (hcutI : ∀ i : Fin L, ((row i).val < u ↔ (col i).val < v))
    (hcutJ : ∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val))
    (hJrow : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hJcol : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hp1 : p.1.val < u) (hp2 : v ≤ p.2.val) (hq1 : q.1.val < u) (hq2 : v ≤ q.2.val)
    (h : p.1.val < q.1.val) : q.2.val < p.2.val := by
  obtain ⟨j, rfl⟩ := chain_J_of_NE hp hcutI hp1 hp2
  obtain ⟨j', rfl⟩ := chain_J_of_NE hq hcutI hq1 hq2
  exact hJcol j j' (lt_of_lt_of_monotone hJrow h)

/-- Two chain cells southwest of the cut are ordered oppositely in rows and columns. -/
lemma chain_SW_lt {p q : Point n}
    (hp : ChainCell row col row2 col2 p) (hq : ChainCell row col row2 col2 q)
    (hcutI : ∀ i : Fin L, ((row i).val < u ↔ (col i).val < v))
    (hcutJ : ∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val))
    (hJrow : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hJcol : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hp1 : u ≤ p.1.val) (hp2 : p.2.val < v) (hq1 : u ≤ q.1.val) (hq2 : q.2.val < v)
    (h : p.1.val < q.1.val) : q.2.val < p.2.val := by
  obtain ⟨j, rfl⟩ := chain_J_of_SW hp hcutI hp1 hp2
  obtain ⟨j', rfl⟩ := chain_J_of_SW hq hcutI hq1 hq2
  exact hJcol j j' (lt_of_lt_of_monotone hJrow h)

/-! ## A vertical flag against a horizontal flag with a free source

The one pair that the source-in-box argument does not settle: the vertical flag of a free
cell against the horizontal flag of a chain cell.  The free cell has a second flag which is
a slot of a chain cell; that chain witness and the chain of the horizontal source are in the
same quadrant, and the monotonicity of the chain contradicts the failure of both sources to
lie in the box. -/

/-- **Mixed pair, vertical free source.**  If `z` is the vertical flag of `x0`, `z'` the
horizontal flag of the chain cell `y`, and the horizontal flag of `x0` is the vertical flag
of the chain cell `y0`, then `z` and `z'` are separated. -/
lemma mixed_vh {B : Finset (Point n)} {L D : ℕ} {row : Fin L → Fin n}
    {col : Fin L → Fin n} {row2 : Fin D → Fin n} {col2 : Fin D → Fin n} {u v : ℕ}
    {x0 y w y0 z z' : Point n}
    (hcutI : ∀ i : Fin L, ((row i).val < u ↔ (col i).val < v))
    (hcutJ : ∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val))
    (hIrow : ∀ i j : Fin L, i < j → row i < row j)
    (hIcol : ∀ i j : Fin L, i < j → col i < col j)
    (hJrow : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hJcol : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hx0 : x0 ∈ B) (hy : y ∈ B)
    (hychain : ChainCell row col row2 col2 y)
    (hy0chain : ChainCell row col row2 col2 y0)
    (hzV : VOf u x0 z) (hz'H : HOf v y z')
    (hwH : HOf v x0 w) (hwV : VOf u y0 w) :
    ∃ b ∈ B, BetweenBox z z' b := by
  classical
  obtain ⟨hzc, hzd⟩ := hzV
  obtain ⟨hz'c, hz'd⟩ := hz'H
  obtain ⟨hwc, hwd⟩ := hwH
  obtain ⟨hwyc, hwyd⟩ := hwV
  have hwcv : x0.1.val = w.1.val := congrArg Fin.val hwc
  have hwycv : y0.2.val = w.2.val := congrArg Fin.val hwyc
  by_cases h1 : BetweenBox z z' x0
  · exact ⟨x0, hx0, h1⟩
  by_cases h2 : BetweenBox z z' y
  · exact ⟨y, hy, h2⟩
  exfalso
  rcases hzd with ⟨hxA, hx1⟩ | ⟨hxB, hx1⟩ <;> rcases hz'd with ⟨hyL, hy1⟩ | ⟨hyR, hy1⟩
  · -- `x0` above the cut, `y` left of it
    have hp : y.1.val < x0.1.val := by
      have := not_box_col_left hzc hx1 h1; omega
    have hq : x0.2.val < y.2.val := by
      have := not_box2_row_left hz'c hy1 h2; omega
    have hw2 : w.2.val + 1 = x0.2.val := by
      rcases hwd with ⟨-, h⟩ | ⟨h, h'⟩
      · exact h
      · omega
    have hy0up : y0.1.val < u ∧ w.1.val + 1 = y0.1.val := by
      rcases hwyd with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨h, h'⟩
      · omega
    have hyltu : y.1.val < u := by omega
    have hy0ltv : y0.2.val < v := by omega
    have hord : y.1.val < y0.1.val := by omega
    have hfin := chain_NW_lt hychain hy0chain hcutI hcutJ hIrow hIcol
      hyltu hyL hy0up.1 hy0ltv hord
    omega
  · -- `x0` above the cut, `y` right of it
    have hp : y.1.val < x0.1.val := by
      have := not_box_col_left hzc hx1 h1; omega
    have hq : y.2.val < x0.2.val := by
      have := not_box2_row_right hz'c hy1 h2; omega
    have hw2 : x0.2.val + 1 = w.2.val := by
      rcases hwd with ⟨h, h'⟩ | ⟨h, h'⟩
      · omega
      · exact h'
    have hy0up : y0.1.val < u ∧ w.1.val + 1 = y0.1.val := by
      rcases hwyd with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨h, h'⟩
      · omega
    have hyltu : y.1.val < u := by omega
    have hy0ge : v ≤ y0.2.val := by omega
    have hord : y.1.val < y0.1.val := by omega
    have hfin := chain_NE_lt hychain hy0chain hcutI hcutJ hJrow hJcol
      hyltu hyR hy0up.1 hy0ge hord
    omega
  · -- `x0` below the cut, `y` left of it
    have hp : x0.1.val < y.1.val := by
      have := not_box_col_right hzc hx1 h1; omega
    have hq : x0.2.val < y.2.val := by
      have := not_box2_row_left hz'c hy1 h2; omega
    have hw2 : w.2.val + 1 = x0.2.val := by
      rcases hwd with ⟨-, h⟩ | ⟨h, h'⟩
      · exact h
      · omega
    have hy0down : u ≤ y0.1.val ∧ y0.1.val + 1 = w.1.val := by
      rcases hwyd with ⟨h, h'⟩ | ⟨h, h'⟩
      · omega
      · exact ⟨h, h'⟩
    have hy0ltv : y0.2.val < v := by omega
    have hylow : u ≤ y.1.val := by omega
    have hord : y0.1.val < y.1.val := by omega
    have hfin := chain_SW_lt hy0chain hychain hcutI hcutJ hJrow hJcol
      hy0down.1 hy0ltv hylow hyL hord
    omega
  · -- `x0` below the cut, `y` right of it
    have hp : x0.1.val < y.1.val := by
      have := not_box_col_right hzc hx1 h1; omega
    have hq : y.2.val < x0.2.val := by
      have := not_box2_row_right hz'c hy1 h2; omega
    have hw2 : x0.2.val + 1 = w.2.val := by
      rcases hwd with ⟨h, h'⟩ | ⟨h, h'⟩
      · omega
      · exact h'
    have hy0down : u ≤ y0.1.val ∧ y0.1.val + 1 = w.1.val := by
      rcases hwyd with ⟨h, h'⟩ | ⟨h, h'⟩
      · omega
      · exact ⟨h, h'⟩
    have hy0ge : v ≤ y0.2.val := by omega
    have hylow : u ≤ y.1.val := by omega
    have hord : y0.1.val < y.1.val := by omega
    have hfin := chain_SE_lt hy0chain hychain hcutI hcutJ hIrow hIcol
      hy0down.1 hy0ge hylow hyR hord
    omega

lemma mixed_hv {B : Finset (Point n)} {L D : ℕ} {row : Fin L → Fin n}
    {col : Fin L → Fin n} {row2 : Fin D → Fin n} {col2 : Fin D → Fin n} {u v : ℕ}
    {x0 y w y0 z z' : Point n}
    (hcutI : ∀ i : Fin L, ((row i).val < u ↔ (col i).val < v))
    (hcutJ : ∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val))
    (hIrow : ∀ i j : Fin L, i < j → row i < row j)
    (hIcol : ∀ i j : Fin L, i < j → col i < col j)
    (hJrow : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hJcol : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hx0 : x0 ∈ B) (hy : y ∈ B)
    (hychain : ChainCell row col row2 col2 y)
    (hy0chain : ChainCell row col row2 col2 y0)
    (hzH : HOf v x0 z) (hz'V : VOf u y z')
    (hwV : VOf u x0 w) (hwH : HOf v y0 w) :
    ∃ b ∈ B, BetweenBox z z' b := by
  classical
  obtain ⟨hzc, hzd⟩ := hzH
  obtain ⟨hz'c, hz'd⟩ := hz'V
  obtain ⟨hwc, hwd⟩ := hwV
  obtain ⟨hwyc, hwyd⟩ := hwH
  have hwcv : x0.2.val = w.2.val := congrArg Fin.val hwc
  have hwycv : y0.1.val = w.1.val := congrArg Fin.val hwyc
  by_cases h1 : BetweenBox z z' x0
  · exact ⟨x0, hx0, h1⟩
  by_cases h2 : BetweenBox z z' y
  · exact ⟨y, hy, h2⟩
  exfalso
  rcases hzd with ⟨hxL, hx1⟩ | ⟨hxR, hx1⟩ <;> rcases hz'd with ⟨hyA, hy1⟩ | ⟨hyB, hy1⟩
  · -- `x0` left of the cut, `y` above it
    have hq : y.2.val < x0.2.val := by
      have := not_box_row_left hzc hx1 h1; omega
    have hp : x0.1.val < y.1.val := by
      have := not_box2_col_left hz'c hy1 h2; omega
    have hw1 : w.1.val + 1 = x0.1.val := by
      rcases hwd with ⟨-, h⟩ | ⟨h, h'⟩
      · exact h
      · omega
    have hy0col : y0.2.val = x0.2.val + 1 := by
      rcases hwyd with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
    have hy0ltv : y0.2.val < v := by omega
    have hy0ltu : y0.1.val < u := by omega
    have hord : y0.1.val < y.1.val := by omega
    have hfin := chain_NW_lt hy0chain hychain hcutI hcutJ hIrow hIcol
      hy0ltu hy0ltv hyA (by omega : y.2.val < v) hord
    omega
  · -- `x0` left of the cut, `y` below it
    have hq : y.2.val < x0.2.val := by
      have := not_box_row_left hzc hx1 h1; omega
    have hp : y.1.val < x0.1.val := by
      have := not_box2_col_right hz'c hy1 h2; omega
    have hw1 : x0.1.val + 1 = w.1.val := by
      rcases hwd with ⟨h, h'⟩ | ⟨h, h'⟩
      · omega
      · exact h'
    have hy0col : y0.2.val = x0.2.val + 1 := by
      rcases hwyd with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
    have hy0ltv : y0.2.val < v := by omega
    have hord : y.1.val < y0.1.val := by omega
    have hfin := chain_SW_lt hychain hy0chain hcutI hcutJ hJrow hJcol
      hyB (by omega : y.2.val < v) (by omega : u ≤ y0.1.val) hy0ltv hord
    omega
  · -- `x0` right of the cut, `y` above it
    have hq : x0.2.val < y.2.val := by
      have := not_box_row_right hzc hx1 h1; omega
    have hp : x0.1.val < y.1.val := by
      have := not_box2_col_left hz'c hy1 h2; omega
    have hw1 : w.1.val + 1 = x0.1.val := by
      rcases hwd with ⟨-, h⟩ | ⟨h, h'⟩
      · exact h
      · omega
    have hy0col : y0.2.val + 1 = x0.2.val := by
      rcases hwyd with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
    have hy0ge : v ≤ y0.2.val := by omega
    have hy0ltu : y0.1.val < u := by omega
    have hord : y0.1.val < y.1.val := by omega
    have hfin := chain_NE_lt hy0chain hychain hcutI hcutJ hJrow hJcol
      hy0ltu hy0ge hyA (by omega : v ≤ y.2.val) hord
    omega
  · -- `x0` right of the cut, `y` below it
    have hq : x0.2.val < y.2.val := by
      have := not_box_row_right hzc hx1 h1; omega
    have hp : y.1.val < x0.1.val := by
      have := not_box2_col_right hz'c hy1 h2; omega
    have hw1 : x0.1.val + 1 = w.1.val := by
      rcases hwd with ⟨h, h'⟩ | ⟨h, h'⟩
      · omega
      · exact h'
    have hy0col : y0.2.val + 1 = x0.2.val := by
      rcases hwyd with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
    have hy0ge : v ≤ y0.2.val := by omega
    have hord : y.1.val < y0.1.val := by omega
    have hfin := chain_SE_lt hychain hy0chain hcutI hcutJ hIrow hIcol
      hyB (by omega : v ≤ y.2.val) (by omega : u ≤ y0.1.val) hy0ge hord
    omega

end ChainQuad

end Submission.Obl.SlackTwo__free_slot
