import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Lib.FoolingSlots
set_option linter.unusedVariables false

/-!
# `Submission.SlackTwo.vh_below`

A vertical flag of a chain cell that lies below the cut is separated from a horizontal flag
of a chain cell: some black cell lies in the closed bounding box of the two flags.

The proof is the `vh` block of the edge case `Submission.FoolingSlackOne.rigid_L4_sep`
(o141), specialised to the two cases in which the vertical source is below the cut.  The
only black cells used in the argument are the two sources, which here are chain cells, so
the quadrant rule of the cut applies to both of them.
-/

namespace Submission.Obl.SlackTwo__vh_below

open Imo2025P6
open Submission.Lib.Fooling

variable {n : ℕ}

/-- **Vertical flag below the cut against a horizontal flag.**  If `z` is the vertical flag
of a chain cell `x` below the cut (`u ≤ x.1`, `x.1 + 1 = z.1`, same column) and `z'` is the
horizontal flag of a chain cell `y` (same row as `y`, one column towards the cut), then some
black cell lies in the closed bounding box of `z` and `z'`. -/
lemma vh_below_aux {B : Finset (Point n)} {L D : ℕ}
    {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hI_mem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hIrow : ∀ i j : Fin L, i < j → row i < row j)
    (hIcol : ∀ i j : Fin L, i < j → col i < col j)
    (hJ_mem : ∀ j : Fin D, (row2 j, col2 j) ∈ B)
    (hJrow : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hJcol : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {u v : ℕ}
    (hcutI : ∀ i : Fin L, ((row i).val < u ↔ (col i).val < v))
    (hcutJ : ∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val))
    {x y z z' : Point n}
    (hx : (∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x))
    (hy : (∃ i : Fin L, (row i, col i) = y) ∨ (∃ j : Fin D, (row2 j, col2 j) = y))
    (hxz : x.2 = z.2) (hxu : u ≤ x.1.val) (hxrow : x.1.val + 1 = z.1.val)
    (hyz : y.1 = z'.1)
    (hycol : (y.2.val < v ∧ z'.2.val + 1 = y.2.val) ∨
      (v ≤ y.2.val ∧ y.2.val + 1 = z'.2.val)) :
    ∃ b ∈ B, BetweenBox z z' b := by
  classical
  -- The two chains compare as their indices.
  have Irel : ∀ {i i' : Fin L}, row i < row i' ↔ col i < col i' := by
    intro i i'
    constructor
    · intro h
      exact hIcol i i' (Submission.Lib.FoolingSlots.lt_of_lt_of_monotone hIrow h)
    · intro h
      exact hIrow i i' (Submission.Lib.FoolingSlots.lt_of_lt_of_monotone hIcol h)
  have Jrel : ∀ {j j' : Fin D}, row2 j < row2 j' ↔ col2 j' < col2 j := by
    intro j j'
    constructor
    · intro h
      exact hJcol j j' (Submission.Lib.FoolingSlots.lt_of_lt_of_monotone hJrow h)
    · intro h
      rcases lt_trichotomy j j' with hlt | heq | hgt
      · exact hJrow j j' hlt
      · subst heq
        exact absurd h (lt_irrefl _)
      · exact absurd h (not_lt.mpr (le_of_lt (hJcol j' j hgt)))
  have relII : ∀ {p q : Point n},
      (∃ i : Fin L, (row i, col i) = p) → (∃ i : Fin L, (row i, col i) = q) →
      (p.1.val < q.1.val ↔ p.2.val < q.2.val) := by
    rintro p q ⟨i, rfl⟩ ⟨i', rfl⟩
    exact Irel
  have relJJ : ∀ {p q : Point n},
      (∃ j : Fin D, (row2 j, col2 j) = p) → (∃ j : Fin D, (row2 j, col2 j) = q) →
      (p.1.val < q.1.val ↔ q.2.val < p.2.val) := by
    rintro p q ⟨j, rfl⟩ ⟨j', rfl⟩
    exact Jrel
  -- Membership on a chain gives the quadrant rule of the cut.
  have quadI : ∀ {p : Point n}, (∃ i : Fin L, (row i, col i) = p) →
      (p.1.val < u ↔ p.2.val < v) := by
    rintro p ⟨i, rfl⟩
    exact hcutI i
  have quadJ : ∀ {p : Point n}, (∃ j : Fin D, (row2 j, col2 j) = p) →
      (p.1.val < u ↔ v ≤ p.2.val) := by
    rintro p ⟨j, rfl⟩
    exact hcutJ j
  -- The two sources are black.
  have hxB : x ∈ B := by
    rcases hx with ⟨i, hxi⟩ | ⟨j, hxj⟩
    · rw [← hxi]; exact hI_mem i
    · rw [← hxj]; exact hJ_mem j
  have hyB : y ∈ B := by
    rcases hy with ⟨i, hyi⟩ | ⟨j, hyj⟩
    · rw [← hyi]; exact hI_mem i
    · rw [← hyj]; exact hJ_mem j
  -- `y.1 = z'.1` as an equality of naturals.
  have hyzv : y.1.val = z'.1.val := congrArg Fin.val hyz
  rcases hycol with ⟨hyLt, hz'L⟩ | ⟨hyGe, hz'R⟩
  · -- the horizontal flag points left: `z' = (y.1, y.2 - 1)`
    by_cases hbox : BetweenBox z z' x
    · exact ⟨x, hxB, hbox⟩
    · -- otherwise the source `x` is strictly to the left of the source `y`
      have hr : x.1.val < y.1.val := by
        by_contra h
        push_neg at h
        exact hbox (by
          simp only [BetweenBox]
          exact ⟨le_trans (min_le_right _ _) (by rw [← hyz]; exact h),
                 le_trans (by omega) (le_max_left _ _),
                 by rw [hxz]; exact min_le_left _ _,
                 by rw [hxz]; exact le_max_left _ _⟩)
      -- and then `y` is not below `x` in its column
      have hcolle : y.2.val ≤ x.2.val := by
        by_contra h
        push_neg at h
        rcases hx with hxI | hxJ
        · -- `x` on the increasing chain: `v ≤ x.2`
          have hxv : v ≤ x.2.val :=
            not_lt.mp (((quadI hxI).not).mp (not_lt.mpr hxu))
          omega
        · -- `x` on the decreasing chain: `x.2 < v`
          have hxv : x.2.val < v :=
            not_le.mp (((quadJ hxJ).not).mp (not_lt.mpr hxu))
          rcases hy with hyI | hyJ
          · -- `y` on the increasing chain would lie above the cut
            have hy1u : y.1.val < u := (quadI hyI).mpr hyLt
            omega
          · -- `y` on the decreasing chain would be above `x` in row and below in column
            have hdecr : y.2.val < x.2.val := (relJJ hxJ hyJ).mp hr
            omega
      exact ⟨y, hyB, by
        simp only [BetweenBox]
        exact ⟨le_trans (min_le_right _ _) (le_of_eq hyzv.symm),
               le_trans (le_of_eq hyzv) (le_max_right _ _),
               le_trans (min_le_right _ _) (by omega),
               le_trans (by rw [← hxz]; exact hcolle) (le_max_left _ _)⟩⟩
  · -- the horizontal flag points right: `z' = (y.1, y.2 + 1)`
    by_cases hbox : BetweenBox z z' x
    · exact ⟨x, hxB, hbox⟩
    · have hr : x.1.val < y.1.val := by
        by_contra h
        push_neg at h
        exact hbox (by
          simp only [BetweenBox]
          exact ⟨le_trans (min_le_right _ _) (by rw [← hyz]; exact h),
                 le_trans (by omega) (le_max_left _ _),
                 by rw [hxz]; exact min_le_left _ _,
                 by rw [hxz]; exact le_max_left _ _⟩)
      -- and then `x` is not above `y` in its column
      have hcolge : x.2.val ≤ y.2.val := by
        by_contra h
        push_neg at h
        rcases hx with hxI | hxJ
        · rcases hy with hyI | hyJ
          · -- both on the increasing chain
            have hlt : x.2.val < y.2.val := (relII hxI hyI).mp hr
            omega
          · -- the sources would be on different sides of the cut
            have hy1u : y.1.val < u := (quadJ hyJ).mpr hyGe
            omega
        · -- `x` on the decreasing chain: `x.2 < v ≤ y.2`
          have hxv : x.2.val < v :=
            not_le.mp (((quadJ hxJ).not).mp (not_lt.mpr hxu))
          rcases hy with hyI | hyJ
          · omega
          · omega
      exact ⟨y, hyB, by
        simp only [BetweenBox]
        exact ⟨le_trans (min_le_right _ _) (le_of_eq hyzv.symm),
               le_trans (le_of_eq hyzv) (le_max_right _ _),
               le_trans (min_le_left _ _) (by rw [← hxz]; exact hcolge),
               le_trans (by omega) (le_max_right _ _)⟩⟩

end Submission.Obl.SlackTwo__vh_below

theorem Submission.SlackTwo.vh_below : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D = n - 1 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → ∀ (u v : ℕ), 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → ∀ (x y z z' : Imo2025P6.Point n), ((∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x)) → ((∃ i : Fin L, (row i, col i) = y) ∨ (∃ j : Fin D, (row2 j, col2 j) = y)) → x.2 = z.2 → u ≤ x.1.val → x.1.val + 1 = z.1.val → y.1 = z'.1 → ((y.2.val < v ∧ z'.2.val + 1 = y.2.val) ∨ (v ≤ y.2.val ∧ y.2.val + 1 = z'.2.val)) → z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val := by
  intro n inst h2 B hcard hrowB hcolB L D row col row2 col2
    hI_mem hI_row hI_col hJ_mem hJ_row hJ_col hmaxL hmaxD hLDle hLD hdisj
    u v hu1 hu2 hv1 hv2 hcutI hcutJ x y z z' hx hy hxz hxu hxrow hyz hycol hne
  exact Submission.Obl.SlackTwo__vh_below.vh_below_aux hI_mem hI_row hI_col hJ_mem
    hJ_row hJ_col hcutI hcutJ hx hy hxz hxu hxrow hyz hycol
