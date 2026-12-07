import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Lib.FoolingSlots
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackOne.rigid_L4_sep`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackOne__rigid_L4_sep`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackOne__rigid_L4_sep/`
belong to this obligation.
-/

namespace Submission.Obl.FoolingSlackOne__rigid_L4_sep

open Imo2025P6

variable {n : ℕ}

/-- The centre cell `(u-1, v-1)` of the cut. -/
def IsCentre (u v : ℕ) (z : Point n) : Prop :=
  z.1.val + 1 = u ∧ z.2.val + 1 = v

/-- `z` is the vertical flag of the black cell `x`: in the column of `x`, one row above it if
`x` is above the cut and one row below it otherwise (so pointing away from the cut). -/
def IsVFlag (B : Finset (Point n)) (u : ℕ) (z : Point n) : Prop :=
  ∃ x ∈ B, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨
    (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))

/-- `z` is the horizontal flag of the black cell `x`: in the row of `x`, one column left of it
if `x` is left of the cut and one column right of it otherwise. -/
def IsHFlag (B : Finset (Point n)) (v : ℕ) (z : Point n) : Prop :=
  ∃ x ∈ B, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨
    (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))

end Submission.Obl.FoolingSlackOne__rigid_L4_sep

open Imo2025P6
open Submission.Lib.Fooling
open Submission.Obl.FoolingSlackOne__rigid_L4_sep

theorem Submission.FoolingSlackOne.rigid_L4_sep : ∀ (n : ℕ), 9 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → (∀ x : Imo2025P6.Point n, x ∈ all_black → ¬ ((∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ x)))) → (L = 4) → ∀ (u v : ℕ), 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → ∀ z : Imo2025P6.Point n, ((z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x ∈ all_black, x.2 = z.2 ∧ (x.1.val < u ∧ z.1.val + 1 = x.1.val ∨ u ≤ x.1.val ∧ x.1.val + 1 = z.1.val)) ∨ (∃ x ∈ all_black, x.1 = z.1 ∧ (x.2.val < v ∧ z.2.val + 1 = x.2.val ∨ v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))) → ∀ z' : Imo2025P6.Point n, ((z'.1.val + 1 = u ∧ z'.2.val + 1 = v) ∨ (∃ x ∈ all_black, x.2 = z'.2 ∧ (x.1.val < u ∧ z'.1.val + 1 = x.1.val ∨ u ≤ x.1.val ∧ x.1.val + 1 = z'.1.val)) ∨ (∃ x ∈ all_black, x.1 = z'.1 ∧ (x.2.val < v ∧ z'.2.val + 1 = x.2.val ∨ v ≤ x.2.val ∧ x.2.val + 1 = z'.2.val))) → z ≠ z' → ∃ b : Imo2025P6.Point n, b ∈ all_black ∧ min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val := by
  intro n hn B hcard hrow hcol L D row col row2 col2 hIs hIrow hIcol hJs hJrow hJcol
    hmaxI hmaxD hLD hcover hess hL4 u v hu1 hun hv1 hvn hcutI hcutJ z hz z' hz' hne
  classical
  show ∃ b ∈ B, BetweenBox z z' b
  -- The two chains compare as their indices: an increasing chain keeps the order of the
  -- columns, a decreasing chain reverses it.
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
  -- Membership on a chain gives the quadrant rule of the cut and the order relation.
  have quadI : ∀ {p : Point n}, (∃ i : Fin L, (row i, col i) = p) → (p.1.val < u ↔ p.2.val < v) := by
    rintro p ⟨i, rfl⟩
    exact hcutI i
  have quadJ : ∀ {p : Point n}, (∃ j : Fin D, (row2 j, col2 j) = p) → (p.1.val < u ↔ v ≤ p.2.val) := by
    rintro p ⟨j, rfl⟩
    exact hcutJ j
  have relII : ∀ {p q : Point n}, (∃ i : Fin L, (row i, col i) = p) →
      (∃ i : Fin L, (row i, col i) = q) → (p.1.val < q.1.val ↔ p.2.val < q.2.val) := by
    rintro p q ⟨i, rfl⟩ ⟨i', rfl⟩
    exact Irel
  have relJJ : ∀ {p q : Point n}, (∃ j : Fin D, (row2 j, col2 j) = p) →
      (∃ j : Fin D, (row2 j, col2 j) = q) → (p.1.val < q.1.val ↔ q.2.val < p.2.val) := by
    rintro p q ⟨j, rfl⟩ ⟨j', rfl⟩
    exact Jrel
  -- Two vertical flags.
  have vv : ∀ {z z' : Point n}, IsVFlag B u z → IsVFlag B u z' → z ≠ z' →
      ∃ b ∈ B, BetweenBox z z' b := by
    intro z z' hV hV' hne
    simp only [IsVFlag] at hV hV'
    obtain ⟨x, hx, hxcol, hxA | hxB⟩ := hV
    · -- x is above the cut
      obtain ⟨x', hx', hx'col, hx'A | hx'B⟩ := hV'
      · -- both sources above the cut
        have hrowne : x.1.val ≠ x'.1.val := by
          intro h
          have hxx' : x = x' := hrow x hx x' hx' h
          refine hne (Prod.ext (Fin.ext ?_) ?_)
          · omega
          · rw [← hxcol, ← hx'col, hxx']
        rcases lt_or_gt_of_ne hrowne with hlt | hgt
        · exact ⟨x, hx, by
            simp only [BetweenBox]
            exact ⟨le_trans (min_le_left _ _) (by omega),
                   le_trans (by omega) (le_max_right _ _),
                   by rw [hxcol]; exact min_le_left _ _,
                   by rw [hxcol]; exact le_max_left _ _⟩⟩
        · exact ⟨x', hx', by
            simp only [BetweenBox]
            exact ⟨le_trans (min_le_right _ _) (by omega),
                   le_trans (by omega) (le_max_left _ _),
                   by rw [hx'col]; exact min_le_right _ _,
                   by rw [hx'col]; exact le_max_right _ _⟩⟩
      · -- x above the cut, x' below it
        exact ⟨x, hx, by
          simp only [BetweenBox]
          exact ⟨le_trans (min_le_left _ _) (by omega),
                 le_trans (by omega) (le_max_right _ _),
                 by rw [hxcol]; exact min_le_left _ _,
                 by rw [hxcol]; exact le_max_left _ _⟩⟩
    · -- x is below the cut
      obtain ⟨x', hx', hx'col, hx'A | hx'B⟩ := hV'
      · -- x below the cut, x' above it
        exact ⟨x', hx', by
          simp only [BetweenBox]
          exact ⟨le_trans (min_le_right _ _) (by omega),
                 le_trans (by omega) (le_max_left _ _),
                 by rw [hx'col]; exact min_le_right _ _,
                 by rw [hx'col]; exact le_max_right _ _⟩⟩
      · -- both sources below the cut
        have hrowne : x.1.val ≠ x'.1.val := by
          intro h
          have hxx' : x = x' := hrow x hx x' hx' h
          refine hne (Prod.ext (Fin.ext ?_) ?_)
          · omega
          · rw [← hxcol, ← hx'col, hxx']
        rcases lt_or_gt_of_ne hrowne with hlt | hgt
        · exact ⟨x', hx', by
            simp only [BetweenBox]
            exact ⟨le_trans (min_le_left _ _) (by omega),
                   le_trans (by omega) (le_max_right _ _),
                   by rw [hx'col]; exact min_le_right _ _,
                   by rw [hx'col]; exact le_max_right _ _⟩⟩
        · exact ⟨x, hx, by
            simp only [BetweenBox]
            exact ⟨le_trans (min_le_right _ _) (by omega),
                   le_trans (by omega) (le_max_left _ _),
                   by rw [hxcol]; exact min_le_left _ _,
                   by rw [hxcol]; exact le_max_left _ _⟩⟩
  -- Two horizontal flags.
  have hh : ∀ {z z' : Point n}, IsHFlag B v z → IsHFlag B v z' → z ≠ z' →
      ∃ b ∈ B, BetweenBox z z' b := by
    intro z z' hH hH' hne
    simp only [IsHFlag] at hH hH'
    obtain ⟨x, hx, hxrow, hxL | hxR⟩ := hH
    · -- x is left of the cut
      obtain ⟨x', hx', hx'row, hx'L | hx'R⟩ := hH'
      · -- both sources left of the cut
        have hcolne : x.2.val ≠ x'.2.val := by
          intro h
          have hxx' : x = x' := hcol x hx x' hx' h
          refine hne (Prod.ext ?_ (Fin.ext ?_))
          · rw [← hxrow, ← hx'row, hxx']
          · omega
        rcases lt_or_gt_of_ne hcolne with hlt | hgt
        · exact ⟨x, hx, by
            simp only [BetweenBox]
            exact ⟨by rw [hxrow]; exact min_le_left _ _,
                   by rw [hxrow]; exact le_max_left _ _,
                   le_trans (min_le_left _ _) (by omega),
                   le_trans (by omega) (le_max_right _ _)⟩⟩
        · exact ⟨x', hx', by
            simp only [BetweenBox]
            exact ⟨by rw [hx'row]; exact min_le_right _ _,
                   by rw [hx'row]; exact le_max_right _ _,
                   le_trans (min_le_right _ _) (by omega),
                   le_trans (by omega) (le_max_left _ _)⟩⟩
      · -- x left of the cut, x' right of it
        exact ⟨x, hx, by
          simp only [BetweenBox]
          exact ⟨by rw [hxrow]; exact min_le_left _ _,
                 by rw [hxrow]; exact le_max_left _ _,
                 le_trans (min_le_left _ _) (by omega),
                 le_trans (by omega) (le_max_right _ _)⟩⟩
    · -- x is right of the cut
      obtain ⟨x', hx', hx'row, hx'L | hx'R⟩ := hH'
      · -- x right of the cut, x' left of it
        exact ⟨x', hx', by
          simp only [BetweenBox]
          exact ⟨by rw [hx'row]; exact min_le_right _ _,
                 by rw [hx'row]; exact le_max_right _ _,
                 le_trans (min_le_right _ _) (by omega),
                 le_trans (by omega) (le_max_left _ _)⟩⟩
      · -- both sources right of the cut
        have hcolne : x.2.val ≠ x'.2.val := by
          intro h
          have hxx' : x = x' := hcol x hx x' hx' h
          refine hne (Prod.ext ?_ (Fin.ext ?_))
          · rw [← hxrow, ← hx'row, hxx']
          · omega
        rcases lt_or_gt_of_ne hcolne with hlt | hgt
        · exact ⟨x', hx', by
            simp only [BetweenBox]
            exact ⟨by rw [hx'row]; exact min_le_right _ _,
                   by rw [hx'row]; exact le_max_right _ _,
                   le_trans (min_le_left _ _) (by omega),
                   le_trans (by omega) (le_max_right _ _)⟩⟩
        · exact ⟨x, hx, by
            simp only [BetweenBox]
            exact ⟨by rw [hxrow]; exact min_le_left _ _,
                   by rw [hxrow]; exact le_max_left _ _,
                   le_trans (min_le_right _ _) (by omega),
                   le_trans (by omega) (le_max_left _ _)⟩⟩
  -- The centre against a vertical flag: the flag's source lies in the box.
  have cv : ∀ {z z' : Point n}, IsCentre u v z → IsVFlag B u z' →
      ∃ b ∈ B, BetweenBox z z' b := by
    intro z z' hC hV'
    simp only [IsCentre] at hC
    simp only [IsVFlag] at hV'
    obtain ⟨hzu, hzv⟩ := hC
    obtain ⟨x, hx, hxcol, hxA | hxB⟩ := hV'
    · exact ⟨x, hx, by
        simp only [BetweenBox]
        exact ⟨le_trans (min_le_right _ _) (by omega),
               le_trans (by omega) (le_max_left _ _),
               by rw [hxcol]; exact min_le_right _ _,
               by rw [hxcol]; exact le_max_right _ _⟩⟩
    · exact ⟨x, hx, by
        simp only [BetweenBox]
        exact ⟨le_trans (min_le_left _ _) (by omega),
               le_trans (by omega) (le_max_right _ _),
               by rw [hxcol]; exact min_le_right _ _,
               by rw [hxcol]; exact le_max_right _ _⟩⟩
  -- The centre against a horizontal flag.
  have ch : ∀ {z z' : Point n}, IsCentre u v z → IsHFlag B v z' →
      ∃ b ∈ B, BetweenBox z z' b := by
    intro z z' hC hH'
    simp only [IsCentre] at hC
    simp only [IsHFlag] at hH'
    obtain ⟨hzu, hzv⟩ := hC
    obtain ⟨x, hx, hxrow, hxA | hxB⟩ := hH'
    · exact ⟨x, hx, by
        simp only [BetweenBox]
        exact ⟨by rw [hxrow]; exact min_le_right _ _,
               by rw [hxrow]; exact le_max_right _ _,
               le_trans (min_le_right _ _) (by omega),
               le_trans (by omega) (le_max_left _ _)⟩⟩
    · exact ⟨x, hx, by
        simp only [BetweenBox]
        exact ⟨by rw [hxrow]; exact min_le_right _ _,
               by rw [hxrow]; exact le_max_right _ _,
               le_trans (min_le_left _ _) (by omega),
               le_trans (by omega) (le_max_right _ _)⟩⟩
  -- A vertical flag against a horizontal flag: one of the two sources lies in the box.
  have vh : ∀ {z z' : Point n}, IsVFlag B u z → IsHFlag B v z' →
      ∃ b ∈ B, BetweenBox z z' b := by
    intro z z' hV hH'
    simp only [IsVFlag] at hV
    simp only [IsHFlag] at hH'
    rcases hV with ⟨x, hx, hxcol, hxA | hxB⟩
    all_goals obtain ⟨x', hx', hx'row, hx'L | hx'R⟩ := hH'
    · -- x above the cut, x' flag pointing left
      by_cases hbox : BetweenBox z z' x
      · exact ⟨x, hx, hbox⟩
      · have hr' : x'.1.val < x.1.val := by
          by_contra h
          push_neg at h
          exact hbox (by
            simp only [BetweenBox]
            exact ⟨le_trans (min_le_left _ _) (by omega),
                   le_trans (by omega) (le_max_right _ _),
                   by rw [hxcol]; exact min_le_left _ _,
                   by rw [hxcol]; exact le_max_left _ _⟩)
        have hcolle : x'.2.val ≤ x.2.val := by
          by_contra h
          push_neg at h
          obtain hxI | hxJ := hcover x hx
          · obtain hx'I | hx'J := hcover x' hx'
            · exact absurd ((relII hxI hx'I).mpr h) (not_lt.mpr (le_of_lt hr'))
            · have hx'u : x'.1.val < u := lt_trans hr' hxA.1
              exact absurd ((quadJ hx'J).mp hx'u) (not_le.mpr hx'L.1)
          · obtain hx'I | hx'J := hcover x' hx'
            · have hxq : v ≤ x.2.val := (quadJ hxJ).mp hxA.1
              omega
            · have hxq : v ≤ x.2.val := (quadJ hxJ).mp hxA.1
              omega
        have hcolle' : x'.2.val ≤ z.2.val := by rw [← hxcol]; exact hcolle
        exact ⟨x', hx', by
          simp only [BetweenBox]
          exact ⟨by rw [hx'row]; exact min_le_right _ _,
                 by rw [hx'row]; exact le_max_right _ _,
                 le_trans (min_le_right _ _) (by omega),
                 le_trans hcolle' (le_max_left _ _)⟩⟩
    · -- x above the cut, x' flag pointing right
      by_cases hbox : BetweenBox z z' x
      · exact ⟨x, hx, hbox⟩
      · have hr' : x'.1.val < x.1.val := by
          by_contra h
          push_neg at h
          exact hbox (by
            simp only [BetweenBox]
            exact ⟨le_trans (min_le_left _ _) (by omega),
                   le_trans (by omega) (le_max_right _ _),
                   by rw [hxcol]; exact min_le_left _ _,
                   by rw [hxcol]; exact le_max_left _ _⟩)
        have hcolge : x.2.val ≤ x'.2.val := by
          by_contra h
          push_neg at h
          obtain hxI | hxJ := hcover x hx
          · obtain hx'I | hx'J := hcover x' hx'
            · have hxq : x.2.val < v := (quadI hxI).mp hxA.1
              omega
            · have hxq : x.2.val < v := (quadI hxI).mp hxA.1
              omega
          · obtain hx'I | hx'J := hcover x' hx'
            · have hx'u : x'.1.val < u := lt_trans hr' hxA.1
              have hx'v : x'.2.val < v := (quadI hx'I).mp hx'u
              omega
            · exact absurd ((relJJ hxJ hx'J).mpr h) (not_lt.mpr (le_of_lt hr'))
        have hcolge' : z.2.val ≤ x'.2.val := by rw [← hxcol]; exact hcolge
        exact ⟨x', hx', by
          simp only [BetweenBox]
          exact ⟨by rw [hx'row]; exact min_le_right _ _,
                 by rw [hx'row]; exact le_max_right _ _,
                 le_trans (min_le_left _ _) hcolge',
                 le_trans (by omega) (le_max_right _ _)⟩⟩
    · -- x below the cut, x' flag pointing left
      by_cases hbox : BetweenBox z z' x
      · exact ⟨x, hx, hbox⟩
      · have hr : x.1.val < x'.1.val := by
          by_contra h
          push_neg at h
          exact hbox (by
            simp only [BetweenBox]
            exact ⟨le_trans (min_le_right _ _) (by omega),
                   le_trans (by omega) (le_max_left _ _),
                   by rw [hxcol]; exact min_le_left _ _,
                   by rw [hxcol]; exact le_max_left _ _⟩)
        have hcolle : x'.2.val ≤ x.2.val := by
          by_contra h
          push_neg at h
          obtain hxI | hxJ := hcover x hx
          · obtain hx'I | hx'J := hcover x' hx'
            · have hxq : v ≤ x.2.val := by
                by_contra hlt
                push_neg at hlt
                exact (not_lt.mpr hxB.1) ((quadI hxI).mpr hlt)
              omega
            · have hxq : v ≤ x.2.val := by
                by_contra hlt
                push_neg at hlt
                exact (not_lt.mpr hxB.1) ((quadI hxI).mpr hlt)
              omega
          · obtain hx'I | hx'J := hcover x' hx'
            · have hx'u : x'.1.val < u := (quadI hx'I).mpr hx'L.1
              have hu' : u ≤ x'.1.val := le_trans hxB.1 (le_of_lt hr)
              omega
            · exact absurd ((relJJ hxJ hx'J).mp hr) (not_lt.mpr (le_of_lt h))
        have hcolle' : x'.2.val ≤ z.2.val := by rw [← hxcol]; exact hcolle
        exact ⟨x', hx', by
          simp only [BetweenBox]
          exact ⟨by rw [hx'row]; exact min_le_right _ _,
                 by rw [hx'row]; exact le_max_right _ _,
                 le_trans (min_le_right _ _) (by omega),
                 le_trans hcolle' (le_max_left _ _)⟩⟩
    · -- x below the cut, x' flag pointing right
      by_cases hbox : BetweenBox z z' x
      · exact ⟨x, hx, hbox⟩
      · have hr : x.1.val < x'.1.val := by
          by_contra h
          push_neg at h
          exact hbox (by
            simp only [BetweenBox]
            exact ⟨le_trans (min_le_right _ _) (by omega),
                   le_trans (by omega) (le_max_left _ _),
                   by rw [hxcol]; exact min_le_left _ _,
                   by rw [hxcol]; exact le_max_left _ _⟩)
        have hcolge : x.2.val ≤ x'.2.val := by
          by_contra h
          push_neg at h
          obtain hxI | hxJ := hcover x hx
          · obtain hx'I | hx'J := hcover x' hx'
            · exact absurd ((relII hxI hx'I).mp hr) (not_lt.mpr (le_of_lt h))
            · have hx'u : x'.1.val < u := (quadJ hx'J).mpr hx'R.1
              have hx1u : x.1.val < u := lt_trans hr hx'u
              omega
          · have hxq : x.2.val < v := by
              by_contra hle
              push_neg at hle
              exact (not_lt.mpr hxB.1) ((quadJ hxJ).mpr hle)
            obtain hx'I | hx'J := hcover x' hx'
            · omega
            · omega
        have hcolge' : z.2.val ≤ x'.2.val := by rw [← hxcol]; exact hcolge
        exact ⟨x', hx', by
          simp only [BetweenBox]
          exact ⟨by rw [hx'row]; exact min_le_right _ _,
                 by rw [hx'row]; exact le_max_right _ _,
                 le_trans (min_le_left _ _) hcolge',
                 le_trans (by omega) (le_max_right _ _)⟩⟩
  rcases hz with hC | hV | hH
  · rcases hz' with hC' | hV' | hH'
    · exfalso
      obtain ⟨h1, h2⟩ := hC
      obtain ⟨h1', h2'⟩ := hC'
      exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · exact cv hC hV'
    · exact ch hC hH'
  · rcases hz' with hC' | hV' | hH'
    · obtain ⟨b, hb, hbox⟩ := cv hC' hV
      exact ⟨b, hb, betweenBox_comm hbox⟩
    · exact vv hV hV' hne
    · exact vh hV hH'
  · rcases hz' with hC' | hV' | hH'
    · obtain ⟨b, hb, hbox⟩ := ch hC' hH
      exact ⟨b, hb, betweenBox_comm hbox⟩
    · obtain ⟨b, hb, hbox⟩ := vh hV' hH
      exact ⟨b, hb, betweenBox_comm hbox⟩
    · exact hh hH hH' hne
