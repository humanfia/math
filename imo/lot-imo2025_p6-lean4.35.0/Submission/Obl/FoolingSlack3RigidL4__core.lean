import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingSlots
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlack3RigidL4.core`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlack3RigidL4__core`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlack3RigidL4__core/`
belong to this obligation.
-/

namespace Submission.Obl.FoolingSlack3RigidL4__core

open Imo2025P6

variable {n : ℕ}

/-- The centre cell `(u-1, v-1)` of the cut. -/
def IsCentre (u v : ℕ) (z : Point n) : Prop :=
  z.1.val + 1 = u ∧ z.2.val + 1 = v

/-- `x` is a cell of the increasing chain or of the decreasing chain. -/
def InChain {L D : ℕ} (row : Fin L → Fin n) (col : Fin L → Fin n)
    (row2 : Fin D → Fin n) (col2 : Fin D → Fin n) (x : Point n) : Prop :=
  (∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x)

/-- `z` is the vertical flag of a cell of one of the two chains: the cell of the same column
one row away from it, on the side away from the cut. -/
def IsVFlag {L D : ℕ} (B : Finset (Point n)) (row : Fin L → Fin n) (col : Fin L → Fin n)
    (row2 : Fin D → Fin n) (col2 : Fin D → Fin n) (u : ℕ) (z : Point n) : Prop :=
  ∃ x ∈ B, InChain row col row2 col2 x ∧ x.2 = z.2 ∧
    ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨
      (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))

/-- `z` is the horizontal flag of a cell of one of the two chains: the cell of the same row
one column away from it, on the side away from the cut. -/
def IsHFlag {L D : ℕ} (B : Finset (Point n)) (row : Fin L → Fin n) (col : Fin L → Fin n)
    (row2 : Fin D → Fin n) (col2 : Fin D → Fin n) (v : ℕ) (z : Point n) : Prop :=
  ∃ x ∈ B, InChain row col row2 col2 x ∧ x.1 = z.1 ∧
    ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨
      (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))

end Submission.Obl.FoolingSlack3RigidL4__core

open Imo2025P6
open Submission.Lib.Fooling
open Submission.Lib.FoolingSlots
open Submission.Obl.FoolingSlack3RigidL4__core

theorem Submission.FoolingSlack3RigidL4.core : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D = n - 2 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → (∀ (row' : Fin L → Fin n) (col' : Fin L → Fin n) (row2' : Fin D → Fin n) (col2' : Fin D → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → (∀ i : Fin D, (row2' i, col2' i) ∈ all_black) → (∀ i j : Fin D, i < j → row2' i < row2' j) → (∀ i j : Fin D, i < j → col2' j < col2' i) → (∀ (i : Fin L) (j : Fin D), (row' i, col' i) ≠ (row2' j, col2' j))) → L = 4 → ∀ (u v : ℕ), 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → (∀ r c : Fin n, r.val + 1 = u → c.val + 1 = v → (r, c) ∉ all_black) → (∀ z : Imo2025P6.Point n, (z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x : Imo2025P6.Point n, x ∈ all_black ∧ ((∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x)) ∧ x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∨ (∃ x : Imo2025P6.Point n, x ∈ all_black ∧ ((∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x)) ∧ x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))) → z ∉ all_black) ∧ (∀ z : Imo2025P6.Point n, ∀ z' : Imo2025P6.Point n, (z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x : Imo2025P6.Point n, x ∈ all_black ∧ ((∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x)) ∧ x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∨ (∃ x : Imo2025P6.Point n, x ∈ all_black ∧ ((∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x)) ∧ x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))) → (z'.1.val + 1 = u ∧ z'.2.val + 1 = v) ∨ (∃ x : Imo2025P6.Point n, x ∈ all_black ∧ ((∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x)) ∧ x.2 = z'.2 ∧ ((x.1.val < u ∧ z'.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z'.1.val))) ∨ (∃ x : Imo2025P6.Point n, x ∈ all_black ∧ ((∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x)) ∧ x.1 = z'.1 ∧ ((x.2.val < v ∧ z'.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z'.2.val))) → z ≠ z' → ∃ b : Imo2025P6.Point n, b ∈ all_black ∧ min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) := by
  intro n _ hn B hcard hrow hcol L D row col row2 col2
    hIs hIrow hIcol hJs hJrow hJcol hmaxI hmaxD hLDle hLDeq hdisj hrigid hL4
    u v hu1 hun hv1 hvn hcutI hcutJ hcentre
  classical
  constructor
  · -- Every cell of the star is white.
    intro z hz
    rcases hz with hC | hV | hH
    · exact hcentre z.1 z.2 hC.1 hC.2
    · obtain ⟨x, hx, -, hxcol, hxA | hxB⟩ := hV
      · intro hzB
        have hzx : z = x := by
          refine hcol z hzB x hx ?_
          rw [hxcol]
        have hval := congrArg (fun p : Imo2025P6.Point n => p.1.val) hzx
        omega
      · intro hzB
        have hzx : z = x := by
          refine hcol z hzB x hx ?_
          rw [hxcol]
        have hval := congrArg (fun p : Imo2025P6.Point n => p.1.val) hzx
        omega
    · obtain ⟨x, hx, -, hxrow, hxA | hxB⟩ := hH
      · intro hzB
        have hzx : z = x := by
          refine hrow z hzB x hx ?_
          rw [hxrow]
        have hval := congrArg (fun p : Imo2025P6.Point n => p.2.val) hzx
        omega
      · intro hzB
        have hzx : z = x := by
          refine hrow z hzB x hx ?_
          rw [hxrow]
        have hval := congrArg (fun p : Imo2025P6.Point n => p.2.val) hzx
        omega
  · -- Any two distinct cells of the star have a black cell in their closed box.
    intro z z' hz hz' hne
    -- Chain order: an increasing chain keeps the order, a decreasing chain reverses it.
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
    have quadI : ∀ {p : Imo2025P6.Point n},
        (∃ i : Fin L, (row i, col i) = p) → (p.1.val < u ↔ p.2.val < v) := by
      rintro p ⟨i, rfl⟩
      exact hcutI i
    have quadJ : ∀ {p : Imo2025P6.Point n},
        (∃ j : Fin D, (row2 j, col2 j) = p) → (p.1.val < u ↔ v ≤ p.2.val) := by
      rintro p ⟨j, rfl⟩
      exact hcutJ j
    have relII : ∀ {p q : Imo2025P6.Point n},
        (∃ i : Fin L, (row i, col i) = p) → (∃ i : Fin L, (row i, col i) = q) →
        (p.1.val < q.1.val ↔ p.2.val < q.2.val) := by
      rintro p q ⟨i, rfl⟩ ⟨i', rfl⟩
      exact Irel
    have relJJ : ∀ {p q : Imo2025P6.Point n},
        (∃ j : Fin D, (row2 j, col2 j) = p) → (∃ j : Fin D, (row2 j, col2 j) = q) →
        (p.1.val < q.1.val ↔ q.2.val < p.2.val) := by
      rintro p q ⟨j, rfl⟩ ⟨j', rfl⟩
      exact Jrel
    -- Two vertical flags are separated.
    have vv : ∀ {z z' : Imo2025P6.Point n}, IsVFlag B row col row2 col2 u z →
        IsVFlag B row col row2 col2 u z' → z ≠ z' → ∃ b ∈ B, BetweenBox z z' b := by
      intro z z' hV hV' hne
      simp only [IsVFlag] at hV hV'
      obtain ⟨x, hx, -, hxcol, hxA | hxB⟩ := hV
      · obtain ⟨x', hx', -, hx'col, hx'A | hx'B⟩ := hV'
        · have hrowne : x.1.val ≠ x'.1.val := by
            intro h
            have hxx' : x = x' := hrow x hx x' hx' h
            refine hne (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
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
        · exact ⟨x, hx, by
              simp only [BetweenBox]
              exact ⟨le_trans (min_le_left _ _) (by omega),
                     le_trans (by omega) (le_max_right _ _),
                     by rw [hxcol]; exact min_le_left _ _,
                     by rw [hxcol]; exact le_max_left _ _⟩⟩
      · obtain ⟨x', hx', -, hx'col, hx'A | hx'B⟩ := hV'
        · exact ⟨x', hx', by
              simp only [BetweenBox]
              exact ⟨le_trans (min_le_right _ _) (by omega),
                     le_trans (by omega) (le_max_left _ _),
                     by rw [hx'col]; exact min_le_right _ _,
                     by rw [hx'col]; exact le_max_right _ _⟩⟩
        · have hrowne : x.1.val ≠ x'.1.val := by
            intro h
            have hxx' : x = x' := hrow x hx x' hx' h
            refine hne (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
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
    -- Two horizontal flags are separated.
    have hh : ∀ {z z' : Imo2025P6.Point n}, IsHFlag B row col row2 col2 v z →
        IsHFlag B row col row2 col2 v z' → z ≠ z' → ∃ b ∈ B, BetweenBox z z' b := by
      intro z z' hH hH' hne
      simp only [IsHFlag] at hH hH'
      obtain ⟨x, hx, -, hxrow, hxL | hxR⟩ := hH
      · obtain ⟨x', hx', -, hx'row, hx'L | hx'R⟩ := hH'
        · have hcolne : x.2.val ≠ x'.2.val := by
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
        · exact ⟨x, hx, by
              simp only [BetweenBox]
              exact ⟨by rw [hxrow]; exact min_le_left _ _,
                     by rw [hxrow]; exact le_max_left _ _,
                     le_trans (min_le_left _ _) (by omega),
                     le_trans (by omega) (le_max_right _ _)⟩⟩
      · obtain ⟨x', hx', -, hx'row, hx'L | hx'R⟩ := hH'
        · exact ⟨x', hx', by
              simp only [BetweenBox]
              exact ⟨by rw [hx'row]; exact min_le_right _ _,
                     by rw [hx'row]; exact le_max_right _ _,
                     le_trans (min_le_right _ _) (by omega),
                     le_trans (by omega) (le_max_left _ _)⟩⟩
        · have hcolne : x.2.val ≠ x'.2.val := by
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
    have cv : ∀ {z z' : Imo2025P6.Point n}, IsCentre u v z →
        IsVFlag B row col row2 col2 u z' → ∃ b ∈ B, BetweenBox z z' b := by
      intro z z' hC hV'
      obtain ⟨hzu, hzv⟩ := hC
      simp only [IsVFlag] at hV'
      obtain ⟨x, hx, -, hxcol, hxA | hxB⟩ := hV'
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
    have ch : ∀ {z z' : Imo2025P6.Point n}, IsCentre u v z →
        IsHFlag B row col row2 col2 v z' → ∃ b ∈ B, BetweenBox z z' b := by
      intro z z' hC hH'
      obtain ⟨hzu, hzv⟩ := hC
      simp only [IsHFlag] at hH'
      obtain ⟨x, hx, -, hxrow, hxL | hxR⟩ := hH'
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
    have vh : ∀ {z z' : Imo2025P6.Point n}, IsVFlag B row col row2 col2 u z →
        IsHFlag B row col row2 col2 v z' → ∃ b ∈ B, BetweenBox z z' b := by
      intro z z' hV hH'
      simp only [IsVFlag] at hV
      simp only [IsHFlag] at hH'
      obtain ⟨x, hx, hchainx, hxcol, hxA | hxB⟩ := hV
      · obtain ⟨x', hx', hchainx', hx'row, hx'L | hx'R⟩ := hH'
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
              obtain hxI | hxJ := hchainx
              · obtain hx'I | hx'J := hchainx'
                · exact absurd ((relII hxI hx'I).mpr h) (not_lt.mpr (le_of_lt hr'))
                · have hx'u : x'.1.val < u := lt_trans hr' hxA.1
                  exact absurd ((quadJ hx'J).mp hx'u) (not_le.mpr hx'L.1)
              · obtain hx'I | hx'J := hchainx'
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
              obtain hxI | hxJ := hchainx
              · obtain hx'I | hx'J := hchainx'
                · have hxq : x.2.val < v := (quadI hxI).mp hxA.1
                  omega
                · have hxq : x.2.val < v := (quadI hxI).mp hxA.1
                  omega
              · obtain hx'I | hx'J := hchainx'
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
      · obtain ⟨x', hx', hchainx', hx'row, hx'L | hx'R⟩ := hH'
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
              obtain hxI | hxJ := hchainx
              · obtain hx'I | hx'J := hchainx'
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
              · obtain hx'I | hx'J := hchainx'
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
              obtain hxI | hxJ := hchainx
              · obtain hx'I | hx'J := hchainx'
                · exact absurd ((relII hxI hx'I).mp hr) (not_lt.mpr (le_of_lt h))
                · have hx'u : x'.1.val < u := (quadJ hx'J).mpr hx'R.1
                  have hx1u : x.1.val < u := lt_trans hr hx'u
                  omega
              · have hxq : x.2.val < v := by
                  by_contra hle
                  push_neg at hle
                  exact (not_lt.mpr hxB.1) ((quadJ hxJ).mpr hle)
                obtain hx'I | hx'J := hchainx'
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
