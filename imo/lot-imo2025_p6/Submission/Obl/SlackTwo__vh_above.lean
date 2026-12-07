import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.SlackTwo.vh_above`

A vertical flag of a black cell `x` that sits above the cut, against a horizontal flag of a
black cell `y`; both sources are cells of the two given chains.  The claim is that the two
flags are separated: a black cell lies in their closed bounding box.

The sources are the only black cells used: if `x` itself misses the box then `y` lies in it.
That is the `vh` case of the edge proof, with the chain witnesses supplied by the hypotheses
(instead of a covering hypothesis for every black cell).
-/

namespace Submission.Obl.SlackTwo__vh_above

open Imo2025P6

end Submission.Obl.SlackTwo__vh_above

open Imo2025P6

theorem Submission.SlackTwo.vh_above : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D = n - 1 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → ∀ (u v : ℕ), 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → ∀ (x y z z' : Imo2025P6.Point n), ((∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x)) → ((∃ i : Fin L, (row i, col i) = y) ∨ (∃ j : Fin D, (row2 j, col2 j) = y)) → x.2 = z.2 → x.1.val < u → z.1.val + 1 = x.1.val → y.1 = z'.1 → ((y.2.val < v ∧ z'.2.val + 1 = y.2.val) ∨ (v ≤ y.2.val ∧ y.2.val + 1 = z'.2.val)) → z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val := by
  intro n _ hn B hcard hrow hcol L D row col row2 col2 hIs hIrow hIcol hJs hJrow hJcol
    hmaxI hmaxD hLDle hLDeq hdisj u v hu1 hun hv1 hvn hcutI hcutJ
    x y z z' hx hy hxz hxlt hzrow hyz' hyflag hne
  classical
  -- Order on the increasing chain: row and column both grow with the index, so an inequality
  -- between two rows is the same inequality between the columns.
  have Irel : ∀ {i i' : Fin L}, row i < row i' ↔ col i < col i' := by
    intro i i'
    constructor
    · intro h
      rcases lt_trichotomy i i' with h' | h' | h'
      · exact hIcol i i' h'
      · subst h'
        exact absurd h (lt_irrefl _)
      · exact absurd (hIrow i' i h') (not_lt.mpr (le_of_lt h))
    · intro h
      rcases lt_trichotomy i i' with h' | h' | h'
      · exact hIrow i i' h'
      · subst h'
        exact absurd h (lt_irrefl _)
      · exact absurd (hIcol i' i h') (not_lt.mpr (le_of_lt h))
  -- Order on the decreasing chain: the row grows while the column shrinks.
  have Jrel : ∀ {j j' : Fin D}, row2 j < row2 j' ↔ col2 j' < col2 j := by
    intro j j'
    constructor
    · intro h
      rcases lt_trichotomy j j' with h' | h' | h'
      · exact hJcol j j' h'
      · subst h'
        exact absurd h (lt_irrefl _)
      · exact absurd (hJrow j' j h') (not_lt.mpr (le_of_lt h))
    · intro h
      rcases lt_trichotomy j j' with h' | h' | h'
      · exact hJrow j j' h'
      · subst h'
        exact absurd h (lt_irrefl _)
      · exact absurd (hJcol j' j h') (not_lt.mpr (le_of_lt h))
  -- The cut rule on each chain, and the relative order of two cells of one chain.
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
  -- The two sources are black.
  have hxB : x ∈ B := by
    rcases hx with ⟨i, hi⟩ | ⟨j, hj⟩
    · rw [← hi]; exact hIs i
    · rw [← hj]; exact hJs j
  have hyB : y ∈ B := by
    rcases hy with ⟨i, hi⟩ | ⟨j, hj⟩
    · rw [← hi]; exact hIs i
    · rw [← hj]; exact hJs j
  have hyz'v : y.1.val = z'.1.val := by rw [hyz']
  have hxzv : x.2.val = z.2.val := by rw [hxz]
  -- If the vertical source already lies in the box, it is the witness.
  by_cases hxbox : min z.1.val z'.1.val ≤ x.1.val ∧ x.1.val ≤ max z.1.val z'.1.val ∧
      min z.2.val z'.2.val ≤ x.2.val ∧ x.2.val ≤ max z.2.val z'.2.val
  · exact ⟨x, hxB, hxbox⟩
  · -- Otherwise the horizontal source lies in the box.  Its row is above the row of `x`:
    -- the box misses `x` only because it ends above it.
    have hrowlt : y.1.val < x.1.val := by
      by_contra h
      push_neg at h
      exact hxbox
        ⟨le_trans (min_le_left _ _) (by omega), le_trans (by omega) (le_max_right _ _),
         le_trans (min_le_left _ _) (by omega), le_trans (by omega) (le_max_left _ _)⟩
    rcases hyflag with ⟨hyL, hyL'⟩ | ⟨hyR, hyR'⟩
    · -- `y` is left of the cut; its flag points left, so the box has to reach at least `x.2`
      -- to the left of it.
      have hcolle : y.2.val ≤ x.2.val := by
        by_contra hle
        push_neg at hle
        rcases hx with hxI | hxJ
        · have hxq : x.2.val < v := (quadI hxI).mp hxlt
          rcases hy with hyI | hyJ
          · exact absurd ((relII hxI hyI).mpr hle) (not_lt.mpr (le_of_lt hrowlt))
          · have hyu : y.1.val < u := lt_trans hrowlt hxlt
            exact absurd ((quadJ hyJ).mp hyu) (not_le.mpr hyL)
        · have hxq : v ≤ x.2.val := (quadJ hxJ).mp hxlt
          rcases hy with hyI | hyJ
          · have hyu : y.1.val < u := lt_trans hrowlt hxlt
            have hyv : y.2.val < v := (quadI hyI).mp hyu
            omega
          · omega
      refine ⟨y, hyB, ?_, ?_, ?_, ?_⟩
      · exact le_trans (min_le_right _ _) (by omega)
      · exact le_trans (by omega) (le_max_right _ _)
      · exact le_trans (min_le_right _ _) (by omega)
      · exact le_trans (by omega) (le_max_left _ _)
    · -- `y` is right of the cut; its flag points right, so the box has to reach at least `x.2`
      -- to the right of it.
      have hcolge : x.2.val ≤ y.2.val := by
        by_contra hge
        push_neg at hge
        rcases hx with hxI | hxJ
        · have hxq : x.2.val < v := (quadI hxI).mp hxlt
          rcases hy with hyI | hyJ
          · have hyu : y.1.val < u := lt_trans hrowlt hxlt
            have hyv : y.2.val < v := (quadI hyI).mp hyu
            omega
          · have hyu : y.1.val < u := lt_trans hrowlt hxlt
            have hyv : v ≤ y.2.val := (quadJ hyJ).mp hyu
            omega
        · have hxq : v ≤ x.2.val := (quadJ hxJ).mp hxlt
          rcases hy with hyI | hyJ
          · have hyu : y.1.val < u := lt_trans hrowlt hxlt
            have hyv : y.2.val < v := (quadI hyI).mp hyu
            omega
          · exact absurd ((relJJ hxJ hyJ).mpr hge) (not_lt.mpr (le_of_lt hrowlt))
      refine ⟨y, hyB, ?_, ?_, ?_, ?_⟩
      · exact le_trans (min_le_right _ _) (by omega)
      · exact le_trans (by omega) (le_max_right _ _)
      · exact le_trans (min_le_left _ _) (by omega)
      · exact le_trans (by omega) (le_max_right _ _)
