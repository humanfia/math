import Mathlib
import ChallengeDeps
import Submission.Obl.SlackTwo__free_slot.Basic
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

/-!
# `Submission.SlackTwo.free_slot`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SlackTwo__free_slot`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SlackTwo__free_slot/`
belong to this obligation.
-/

open Imo2025P6
open Submission.Lib.Fooling (BetweenBox betweenBox_comm)
open Submission.Obl.SlackTwo__free_slot

theorem Submission.SlackTwo.free_slot : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D = n - 1 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → ∀ (u v : ℕ), 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → ∀ (x0 : Imo2025P6.Point n), x0 ∈ all_black → (¬ (∃ i : Fin L, (row i, col i) = x0)) → (¬ (∃ j : Fin D, (row2 j, col2 j) = x0)) → (∀ y ∈ all_black, (¬ (∃ i : Fin L, (row i, col i) = y)) → (¬ (∃ j : Fin D, (row2 j, col2 j) = y)) → y = x0) → ∀ (S0 : Finset (Imo2025P6.Point n)), (∀ z : Imo2025P6.Point n, z ∈ S0 ↔ ((z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∨ (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))) → (∃ (y z : Imo2025P6.Point n), y ∈ all_black ∧ ((∃ i : Fin L, (row i, col i) = y) ∨ (∃ j : Fin D, (row2 j, col2 j) = y)) ∧ (((y.2 = z.2 ∧ ((y.1.val < u ∧ z.1.val + 1 = y.1.val) ∨ (u ≤ y.1.val ∧ y.1.val + 1 = z.1.val))) ∧ (x0.1 = z.1 ∧ ((x0.2.val < v ∧ z.2.val + 1 = x0.2.val) ∨ (v ≤ x0.2.val ∧ x0.2.val + 1 = z.2.val)))) ∨ ((y.1 = z.1 ∧ ((y.2.val < v ∧ z.2.val + 1 = y.2.val) ∨ (v ≤ y.2.val ∧ y.2.val + 1 = z.2.val))) ∧ (x0.2 = z.2 ∧ ((x0.1.val < u ∧ z.1.val + 1 = x0.1.val) ∨ (u ≤ x0.1.val ∧ x0.1.val + 1 = z.1.val)))))) → ∀ (z : Imo2025P6.Point n), z ∈ S0 → ((x0.2 = z.2 ∧ ((x0.1.val < u ∧ z.1.val + 1 = x0.1.val) ∨ (u ≤ x0.1.val ∧ x0.1.val + 1 = z.1.val))) ∨ (x0.1 = z.1 ∧ ((x0.2.val < v ∧ z.2.val + 1 = x0.2.val) ∨ (v ≤ x0.2.val ∧ x0.2.val + 1 = z.2.val)))) → ¬ (z.1.val + 1 = u ∧ z.2.val + 1 = v) → ¬ (∃ x : Imo2025P6.Point n, ((∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x)) ∧ ((x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∨ (x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))) → ∀ (z' : Imo2025P6.Point n), z' ∈ S0 → z' ≠ z → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val := by
  intro n _ hn2 B hcard hrowB hcolB L D row col row2 col2
    hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLDle hLD hdisj
    u v hu1 hun hv1 hvn hcutI hcutJ x0 hx0B hx0notI hx0notJ hx0uniq
    S0 hS0 hbig z hzS hzx0 hznotcentre hznotchain z' hz'S hz'ne
  classical
  -- the slot of `x0` that is a slot of a chain cell
  obtain ⟨y0, w, hy0B, hy0chain, hcases⟩ := hbig
  have hy0chain' : ChainCell row col row2 col2 y0 := hy0chain
  have hcases' : (VOf u y0 w ∧ HOf v x0 w) ∨ (HOf v y0 w ∧ VOf u x0 w) := hcases
  -- the theorem's slot `z` is not that one, so it is the other slot of `x0`
  have hzw : z ≠ w := by
    intro h
    apply hznotchain
    refine ⟨y0, hy0chain', ?_⟩
    rcases hcases' with ⟨hV, -⟩ | ⟨hH, -⟩
    · exact Or.inl (by rw [h]; exact hV)
    · exact Or.inr (by rw [h]; exact hH)
  have hzx0' : VOf u x0 z ∨ HOf v x0 z := hzx0
  have hmixV : VOf u x0 z → (VOf u y0 w ∧ HOf v x0 w) := by
    intro hV
    rcases hcases' with ⟨hA, hB⟩ | ⟨-, hVx0w⟩
    · exact ⟨hA, hB⟩
    · exact absurd (vof_unique hV hVx0w) hzw
  have hmixH : HOf v x0 z → (HOf v y0 w ∧ VOf u x0 w) := by
    intro hH
    rcases hcases' with ⟨-, hHx0w⟩ | ⟨hA, hB⟩
    · exact absurd (hof_unique hH hHx0w) hzw
    · exact ⟨hA, hB⟩
  -- what `z'` is as a cell of `S0`
  have hz'def : (z'.1.val + 1 = u ∧ z'.2.val + 1 = v) ∨
      (∃ x ∈ B, VOf u x z') ∨ (∃ x ∈ B, HOf v x z') := (hS0 z').mp hz'S
  rcases hz'def with hcentre | hrest
  · -- the centre
    obtain ⟨hc1, hc2⟩ := hcentre
    rcases hzx0' with hV | hH
    · obtain ⟨b, hb, hbox⟩ := centre_vflag_sep ⟨hc1, hc2⟩ hx0B hV
      exact ⟨b, hb, betweenBox_comm hbox⟩
    · obtain ⟨b, hb, hbox⟩ := centre_hflag_sep ⟨hc1, hc2⟩ hx0B hH
      exact ⟨b, hb, betweenBox_comm hbox⟩
  rcases hrest with hV' | hH'
  · -- `z'` is a vertical flag of a black cell `x`
    obtain ⟨x, hxB, hVx⟩ := hV'
    by_cases hxx0 : x = x0
    · -- `z'` is the other slot of `x0`
      subst hxx0
      rcases hzx0' with hV | hH
      · exact absurd (vof_unique hV hVx).symm hz'ne
      · obtain ⟨b, hb, hbox⟩ := vh_same_source hx0B hVx hH
        exact ⟨b, hb, betweenBox_comm hbox⟩
    · -- `x` is a chain cell
      have hxchain : ChainCell row col row2 col2 x := by
        by_contra hc
        exact hxx0 (hx0uniq x hxB (fun hA => hc (Or.inl hA))
          (fun hB => hc (Or.inr hB)))
      rcases hzx0' with hV | hH
      · exact vflag_sep hrowB hx0B hxB hV hVx hz'ne.symm
      · obtain ⟨hm1, hm2⟩ := hmixH hH
        exact mixed_hv hcutI hcutJ hIrow hIcol hJrow hJcol hx0B hxB hxchain
          hy0chain' hH hVx hm2 hm1
  · -- `z'` is a horizontal flag of a black cell `x`
    obtain ⟨x, hxB, hHx⟩ := hH'
    by_cases hxx0 : x = x0
    · -- `z'` is the other slot of `x0`
      subst hxx0
      rcases hzx0' with hV | hH
      · obtain ⟨b, hb, hbox⟩ := vh_same_source hx0B hV hHx
        exact ⟨b, hb, hbox⟩
      · exact absurd (hof_unique hH hHx).symm hz'ne
    · -- `x` is a chain cell
      have hxchain : ChainCell row col row2 col2 x := by
        by_contra hc
        exact hxx0 (hx0uniq x hxB (fun hA => hc (Or.inl hA))
          (fun hB => hc (Or.inr hB)))
      rcases hzx0' with hV | hH
      · obtain ⟨hm1, hm2⟩ := hmixV hV
        exact mixed_vh hcutI hcutJ hIrow hIcol hJrow hJcol hx0B hxB hxchain
          hy0chain' hV hHx hm2 hm1
      · exact hflag_sep hcolB hx0B hxB hH hHx hz'ne.symm
