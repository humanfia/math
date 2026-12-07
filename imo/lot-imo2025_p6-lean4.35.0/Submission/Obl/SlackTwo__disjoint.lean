import Mathlib
import ChallengeDeps
import Submission.Obl.SlackTwo__disjoint_cut
import Submission.Obl.SlackTwo__disjoint_card
import Submission.Obl.SlackTwo__disjoint_sep
import Submission.Obl.SlackTwo__disjoint_star
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `Submission.SlackTwo.disjoint`

Deep slack `L + D = n - 1` with two disjoint given maximum chains.  This is the glue of the
split into four children:

* `SlackTwo.disjoint_cut`: there is a cut point `(u,v)`, `1 ≤ u,v ≤ n-1`, at which the
  increasing chain passes from north-west to south-east and the decreasing chain from
  north-east to south-west;
* `SlackTwo.disjoint_card`: the slot set `S0` (the corner `(u-1,v-1)` and, for every black
  cell, its vertical and horizontal neighbour away from the cut) is white with `2n-4` or
  `2n-3` cells;
* `SlackTwo.disjoint_sep`: if `S0` has `2n-4` cells it is already separated;
* `SlackTwo.disjoint_star`: if `S0` has `2n-3` cells, all its non-separated pairs share one
  cell, whose removal leaves `2n-4` separated cells.

Together they give a separated white set of `n - 1 + L + D - 2 = 2n - 4` cells.
-/

open Imo2025P6

theorem Submission.SlackTwo.disjoint : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D = n - 1 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → ∃ S : Finset (Imo2025P6.Point n), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = n - 1 + L + D - 2 := by
  intro n inst h2 B hcard hrowB hcolB L D row col row2 col2
    hmemI hrowI hcolI hmemJ hrowJ hcolJ hmaxL hmaxD hLDle hLD hdisj
  classical
  -- the cut
  obtain ⟨u, v, hu1, hun, hv1, hvn, hC1, hC2⟩ :=
    Submission.SlackTwo.disjoint_cut n h2 B hcard hrowB hcolB L D row col row2 col2
      hmemI hrowI hcolI hmemJ hrowJ hcolJ hmaxL hmaxD hLDle hLD hdisj
  -- the slot set
  let S0 : Finset (Point n) :=
    Finset.univ.filter (fun z : Point n => (z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x ∈ B, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∨ (∃ x ∈ B, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))
  have hS0 : ∀ z : Point n, z ∈ S0 ↔ (z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x ∈ B, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∨ (∃ x ∈ B, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))) := by
    intro z
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
  -- whiteness and the two possible cardinalities
  obtain ⟨hwhite, hcardS0⟩ :=
    Submission.SlackTwo.disjoint_card n h2 B hcard hrowB hcolB L D row col row2 col2
      hmemI hrowI hcolI hmemJ hrowJ hcolJ hmaxL hmaxD hLDle hLD hdisj
      u v hu1 hun hv1 hvn hC1 hC2 S0 hS0
  have harith : n - 1 + L + D - 2 = 2 * n - 4 := by omega
  by_cases h44 : S0.card = 2 * n - 4
  · -- `S0` already has the target size and is separated
    have hsep :=
      Submission.SlackTwo.disjoint_sep n h2 B hcard hrowB hcolB L D row col row2 col2
        hmemI hrowI hcolI hmemJ hrowJ hcolJ hmaxL hmaxD hLDle hLD hdisj
        u v hu1 hun hv1 hvn hC1 hC2 S0 hS0 h44
    exact ⟨S0, hwhite, hsep, by rw [harith, h44]⟩
  · -- `S0` has `2n-3` cells: delete the common conflict cell, or a subset
    have h43 : S0.card = 2 * n - 3 := by
      rcases hcardS0 with h | h
      · exact absurd h h44
      · exact h
    obtain ⟨w, hstar⟩ :=
      Submission.SlackTwo.disjoint_star n h2 B hcard hrowB hcolB L D row col row2 col2
        hmemI hrowI hcolI hmemJ hrowJ hcolJ hmaxL hmaxD hLDle hLD hdisj
        u v hu1 hun hv1 hvn hC1 hC2 S0 hS0 h43
    by_cases hw : w ∈ S0
    · -- deleting `w` kills every conflict
      have hcarderase : (S0.erase w).card = 2 * n - 4 := by
        rw [Finset.card_erase_of_mem hw, h43]
        omega
      refine ⟨S0.erase w, ?_, ?_, ?_⟩
      · intro z hz
        exact hwhite z (Finset.mem_of_mem_erase hz)
      · intro z hz z' hz' hne
        have hz0 : z ∈ S0 := Finset.mem_of_mem_erase hz
        have hz'0 : z' ∈ S0 := Finset.mem_of_mem_erase hz'
        by_contra hns
        rcases hstar z hz0 z' hz'0 hne hns with h | h
        · exact (Finset.ne_of_mem_erase hz) h
        · exact (Finset.ne_of_mem_erase hz') h
      · rw [harith, hcarderase]
    · -- `w ∉ S0`: no conflict at all, take a target-size subset
      have hsep : ∀ z ∈ S0, ∀ z' ∈ S0, z ≠ z' → ∃ b ∈ B, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val := by
        intro z hz z' hz' hne
        by_contra hns
        rcases hstar z hz z' hz' hne hns with h | h
        · exact hw (h ▸ hz)
        · exact hw (h ▸ hz')
      obtain ⟨S, hSsub, hScard⟩ :=
        Finset.exists_subset_card_eq (show 2 * n - 4 ≤ S0.card by omega)
      exact ⟨S, (fun z hz => hwhite z (hSsub hz)),
        (fun z hz z' hz' hne => hsep z (hSsub hz) z' (hSsub hz') hne), by rw [harith, hScard]⟩
