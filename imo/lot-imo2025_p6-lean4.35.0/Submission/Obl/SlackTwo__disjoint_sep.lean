import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Obl.SlackTwo__vh_above
import Submission.Obl.SlackTwo__vh_below
import Submission.Obl.SlackTwo__slot_count
import Submission.Obl.SlackTwo__free_slot
import Submission.Obl.SlackTwo__disjoint_sep.Basic
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

/-!
# `Submission.SlackTwo.disjoint_sep`

The slot set `S0` of a cut `(u,v)` for a permutation board `B` consists of the centre cell
`(u-1,v-1)` together with the vertical and horizontal flags of the black cells, a flag
pointing away from the cut.  This file assembles the frozen statement from four children:

* `Submission.SlackTwo.vh_above` / `Submission.SlackTwo.vh_below`: a vertical flag whose
  source is a chain cell (above / below the cut) against a horizontal flag whose source is a
  chain cell;
* `Submission.SlackTwo.slot_count`: from `|S0| = 2n-4`, some slot of the black cell `x0` off
  the two chains is also a slot of a chain cell;
* `Submission.SlackTwo.free_slot`: a slot of `x0` that is not the centre and not a chain slot
  is separated from every cell of `S0`.

The remaining pairs (vertical/vertical, horizontal/horizontal, centre/flag and same-source
flag/flag) are elementary and are proved in `Submission/Obl/SlackTwo__disjoint_sep/Basic.lean`.
-/

open Imo2025P6
open Submission.Lib.Fooling
open Submission.Obl.SlackTwo__disjoint_sep

theorem Submission.SlackTwo.disjoint_sep : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D = n - 1 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → ∀ (u v : ℕ), 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → ∀ (S0 : Finset (Imo2025P6.Point n)), (∀ z : Imo2025P6.Point n, z ∈ S0 ↔ ((z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∨ (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))) → S0.card = 2 * n - 4 → ∀ z ∈ S0, ∀ z' ∈ S0, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val := by

  intro n inst h2 B hcard hrowB hcolB L D row col row2 col2 hI_mem hI_row hI_col hJ_mem hJ_row
    hJ_col hmaxL hmaxD hLDle hLD hdisj u v hu1 hun hv1 hvn hcutI hcutJ S0 hS0 hcard0 z hz z' hz'
    hne
  classical
  -- the unique black cell off the two chains
  obtain ⟨x0, hx0B, hx0notchain, hx0uniq⟩ :=
    exists_free_cell (n := n) (B := B) (L := L) (D := D) (row := row) (col := col)
      (row2 := row2) (col2 := col2) (by omega) hcard hI_mem hI_row hJ_mem hJ_row hLD hdisj
  have hx0notI : ¬ (∃ i : Fin L, (row i, col i) = x0) := fun h => hx0notchain (Or.inl h)
  have hx0notJ : ¬ (∃ j : Fin D, (row2 j, col2 j) = x0) := fun h => hx0notchain (Or.inr h)
  have hx0uniq' : ∀ y ∈ B, (¬ (∃ i : Fin L, (row i, col i) = y)) →
      (¬ (∃ j : Fin D, (row2 j, col2 j) = y)) → y = x0 := by
    intro y hyB h1 h2
    exact hx0uniq y hyB (fun hc => hc.elim h1 h2)
  -- the counting child: some slot of x0 is a chain slot
  have hstruct : ∃ (y w : Imo2025P6.Point n), y ∈ B ∧ ChainCell row col row2 col2 y ∧
      ((IsVFlag u y w ∧ IsHFlag v x0 w) ∨ (IsHFlag v y w ∧ IsVFlag u x0 w)) :=
    Submission.SlackTwo.slot_count n h2 B hcard hrowB hcolB L D row col row2 col2
      hI_mem hI_row hI_col hJ_mem hJ_row hJ_col hmaxL hmaxD hLDle hLD hdisj u v hu1 hun hv1 hvn
      hcutI hcutJ x0 hx0B hx0notI hx0notJ hx0uniq' S0 hS0 hcard0
  -- "non-free": the centre, or a flag of a chain cell
  let NF : Imo2025P6.Point n → Prop := fun w =>
    IsCentre u v w ∨
    (∃ i : Fin L, IsVFlag u (row i, col i) w) ∨
    (∃ i : Fin L, IsHFlag v (row i, col i) w) ∨
    (∃ j : Fin D, IsVFlag u (row2 j, col2 j) w) ∨
    (∃ j : Fin D, IsHFlag v (row2 j, col2 j) w)
  have centre_eq : ∀ z z' : Imo2025P6.Point n, IsCentre u v z → IsCentre u v z' → z = z' := by
    rintro z z' ⟨h1, h2⟩ ⟨h1', h2'⟩
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  -- every slot is the centre, a chain flag, or a flag of x0
  have hkey : ∀ w : Imo2025P6.Point n, w ∈ S0 →
      NF w ∨ IsVFlag u x0 w ∨ IsHFlag v x0 w := by
    intro w hw
    rcases (hS0 w).mp hw with hc | ⟨x, hxB, hv⟩ | ⟨x, hxB, hh⟩
    · exact Or.inl (Or.inl hc)
    · by_cases hcc : ChainCell row col row2 col2 x
      · rcases hcc with ⟨i, hi⟩ | ⟨j, hj⟩
        · exact Or.inl (Or.inr (Or.inl ⟨i, by rw [hi]; exact hv⟩))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, by rw [hj]; exact hv⟩))))
      · have hx : x = x0 := hx0uniq x hxB hcc
        rw [hx] at hv
        exact Or.inr (Or.inl hv)
    · by_cases hcc : ChainCell row col row2 col2 x
      · rcases hcc with ⟨i, hi⟩ | ⟨j, hj⟩
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨i, by rw [hi]; exact hh⟩)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by rw [hj]; exact hh⟩))))
      · have hx : x = x0 := hx0uniq x hxB hcc
        rw [hx] at hh
        exact Or.inr (Or.inr hh)
  -- the chain-side V/H children, with the chain witness unpacked
  have vhAbove : ∀ (z z' : Imo2025P6.Point n), ∀ (x y : Imo2025P6.Point n),
      ChainCell row col row2 col2 x → ChainCell row col row2 col2 y →
      IsVFlag u x z → x.1.val < u → z.1.val + 1 = x.1.val → IsHFlag v y z' → z ≠ z' →
      ∃ b ∈ B, BetweenBox z z' b := by
    intro z z' x y hx hy hzV hlt hzr hzH hne'
    rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rcases hy with ⟨k, rfl⟩ | ⟨l, rfl⟩
    · exact Submission.SlackTwo.vh_above n h2 B hcard hrowB hcolB L D row col row2 col2
        hI_mem hI_row hI_col hJ_mem hJ_row hJ_col hmaxL hmaxD hLDle hLD hdisj u v hu1 hun hv1
        hvn hcutI hcutJ (row i, col i) (row k, col k) z z' (Or.inl ⟨i, rfl⟩) (Or.inl ⟨k, rfl⟩)
        hzV.1 hlt hzr hzH.1 hzH.2 hne'
    · exact Submission.SlackTwo.vh_above n h2 B hcard hrowB hcolB L D row col row2 col2
        hI_mem hI_row hI_col hJ_mem hJ_row hJ_col hmaxL hmaxD hLDle hLD hdisj u v hu1 hun hv1
        hvn hcutI hcutJ (row i, col i) (row2 l, col2 l) z z' (Or.inl ⟨i, rfl⟩) (Or.inr ⟨l, rfl⟩)
        hzV.1 hlt hzr hzH.1 hzH.2 hne'
    · exact Submission.SlackTwo.vh_above n h2 B hcard hrowB hcolB L D row col row2 col2
        hI_mem hI_row hI_col hJ_mem hJ_row hJ_col hmaxL hmaxD hLDle hLD hdisj u v hu1 hun hv1
        hvn hcutI hcutJ (row2 j, col2 j) (row k, col k) z z' (Or.inr ⟨j, rfl⟩) (Or.inl ⟨k, rfl⟩)
        hzV.1 hlt hzr hzH.1 hzH.2 hne'
    · exact Submission.SlackTwo.vh_above n h2 B hcard hrowB hcolB L D row col row2 col2
        hI_mem hI_row hI_col hJ_mem hJ_row hJ_col hmaxL hmaxD hLDle hLD hdisj u v hu1 hun hv1
        hvn hcutI hcutJ (row2 j, col2 j) (row2 l, col2 l) z z' (Or.inr ⟨j, rfl⟩) (Or.inr ⟨l, rfl⟩)
        hzV.1 hlt hzr hzH.1 hzH.2 hne'
  have vhBelow : ∀ (z z' : Imo2025P6.Point n), ∀ (x y : Imo2025P6.Point n),
      ChainCell row col row2 col2 x → ChainCell row col row2 col2 y →
      IsVFlag u x z → u ≤ x.1.val → x.1.val + 1 = z.1.val → IsHFlag v y z' → z ≠ z' →
      ∃ b ∈ B, BetweenBox z z' b := by
    intro z z' x y hx hy hzV hge hzr hzH hne'
    rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rcases hy with ⟨k, rfl⟩ | ⟨l, rfl⟩
    · exact Submission.SlackTwo.vh_below n h2 B hcard hrowB hcolB L D row col row2 col2
        hI_mem hI_row hI_col hJ_mem hJ_row hJ_col hmaxL hmaxD hLDle hLD hdisj u v hu1 hun hv1
        hvn hcutI hcutJ (row i, col i) (row k, col k) z z' (Or.inl ⟨i, rfl⟩) (Or.inl ⟨k, rfl⟩)
        hzV.1 hge hzr hzH.1 hzH.2 hne'
    · exact Submission.SlackTwo.vh_below n h2 B hcard hrowB hcolB L D row col row2 col2
        hI_mem hI_row hI_col hJ_mem hJ_row hJ_col hmaxL hmaxD hLDle hLD hdisj u v hu1 hun hv1
        hvn hcutI hcutJ (row i, col i) (row2 l, col2 l) z z' (Or.inl ⟨i, rfl⟩) (Or.inr ⟨l, rfl⟩)
        hzV.1 hge hzr hzH.1 hzH.2 hne'
    · exact Submission.SlackTwo.vh_below n h2 B hcard hrowB hcolB L D row col row2 col2
        hI_mem hI_row hI_col hJ_mem hJ_row hJ_col hmaxL hmaxD hLDle hLD hdisj u v hu1 hun hv1
        hvn hcutI hcutJ (row2 j, col2 j) (row k, col k) z z' (Or.inr ⟨j, rfl⟩) (Or.inl ⟨k, rfl⟩)
        hzV.1 hge hzr hzH.1 hzH.2 hne'
    · exact Submission.SlackTwo.vh_below n h2 B hcard hrowB hcolB L D row col row2 col2
        hI_mem hI_row hI_col hJ_mem hJ_row hJ_col hmaxL hmaxD hLDle hLD hdisj u v hu1 hun hv1
        hvn hcutI hcutJ (row2 j, col2 j) (row2 l, col2 l) z z' (Or.inr ⟨j, rfl⟩) (Or.inr ⟨l, rfl⟩)
        hzV.1 hge hzr hzH.1 hzH.2 hne'
  -- any two non-free slots are separated
  have hsepNF : ∀ z z' : Imo2025P6.Point n, NF z → NF z' → z ≠ z' →
      ∃ b ∈ B, BetweenBox z z' b := by
    intro z z' hz hz' hne'
    rcases hz with hc | ⟨i, hv⟩ | ⟨i, hh⟩ | ⟨j, hv⟩ | ⟨j, hh⟩
    · rcases hz' with hc' | ⟨i', hv'⟩ | ⟨i', hh'⟩ | ⟨j', hv'⟩ | ⟨j', hh'⟩
      · exact absurd (centre_eq z z' hc hc') hne'
      · exact sep_centre_v (hI_mem i') hc hv'
      · exact sep_centre_h (hI_mem i') hc hh'
      · exact sep_centre_v (hJ_mem j') hc hv'
      · exact sep_centre_h (hJ_mem j') hc hh'
    · rcases hz' with hc' | ⟨i', hv'⟩ | ⟨i', hh'⟩ | ⟨j', hv'⟩ | ⟨j', hh'⟩
      · obtain ⟨b, hb, hbox⟩ := sep_centre_v (hI_mem i) hc' hv
        exact ⟨b, hb, betweenBox_comm hbox⟩
      · exact sep_vv (hI_mem i) (hI_mem i') hrowB hv hv' hne'
      · rcases isVFlag_row hv with ⟨hlt, hzr⟩ | ⟨hge, hzr⟩
        · exact vhAbove z z' (row i, col i) (row i', col i') (Or.inl ⟨i, rfl⟩) (Or.inl ⟨i', rfl⟩) hv hlt hzr hh' hne'
        · exact vhBelow z z' (row i, col i) (row i', col i') (Or.inl ⟨i, rfl⟩) (Or.inl ⟨i', rfl⟩) hv hge hzr hh' hne'
      · exact sep_vv (hI_mem i) (hJ_mem j') hrowB hv hv' hne'
      · rcases isVFlag_row hv with ⟨hlt, hzr⟩ | ⟨hge, hzr⟩
        · exact vhAbove z z' (row i, col i) (row2 j', col2 j') (Or.inl ⟨i, rfl⟩) (Or.inr ⟨j', rfl⟩) hv hlt hzr hh' hne'
        · exact vhBelow z z' (row i, col i) (row2 j', col2 j') (Or.inl ⟨i, rfl⟩) (Or.inr ⟨j', rfl⟩) hv hge hzr hh' hne'
    · rcases hz' with hc' | ⟨i', hv'⟩ | ⟨i', hh'⟩ | ⟨j', hv'⟩ | ⟨j', hh'⟩
      · obtain ⟨b, hb, hbox⟩ := sep_centre_h (hI_mem i) hc' hh
        exact ⟨b, hb, betweenBox_comm hbox⟩
      · rcases isVFlag_row hv' with ⟨hlt, hzr⟩ | ⟨hge, hzr⟩
        · obtain ⟨b, hb, hbox⟩ := vhAbove z' z (row i', col i') (row i, col i) (Or.inl ⟨i', rfl⟩) (Or.inl ⟨i, rfl⟩) hv' hlt hzr hh hne'.symm
          exact ⟨b, hb, betweenBox_comm hbox⟩
        · obtain ⟨b, hb, hbox⟩ := vhBelow z' z (row i', col i') (row i, col i) (Or.inl ⟨i', rfl⟩) (Or.inl ⟨i, rfl⟩) hv' hge hzr hh hne'.symm
          exact ⟨b, hb, betweenBox_comm hbox⟩
      · exact sep_hh (hI_mem i) (hI_mem i') hcolB hh hh' hne'
      · rcases isVFlag_row hv' with ⟨hlt, hzr⟩ | ⟨hge, hzr⟩
        · obtain ⟨b, hb, hbox⟩ := vhAbove z' z (row2 j', col2 j') (row i, col i) (Or.inr ⟨j', rfl⟩) (Or.inl ⟨i, rfl⟩) hv' hlt hzr hh hne'.symm
          exact ⟨b, hb, betweenBox_comm hbox⟩
        · obtain ⟨b, hb, hbox⟩ := vhBelow z' z (row2 j', col2 j') (row i, col i) (Or.inr ⟨j', rfl⟩) (Or.inl ⟨i, rfl⟩) hv' hge hzr hh hne'.symm
          exact ⟨b, hb, betweenBox_comm hbox⟩
      · exact sep_hh (hI_mem i) (hJ_mem j') hcolB hh hh' hne'
    · rcases hz' with hc' | ⟨i', hv'⟩ | ⟨i', hh'⟩ | ⟨j', hv'⟩ | ⟨j', hh'⟩
      · obtain ⟨b, hb, hbox⟩ := sep_centre_v (hJ_mem j) hc' hv
        exact ⟨b, hb, betweenBox_comm hbox⟩
      · exact sep_vv (hJ_mem j) (hI_mem i') hrowB hv hv' hne'
      · rcases isVFlag_row hv with ⟨hlt, hzr⟩ | ⟨hge, hzr⟩
        · exact vhAbove z z' (row2 j, col2 j) (row i', col i') (Or.inr ⟨j, rfl⟩) (Or.inl ⟨i', rfl⟩) hv hlt hzr hh' hne'
        · exact vhBelow z z' (row2 j, col2 j) (row i', col i') (Or.inr ⟨j, rfl⟩) (Or.inl ⟨i', rfl⟩) hv hge hzr hh' hne'
      · exact sep_vv (hJ_mem j) (hJ_mem j') hrowB hv hv' hne'
      · rcases isVFlag_row hv with ⟨hlt, hzr⟩ | ⟨hge, hzr⟩
        · exact vhAbove z z' (row2 j, col2 j) (row2 j', col2 j') (Or.inr ⟨j, rfl⟩) (Or.inr ⟨j', rfl⟩) hv hlt hzr hh' hne'
        · exact vhBelow z z' (row2 j, col2 j) (row2 j', col2 j') (Or.inr ⟨j, rfl⟩) (Or.inr ⟨j', rfl⟩) hv hge hzr hh' hne'
    · rcases hz' with hc' | ⟨i', hv'⟩ | ⟨i', hh'⟩ | ⟨j', hv'⟩ | ⟨j', hh'⟩
      · obtain ⟨b, hb, hbox⟩ := sep_centre_h (hJ_mem j) hc' hh
        exact ⟨b, hb, betweenBox_comm hbox⟩
      · rcases isVFlag_row hv' with ⟨hlt, hzr⟩ | ⟨hge, hzr⟩
        · obtain ⟨b, hb, hbox⟩ := vhAbove z' z (row i', col i') (row2 j, col2 j) (Or.inl ⟨i', rfl⟩) (Or.inr ⟨j, rfl⟩) hv' hlt hzr hh hne'.symm
          exact ⟨b, hb, betweenBox_comm hbox⟩
        · obtain ⟨b, hb, hbox⟩ := vhBelow z' z (row i', col i') (row2 j, col2 j) (Or.inl ⟨i', rfl⟩) (Or.inr ⟨j, rfl⟩) hv' hge hzr hh hne'.symm
          exact ⟨b, hb, betweenBox_comm hbox⟩
      · exact sep_hh (hJ_mem j) (hI_mem i') hcolB hh hh' hne'
      · rcases isVFlag_row hv' with ⟨hlt, hzr⟩ | ⟨hge, hzr⟩
        · obtain ⟨b, hb, hbox⟩ := vhAbove z' z (row2 j', col2 j') (row2 j, col2 j) (Or.inr ⟨j', rfl⟩) (Or.inr ⟨j, rfl⟩) hv' hlt hzr hh hne'.symm
          exact ⟨b, hb, betweenBox_comm hbox⟩
        · obtain ⟨b, hb, hbox⟩ := vhBelow z' z (row2 j', col2 j') (row2 j, col2 j) (Or.inr ⟨j', rfl⟩) (Or.inr ⟨j, rfl⟩) hv' hge hzr hh hne'.symm
          exact ⟨b, hb, betweenBox_comm hbox⟩
      · exact sep_hh (hJ_mem j) (hJ_mem j') hcolB hh hh' hne'
  -- dispatch: non-free pairs, or a free-only slot handled by the free-slot child
  by_cases hzNF : NF z
  · by_cases hz'NF : NF z'
    · exact hsepNF z z' hzNF hz'NF hne
    · rcases hkey z' hz' with h | h
      · exact absurd h hz'NF
      · have hncentre : ¬ IsCentre u v z' := fun hc => hz'NF (Or.inl hc)
        have hnchain : ¬ (∃ x : Imo2025P6.Point n, ChainCell row col row2 col2 x ∧
            (IsVFlag u x z' ∨ IsHFlag v x z')) := by
          rintro ⟨x, hxc, hv | hh⟩
          · rcases hxc with ⟨i, rfl⟩ | ⟨j, rfl⟩
            · exact hz'NF (Or.inr (Or.inl ⟨i, hv⟩))
            · exact hz'NF (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hv⟩))))
          · rcases hxc with ⟨i, rfl⟩ | ⟨j, rfl⟩
            · exact hz'NF (Or.inr (Or.inr (Or.inl ⟨i, hh⟩)))
            · exact hz'NF (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hh⟩))))
        obtain ⟨b, hb, hbox⟩ :=
          Submission.SlackTwo.free_slot n h2 B hcard hrowB hcolB L D row col row2 col2
            hI_mem hI_row hI_col hJ_mem hJ_row hJ_col hmaxL hmaxD hLDle hLD hdisj u v hu1 hun
            hv1 hvn hcutI hcutJ x0 hx0B hx0notI hx0notJ hx0uniq' S0 hS0 hstruct z' hz' h
            hncentre hnchain z hz hne
        exact ⟨b, hb, betweenBox_comm hbox⟩
  · rcases hkey z hz with h | h
    · exact absurd h hzNF
    · have hncentre : ¬ IsCentre u v z := fun hc => hzNF (Or.inl hc)
      have hnchain : ¬ (∃ x : Imo2025P6.Point n, ChainCell row col row2 col2 x ∧
          (IsVFlag u x z ∨ IsHFlag v x z)) := by
        rintro ⟨x, hxc, hv | hh⟩
        · rcases hxc with ⟨i, rfl⟩ | ⟨j, rfl⟩
          · exact hzNF (Or.inr (Or.inl ⟨i, hv⟩))
          · exact hzNF (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hv⟩))))
        · rcases hxc with ⟨i, rfl⟩ | ⟨j, rfl⟩
          · exact hzNF (Or.inr (Or.inr (Or.inl ⟨i, hh⟩)))
          · exact hzNF (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hh⟩))))
      exact Submission.SlackTwo.free_slot n h2 B hcard hrowB hcolB L D row col row2 col2
        hI_mem hI_row hI_col hJ_mem hJ_row hJ_col hmaxL hmaxD hLDle hLD hdisj u v hu1 hun hv1
        hvn hcutI hcutJ x0 hx0B hx0notI hx0notJ hx0uniq' S0 hS0 hstruct z hz h hncentre hnchain
        z' hz' (Ne.symm hne)
