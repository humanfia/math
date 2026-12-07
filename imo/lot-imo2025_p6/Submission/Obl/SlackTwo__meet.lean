import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Lib.FoolingStructure
import Submission.Lib.FoolingSlots
import Submission.Obl.FoolingSlackMeet__slots
import Submission.Obl.FoolingSlackMeet__coverBelow
import Submission.Obl.SlackTwo__meet.Basic
import Submission.Obl.SlackTwo__meet.Slots
import Submission.Obl.SlackTwo__meet.Chains
import Submission.Obl.SlackTwo__meet.Insert
import Submission.Obl.SlackTwo__meet.Construction
import Submission.Obl.SlackTwo__meet.CoverAbove

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

/-!
# `Submission.SlackTwo.meet`

Deep slack `L + D = n - 1` with the two given maximum chains meeting in a cross cell.  The
proof uses the slot construction of `Submission.FoolingSlackMeet.slots` (o124) and the lower
cover of `Submission.FoolingSlackMeet.coverBelow` (o126); the upper cover is proved here.
-/

open Imo2025P6

theorem Submission.SlackTwo.meet : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D = n - 1 → (∃ (i : Fin L) (j : Fin D), (row i, col i) = (row2 j, col2 j)) → ∃ S : Finset (Imo2025P6.Point n), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = n - 1 + L + D - 2 := by
  intro n inst h2 B hcard hrowB hcolB L D row col row2 col2
    hI_mem hI_row hI_col hJ_mem hJ_row hJ_col hmaxL hmaxD hLDle hLD hmeet
  classical
  -- the column map of the board
  have hrowB' : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q :=
    fun p hp q hq h => hrowB p hp q hq (by rw [h])
  have hcolB' : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q :=
    fun p hp q hq h => hcolB p hp q hq (by rw [h])
  let σ : Fin n → Fin n := Submission.Obl.SlackTwo__meet.sigmaOf B hcard hrowB'
  have hσmem : ∀ r : Fin n, (r, σ r) ∈ B :=
    fun r => Submission.Obl.SlackTwo__meet.sigmaOf_mem B hcard hrowB' r
  have hσuniq : ∀ (r c : Fin n), (r, c) ∈ B → c = σ r :=
    fun r c h => Submission.Obl.SlackTwo__meet.sigmaOf_unique B hcard hrowB' h
  have hσinj : Function.Injective σ :=
    Submission.Obl.SlackTwo__meet.sigmaOf_injective B hcard hrowB' hcolB'
  have hgraph : ∀ (r c : Fin n), (r, c) ∈ B ↔ c = σ r :=
    fun r c => ⟨hσuniq r c, fun h => h ▸ hσmem r⟩
  -- the shared cell of the two chains
  obtain ⟨i0, j0, hx⟩ := hmeet
  let rstar : Fin n := row i0
  let cstar : Fin n := col i0
  have hrow2j0 : row2 j0 = rstar := (congrArg Prod.fst hx).symm
  have hcol2j0 : col2 j0 = cstar := (congrArg Prod.snd hx).symm
  have hσrstar : cstar = σ rstar := hσuniq rstar cstar (hI_mem i0)
  -- the slot set
  let S0 : Finset (Point n) := Finset.univ.filter (fun z : Point n =>
    (z.1.val < rstar.val ∧ (∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s) ∨
     rstar.val < z.1.val ∧ (∃ s : Fin n, s.val + 1 = z.1.val ∧ z.2 = σ s) ∨
     z.1.val < rstar.val ∧ ((z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cstar.val) ∨
       ((σ z.1).val + 1 = z.2.val ∧ cstar.val < (σ z.1).val)) ∨
     rstar.val < z.1.val ∧ ((z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cstar.val) ∨
       ((σ z.1).val + 1 = z.2.val ∧ cstar.val < (σ z.1).val)) ∨
     z.1 = rstar ∧ z.2.val + 1 = cstar.val ∨
     z.1 = rstar ∧ cstar.val + 1 = z.2.val))
  have hS0 : ∀ z : Point n, z ∈ S0 ↔
      (z.1.val < rstar.val ∧ (∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s) ∨
       rstar.val < z.1.val ∧ (∃ s : Fin n, s.val + 1 = z.1.val ∧ z.2 = σ s) ∨
       z.1.val < rstar.val ∧ ((z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cstar.val) ∨
         ((σ z.1).val + 1 = z.2.val ∧ cstar.val < (σ z.1).val)) ∨
       rstar.val < z.1.val ∧ ((z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cstar.val) ∨
         ((σ z.1).val + 1 = z.2.val ∧ cstar.val < (σ z.1).val)) ∨
       z.1 = rstar ∧ z.2.val + 1 = cstar.val ∨
       z.1 = rstar ∧ cstar.val + 1 = z.2.val) := by
    intro z; simp [S0]
  obtain ⟨hwhite0, hside, hcard0, hclass⟩ :=
    Submission.FoolingSlackMeet.slots n h2 B σ rstar cstar L D row col row2 col2
      hgraph hσinj hσrstar hI_mem hI_row hI_col hJ_mem hJ_row hJ_col
      ⟨i0, rfl⟩ ⟨j0, hrow2j0⟩ S0 hS0
  -- the two covers
  obtain ⟨Wb, hWbcard, hWbtype, hWbcov⟩ :=
    Submission.FoolingSlackMeet.coverBelow n h2 B σ rstar cstar L D row col row2 col2
      hgraph hσinj hσrstar hI_mem hI_row hI_col hJ_mem hJ_row hJ_col
      ⟨i0, rfl⟩ ⟨j0, hrow2j0⟩
  obtain ⟨Wa, hWacard, hWatype, hWacov⟩ :=
    Submission.Obl.SlackTwo__meet.coverAbove h2 hgraph hσinj hσrstar
      hI_mem hI_row hI_col hJ_mem hJ_row hJ_col ⟨i0, rfl⟩ ⟨j0, hrow2j0⟩
  -- the large separated set
  set Sbig : Finset (Point n) := S0 \ (Wa ∪ Wb) with hSbigdef
  have hSbig_sub : Sbig ⊆ S0 := by
    intro z hz; rw [hSbigdef] at hz; exact (Finset.mem_sdiff.mp hz).1
  have hSbig_out : ∀ z ∈ Sbig, z ∉ Wa ∪ Wb := by
    intro z hz; rw [hSbigdef] at hz; exact (Finset.mem_sdiff.mp hz).2
  have hwhite_big : ∀ z ∈ Sbig, z ∉ B := fun z hz => hwhite0 z (hSbig_sub hz)
  have hsep_big : ∀ z ∈ Sbig, ∀ z' ∈ Sbig, z ≠ z' →
      ∃ b ∈ B, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧
        min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val := by
    intro z hz z' hz' hne
    by_contra hcon
    have hnot : ¬ (∃ b : Point n, b ∈ B ∧
        (min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧
          min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val)) := hcon
    have hnot' : ¬ (∃ b : Point n, b ∈ B ∧
        (min z'.1.val z.1.val ≤ b.1.val ∧ b.1.val ≤ max z'.1.val z.1.val ∧
          min z'.2.val z.2.val ≤ b.2.val ∧ b.2.val ≤ max z'.2.val z.2.val)) := by
      rintro ⟨b, hb, h1, h2, h3, h4⟩
      have hbox : min z'.1.val z.1.val ≤ b.1.val ∧ b.1.val ≤ max z'.1.val z.1.val ∧
          min z'.2.val z.2.val ≤ b.2.val ∧ b.2.val ≤ max z'.2.val z.2.val := ⟨h1, h2, h3, h4⟩
      exact hnot ⟨b, hb, by simpa [min_comm, max_comm] using hbox⟩
    have hcls := hclass z (hSbig_sub hz) z' (hSbig_sub hz') hne hnot
    have hzout := hSbig_out z hz
    have hz'out := hSbig_out z' hz'
    rcases hcls with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
      | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
    · -- `z` below cross, `z'` below own
      rcases hWbcov z ⟨h1, h2⟩ z' ⟨h3, h4⟩ hne h5 hnot with h | h
      · exact hzout (Finset.mem_union_right _ h)
      · exact hz'out (Finset.mem_union_right _ h)
    · -- `z'` below cross, `z` below own
      rcases hWbcov z' ⟨h1, h2⟩ z ⟨h3, h4⟩ (Ne.symm hne) h5 hnot' with h | h
      · exact hz'out (Finset.mem_union_right _ h)
      · exact hzout (Finset.mem_union_right _ h)
    · -- `z` above cross, `z'` above own
      rcases hWacov z h1 h2 z' h3 h4 hne h5 hnot with h | h
      · exact hzout (Finset.mem_union_left _ h)
      · exact hz'out (Finset.mem_union_left _ h)
    · -- `z'` above cross, `z` above own
      rcases hWacov z' h1 h2 z h3 h4 (Ne.symm hne) h5 hnot' with h | h
      · exact hz'out (Finset.mem_union_left _ h)
      · exact hzout (Finset.mem_union_left _ h)
  -- the cardinality bound
  have hbigcard : n - 1 + L + D - 2 ≤ Sbig.card := by
    have hscard : Sbig.card = S0.card - (S0 ∩ (Wa ∪ Wb)).card := by
      rw [hSbigdef, Finset.card_sdiff, Finset.inter_comm]
    have hkS0 : (S0 ∩ (Wa ∪ Wb)).card ≤ S0.card :=
      Finset.card_le_card Finset.inter_subset_left
    have hk : (S0 ∩ (Wa ∪ Wb)).card ≤ Wa.card + Wb.card :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (Finset.card_union_le _ _)
    -- put the four bounds in terms of the named filters
    have hcard0' : Submission.Obl.FoolingSlackMeet__slots.dAbove σ rstar cstar
        + Submission.Obl.FoolingSlackMeet__slots.dBelow σ rstar cstar
        + S0.card = 2 * n - 2 := by
      have := hcard0
      simp only [Submission.Obl.FoolingSlackMeet__slots.dAbove,
        Submission.Obl.FoolingSlackMeet__slots.dBelow] at this ⊢
      exact this
    have hWa : Wa.card + Submission.Obl.FoolingSlackMeet__slots.dAbove σ rstar cstar
        ≤ Submission.Obl.FoolingSlackMeet__slots.outAbove row row2 rstar := by
      have := hWacard
      simp only [Submission.Obl.FoolingSlackMeet__slots.dAbove,
        Submission.Obl.FoolingSlackMeet__slots.outAbove] at this ⊢
      exact this
    have hWb : Wb.card + Submission.Obl.FoolingSlackMeet__slots.dBelow σ rstar cstar
        ≤ Submission.Obl.FoolingSlackMeet__slots.outBelow row row2 rstar := by
      have := hWbcard
      simp only [Submission.Obl.FoolingSlackMeet__slots.dBelow,
        Submission.Obl.FoolingSlackMeet__slots.outBelow] at this ⊢
      exact this
    have hside' : Submission.Obl.FoolingSlackMeet__slots.outAbove row row2 rstar
        + Submission.Obl.FoolingSlackMeet__slots.outBelow row row2 rstar = n + 1 - L - D := by
      have := hside
      simp only [Submission.Obl.FoolingSlackMeet__slots.outAbove,
        Submission.Obl.FoolingSlackMeet__slots.outBelow] at this ⊢
      exact this
    omega
  -- take a subset of the exact target size
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hbigcard
  refine ⟨S, ?_, ?_, hScard⟩
  · intro z hz; exact hwhite_big z (hSsub hz)
  · intro z hz z' hz' hne
    exact hsep_big z (hSsub hz) z' (hSsub hz') hne
