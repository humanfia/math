-- Adapted from this LOT tree, o011/x0328 at 573ba9e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/ClosedGaps.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.ExteriorArcs

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands

open Set Function LeanEval.KnotTheory
open Submission.Lib.BandedUnlink

noncomputable section

variable {d : ℕ} {B : Presentation d}

namespace Listing

variable (L : Listing B)

theorem nextTime_lt_gap_turn (q : Side B) : L.nextTime q < finish B q + 1 := by
  let r := L.successor q
  have h := start_lt_finish B q
  have hq := (start_mem B q).1
  have hr := (start_mem B r).2
  change (if start B q < start B r then start B r else start B r + 1) < _
  split_ifs <;> linarith

/-- Even their endpoints are disjoint: each gap runs from a distinct exit
corner to a distinct entry corner, separated by a whole positive long side. -/
theorem gap_closed_unique {q r : Side B} {t u : ℝ} (ht : t ∈ Icc 0 1) (hu : u ∈ Icc 0 1)
    (he : L.gapPath q t = L.gapPath r u) : q = r ∧ t = u := by
  rcases eq_or_lt_of_le ht.2 with e|a
  · subst t
    rcases eq_or_lt_of_le hu.2 with e|b
    · subst u
      rw [L.gapPath_end,L.gapPath_end] at he
      have aq := sidePath_mem B (L.successor q).1 (L.successor q).2 (show (0:ℝ) ∈ Icc 0 1 by simp)
      have ar := sidePath_mem B (L.successor r).1 (L.successor r).2 (show (0:ℝ) ∈ Icc 0 1 by simp)
      exact ⟨L.successor.injective (side_label_eq B aq (he.symm ▸ ar)),rfl⟩
    · rw [L.gapPath_end] at he
      exact (L.side_gap_separate (q := L.successor q) (by simp) ⟨hu.1,b⟩ he).elim
  rcases eq_or_lt_of_le hu.2 with e|b
  · subst u
    rw [L.gapPath_end] at he
    exact (L.side_gap_separate (q := L.successor r) (by simp) ⟨ht.1,a⟩ he.symm).elim
  exact L.gapPath_unique ⟨ht.1,a⟩ ⟨hu.1,b⟩ he

theorem closed_gaps_disjoint : Pairwise fun q r : Side B =>
    Disjoint (L.gapPath q '' Icc 0 1) (L.gapPath r '' Icc 0 1) := by
  intro q r ne
  apply disjoint_left.mpr
  rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,he⟩
  exact ne (L.gap_closed_unique ht hu he.symm).1

end Listing
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands
