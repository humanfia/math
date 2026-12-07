-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/ClosedGaps.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.ExteriorArcs

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands.Listing

open Set Function
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open Piccirillo__polygonalClosureOfBoundaryClass

variable {d : ℕ} {B : Presentation d} (L : Listing B)

/-- Distinct gaps remain disjoint after their endpoints are added. The entry
of each long side belongs to the preceding gap and its exit to the next gap. -/
theorem closed_gap_unique {q r : Side B} {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (eq : L.gapPath q s = L.gapPath r t) : q = r ∧ s = t := by
  rcases lt_or_eq_of_le hs.2 with h | rfl
  · rcases lt_or_eq_of_le ht.2 with h' | rfl
    · exact L.gapPath_unique ⟨hs.1,h⟩ ⟨ht.1,h'⟩ eq
    · rw [L.gapPath_end] at eq
      exact False.elim (L.side_gap_separate (q := L.successor r) (by simp) ⟨hs.1,h⟩ eq.symm)
  · rw [L.gapPath_end] at eq
    rcases lt_or_eq_of_le ht.2 with h' | rfl
    · exact False.elim (L.side_gap_separate (q := L.successor q) (by simp) ⟨ht.1,h'⟩ eq)
    · rw [L.gapPath_end] at eq
      have hq := sidePath_mem B (L.successor q).1 (L.successor q).2 (by simp : (0:ℝ) ∈ Icc 0 1)
      have hr := sidePath_mem B (L.successor r).1 (L.successor r).2 (by simp : (0:ℝ) ∈ Icc 0 1)
      exact ⟨L.successor.injective (side_label_eq B hq (eq.symm ▸ hr)),rfl⟩

theorem gap_interval_unique {q r : Side B} {t s : ℝ}
    (ht : t ∈ Icc (finish B q) (L.nextTime q)) (hs : s ∈ Icc (finish B r) (L.nextTime r))
    (h : rimParameter (owner B q) t = rimParameter (owner B r) s) : q = r ∧ t = s := by
  obtain ⟨u,hu,rfl⟩ := (L.gapTime_range q).symm ▸ ht
  obtain ⟨v,hv,rfl⟩ := (L.gapTime_range r).symm ▸ hs
  obtain ⟨rfl,rfl⟩ := L.closed_gap_unique hu hv h
  exact ⟨rfl,rfl⟩

theorem gap_intervals_disjoint :
    Pairwise fun q r : Side B => Disjoint (rimParameter (owner B q) '' Icc (finish B q) (L.nextTime q))
      (rimParameter (owner B r) '' Icc (finish B r) (L.nextTime r)) := by
  intro q r ne
  apply disjoint_left.mpr
  rintro _ ⟨t,ht,rfl⟩ ⟨s,hs,e⟩
  exact ne (L.gap_interval_unique ht hs e.symm).1

end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands.Listing
