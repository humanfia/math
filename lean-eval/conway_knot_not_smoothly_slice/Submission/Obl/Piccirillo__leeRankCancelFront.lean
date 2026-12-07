import Mathlib
import ChallengeDeps
import Submission.Lib.LeeMovieRank
import Submission.Lib.RibbonPresentation
import Submission.Obl.Piccirillo__leeRankCancelFront.Orientation
import Submission.Obl.Piccirillo__leeRankCancelFront.Vertical

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank Submission.Lib.LeeDigon
open Submission.Obl.Piccirillo__leeRankCrossingSmoothing
open Submission.Obl.Piccirillo__leeRankCancelFront

/-- Removing a leading inverse pair preserves both filtered orientation ranks. -/
theorem Submission.Piccirillo.leeRankCancelFront : ∀ (n : ℕ) (w : List ℤ) (g : ℤ),
    Submission.Lib.RibbonPresentation.Diagram.Valid ⟨n, w⟩ → 0 < g.natAbs → g.natAbs < n →
    ∀ (dual : Bool) (k : ℤ), Submission.Lib.LeeMovieRank.rank ⟨n, g :: (-g) :: w⟩ dual k =
      Submission.Lib.LeeMovieRank.rank ⟨n, w⟩ dual k := by
  intro n w g hd hpos hlt dual k
  let d : Diagram := ⟨n,g :: -g :: w⟩
  let B := Digon.front n w g hlt
  have hd' : d.Valid := by
    refine ⟨hd.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hpos,hlt⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · simpa using And.intro hpos hlt
    exact hd.2 _ hx
  have opp : oriented d B.second = !oriented d B.first := by
    change decide (-g < 0) = !decide (g < 0)
    have hn := Int.natAbs_pos.mp hpos
    rcases lt_or_gt_of_ne hn with h | h <;> simp [h, h.not_gt]
  let j : Crossing (eraseCrossing d B.first) := ⟨0, by change 0 < (-g :: w).length; simp⟩
  have hd'' : (eraseCrossing d B.first).Valid := by
    change (Diagram.mk n (-g :: w)).Valid
    refine ⟨hd.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simpa using And.intro hpos hlt
    exact hd.2 _ hx
  exact (rank_vertical B hd' opp dual k).trans
    (vertical_rank_erased B (by change 1 < (g :: -g :: w).length; simp) j rfl hd' opp hd'' dual k)
