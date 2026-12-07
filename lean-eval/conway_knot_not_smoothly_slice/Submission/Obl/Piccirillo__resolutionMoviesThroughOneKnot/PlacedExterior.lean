-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/PlacedExterior.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.ClosedGaps
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Geometry.PolygonalExterior

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands.Listing

open Set Function LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open Piccirillo__polygonalClosureOfBoundaryClass
open Piccirillo__inscribedPolygonRoundings (period period_pos)
open PolyhedralWindows PolygonalArcs

noncomputable section

variable {d : ℕ} {B : Presentation d} (L : Listing B)

theorem physical_gap (q : Side B) : RimGap B (owner B q) (finish B q) (L.nextTime q) := by
  have first (r : Side B) :
      orientedParam (backward B r.1 r.2) 0 = sideLevel (!(exitsHigh B r.1 r.2)) := by
    change orientedParam (backward B r.1 r.2) 0 = sideLevel (!!(backward B r.1 r.2))
    cases backward B r.1 r.2 <;> norm_num [orientedParam,sideLevel]
  have last (r : Side B) :
      orientedParam (backward B r.1 r.2) 1 = sideLevel (exitsHigh B r.1 r.2) := by
    change orientedParam (backward B r.1 r.2) 1 = sideLevel (!(backward B r.1 r.2))
    cases backward B r.1 r.2 <;> norm_num [orientedParam,sideLevel]
  refine ⟨⟨q.1,q.2,?_⟩,⟨(L.successor q).1,(L.successor q).2,?_⟩,fun _ h => L.open_gap_off_band h⟩
  · rw [← last]
    exact (clock_eq B q (by simp : (1:ℝ) ∈ Icc 0 1)).symm
  · rw [← first,L.nextTime_value]
    exact (clock_eq B _ (by simp : (0:ℝ) ∈ Icc 0 1)).symm

/-- One ambient isotopy places every point of every strip and simultaneously
subdivides each oriented exterior of the actual resolution system into
straight edges. Both the bands and the gaps retain their original clocks. -/
theorem polygonal_windows (r : Fin B.bands → Bool) :
    ∃ H : TopAmbientIsotopy,
      (∀ i, ∀ p ∈ strip, H.H 1 (B.spatial (B.band i p)) = window i (r i) p) ∧
      ∀ q : Side B, Nonempty (Chain (finish B q*period) (L.nextTime q*period)
        (fun t => H.H 1 (B.spatial (rimParameter (owner B q) (t/period))))) :=
  polygonal_exterior B r (owner B) (finish B) L.nextTime L.finish_lt_nextTime
    (fun q => (L.nextTime_le_period q).trans_lt (add_lt_add_left ((L.base_le_start q).trans_lt (start_lt_finish B q)) 1))
    L.physical_gap L.gap_intervals_disjoint

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands.Listing
