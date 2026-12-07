-- Adapted from this LOT tree, o011/x0328 at 573ba9e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/PlacedExterior.lean.
-- Adapted from o108/x0322 964a44b, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/PlacedExterior.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.ClosedGaps
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Geometry.PolygonalExterior

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Listing

open Set Function LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open Piccirillo__polygonalClosureOfBoundaryClass
open Piccirillo__inscribedPolygonRoundings (period period_pos)
open PolyhedralWindows PolygonalArcs

noncomputable section

variable {d : ℕ} {B : Presentation d} (L : Listing B)

theorem gap_intervals_disjoint :
    Pairwise fun q r : Side B => Disjoint (rimParameter (owner B q) '' Icc (finish B q) (L.nextTime q))
      (rimParameter (owner B r) '' Icc (finish B r) (L.nextTime r)) := by
  have h (q : Side B) : L.gapPath q '' Icc 0 1 =
      rimParameter (owner B q) '' Icc (finish B q) (L.nextTime q) := by
    rw [← L.gapTime_range q,← image_comp]
    rfl
  simpa only [h] using L.closed_gaps_disjoint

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


end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Listing
