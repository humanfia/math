-- Adapted from this LOT tree, o011/x0328 at 573ba9e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/ResolvedMovie.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.SaddleReading.SaddleShoulders

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SaddleReading.SaddleGerm

open Function Set LeanEval.KnotTheory
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass (phaseCircle)
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.TubeCoords (planar)
open Submission.Lib.DiskMeridians Submission.Lib.BraidBands
open Submission.Lib.RibbonPresentation Submission.Lib.ClosedBraidTrace Submission.Lib.RibbonBoundary
open SaddleSites (periodicLoop)
open scoped unitInterval
noncomputable section

/-- The resolved point set before the common page-preserving projectivity.
C is the braided exterior away from the four short protected spokes. -/
def resolution (C : Set R3) (q : ℝ) (a b : Bool → ℝ) (sw : Bool) : Set R3 :=
  (C ∪ shoulders q a b) ∪ chordPair q sw

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SaddleReading.SaddleGerm
