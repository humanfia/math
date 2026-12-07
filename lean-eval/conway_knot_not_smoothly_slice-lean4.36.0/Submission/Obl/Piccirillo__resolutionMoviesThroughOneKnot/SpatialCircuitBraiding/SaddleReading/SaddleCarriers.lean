-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/SaddleCarriers.lean.
-- The saddle carriers are adapted from o011/x0019 f299c70,
-- Piccirillo__commonFusionOfSliceBraid/SaddleShoulders.lean and ResolvedMovie.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm

open Set LeanEval.KnotTheory
open scoped unitInterval
noncomputable section

/-- The portions of the four fixed spokes lying between the small angular
window and their marked outer tips. The outer radii are independently chosen. -/
def shoulders (q : ℝ) (a b : Bool → ℝ) : Set R3 :=
  (⋃ i, (fun r : ℝ => tilt.H 1 (r • input i)) '' Icc (inRadius q i) (a i)) ∪
  (⋃ j, (fun r : ℝ => tilt.H 1 (r • output j)) '' Icc (outRadius q) (b j))

def chordPair (q : ℝ) (sw : Bool) : Set R3 :=
  ⋃ i : Bool, range (fun h : I => point q i (if sw then !i else i) h)

/-- The resolved point set before the common page-preserving projectivity.
C is the braided exterior away from the four short protected spokes. -/
def resolution (C : Set R3) (q : ℝ) (a b : Bool → ℝ) (sw : Bool) : Set R3 :=
  (C ∪ shoulders q a b) ∪ chordPair q sw

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
