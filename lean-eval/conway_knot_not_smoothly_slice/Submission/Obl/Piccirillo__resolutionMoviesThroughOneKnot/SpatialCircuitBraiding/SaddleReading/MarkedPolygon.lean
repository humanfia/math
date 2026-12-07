-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/MarkedPolygon.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleReading/MarkedPolygon.lean.
-- From this LOT tree, o011/x0019, MarkedPolygon.lean at ae59e0d (x0085).
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
import Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.WordLoops

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.WordTraces

open Submission.Lib.BraidBands Submission.Lib.RibbonBoundary
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

/-- Every marked disk-valued configuration loop with a specified word class
has the oriented polygonal closure of that word. -/
theorem polygon_of_wordClass {n : ℕ} (A : Submission.Lib.DiskMeridians.PositiveLoops n)
    (hn : 0 < n) {w : List ℤ} (hw : WordValid n w) {K : Submission.Lib.DiskMeridians.Conf n}
    (tail : Path (Submission.Lib.DiskMeridians.standardConf n) K) (p : Path K K)
    (hp : Submission.Lib.ClosedBraidTrace.InDisk p)
    (word : Submission.Lib.DiskMeridians.loopValue ((tail.trans p).trans tail.symm) = A.wordClass w) :
    LinkIsotopic (Submission.Lib.ClosedBraidTrace.component p)
      (Submission.Lib.OrientedBraidClosure.component ⟨n,w⟩) := by
  obtain ⟨c,L,access,r,hc,hr,pages,wordClass⟩ := exists_polygon_pages A w hw
  apply (linkIsotopic_of_marked_loops tail access hp hr (word.trans wordClass)).trans
  by_cases h : w = []
  · subst w
    exact empty_oriented_circuits hc pages
  · exact nonempty_oriented_circuits w hn hw h hc hr pages

end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.WordTraces
