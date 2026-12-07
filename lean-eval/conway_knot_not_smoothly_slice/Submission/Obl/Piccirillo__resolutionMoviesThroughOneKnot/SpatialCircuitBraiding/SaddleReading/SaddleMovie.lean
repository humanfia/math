-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/SaddleMovie.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleReading/SaddleMovie.lean.
-- From this LOT tree, o011/x0019, SaddleMovie.lean at ae59e0d (x0085).
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleSites
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.MarkedPolygon

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleSites

open Submission.Lib.DiskMeridians Submission.Lib.BraidBands Submission.Lib.RibbonBoundary
open Submission.Lib.RibbonPresentation Submission.Lib.ClosedBraidTrace
open Submission.Obl.Piccirillo__halfTwistOfBranchMeridian
open Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.WordTraces (polygon_of_wordClass)

/-- The two oriented spatial braids of a saddle, including their common exterior
strands, have polygonal diagrams related by a movie costing exactly one band. -/
theorem saddle_movie {m : ℕ} {x y : ExchangeSite (Fin m)} (s : Path x y) (rev : Bool)
    (outside : Path (exchangeBase y) (exchangeBase x)) (tail : Path (standardConf _) (exchangeBase x))
    (hs : InDisk ((smooth s).trans outside)) (hc : InDisk ((switched s rev).trans outside)) :
    ∃ (w : List ℤ) (B : Band), WordValid (m+2) w ∧ B.Valid (m+2) ∧
      Movie ⟨m+2,w⟩ ⟨m+2,B.word++w⟩ 1 ∧
      LinkIsotopic (component ((smooth s).trans outside))
        (Submission.Lib.OrientedBraidClosure.component ⟨m+2,w⟩) ∧
      LinkIsotopic (component ((switched s rev).trans outside))
        (Submission.Lib.OrientedBraidClosure.component ⟨m+2,B.word++w⟩) := by
  let A := Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.displayedLoops (m+2)
  have hn : 0 < m+2 := by omega
  obtain ⟨w,B,hw,hB,ew,eb⟩ := saddle_words s rev outside tail
  exact ⟨w,B,hw,hB,by simpa using insert_band hn B hB [] w (wordValid_nil _) hw,
    polygon_of_wordClass A hn hw tail _ hs ew,
    polygon_of_wordClass A hn (wordValid_append.mpr ⟨band_word_valid.mpr hB,hw⟩) tail _ hc eb⟩

end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleSites
