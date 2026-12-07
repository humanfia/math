import Submission.Obl.Piccirillo__rankOneOfSliceBraid.BandSwitch
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.SpatialFusionMovies
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.RankMovies
import Submission.Obl.Piccirillo__leeRankBraidRelation

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid

open Lib.BraidLee Lib.RibbonPresentation Lib.OrientedBraidClosure
open LeanEval.KnotTheory

/-- Markov invariance supplies the changes of representative between consecutive
band surgeries on the slice disk. The surgeries themselves have exact cost one. -/
theorem rankOne_of_markov (markov : ∀ a z : Diagram, a.Valid → z.Valid → Isotopic a z → Movie a z 0)
    (b : KnotBraid) (hs : b.toPL.SmoothlySlice) : rankAtOne b = 1 := by
  obtain ⟨j,upper,lower⟩ := common_fusion_from_band_movies markov
    (fun _ _ _ => SpatialBands.actual_band_switch _) b hs
  exact rankOne_of_rank_movies Piccirillo.leeRankBraidRelation upper lower

end Submission.Obl.Piccirillo__rankOneOfSliceBraid
