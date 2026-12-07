-- The passage through polygon representatives follows o031/x0093 at 9b31dea,
-- Submission/Obl/Piccirillo__markovMovieOfClosureIsotopy.lean in this LOT tree.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Matching
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.MatchedTubes
import Submission.Obl.Piccirillo__matchProductTubesLocally
import Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid
import Submission.Obl.Piccirillo__localizeTopAmbientEndpoint
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap
import Submission.Obl.Piccirillo__markovChainOfOrientedTriangleMoves
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.SliceSwitchRanks

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening

open Submission.Piccirillo Submission.Lib.ArtinMarkov
open Submission.Lib.RibbonPresentation Submission.Lib.OrientedBraidClosure

/-- Compare two representatives by matching the marked solid tori, straightening away
from their cores, and passing between the rectangular diagrams of the resulting links. -/
theorem markov_of_open_approximation (approx : OpenApproximation) :
    ∀ a z : Diagram, a.Valid → z.Valid → Isotopic a z → Movie a z 0 := by
  rintro ⟨n, u⟩ ⟨m, v⟩ ha hz isotopy
  by_cases empty : u = [] ∧ v = []
  · obtain ⟨rfl, rfl⟩ := empty
    exact crossingless_movie ha.1 isotopy
  obtain ⟨L, hL, repL⟩ := orientedPolygonsOfValidBraid _ ha
  obtain ⟨M, hM, repM⟩ := orientedPolygonsOfValidBraid _ hz
  obtain ⟨H, hHM⟩ := carries_representatives repL repM isotopy
  obtain ⟨K, compactK, encloses⟩ := compact_enclosure hL.1
  obtain ⟨h, C, compactC, fixed, agrees⟩ := localizeTopAmbientEndpoint H K compactK
  obtain ⟨g, pl, carries⟩ := finitePL_of_matched_tubes matchProductTubesLocally
    fillModelSolidTorusBoundary approx L M h C hL hM compactC fixed
    (carriesLink_of_eqOn hHM agrees encloses)
  have moves := triangleMovesOfFinitePLLinkMap L M g hL hM pl carries
  exact movie_of_markovChain ha hz (markovChainOfOrientedTriangleMoves _ _ ha hz L M
    (show u ≠ [] ∨ v ≠ [] by tauto) hL hM repL repM moves)

/-- The PL approximation input is needed only to compare consecutive slice-disk
presentations. All band surgeries and their Lee-rank estimates are explicit. -/
theorem rankOne_of_open_approximation (approx : OpenApproximation) :
    ∀ b : Submission.Lib.BraidLee.KnotBraid,
      b.toPL.SmoothlySlice → Submission.Lib.BraidLee.rankAtOne b = 1 :=
  rankOne_of_markov (markov_of_open_approximation approx)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening
