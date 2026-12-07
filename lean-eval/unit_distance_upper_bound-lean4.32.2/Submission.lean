import ChallengeDeps
import Submission.SectorEndpointAssembly
import Submission.SectorOnWalkCornerMatches

open LeanEval.Combinatorics
open scoped Classical

namespace Submission

theorem unit_distance_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
        (unitDist P : ℝ) ≤ C * (P.card : ℝ) ^ ((4 : ℝ) / 3) := by
  exact
    Submission.SectorBoundaryTransportAssembly.unit_distance_upper_bound_of_endpoint_and_onWalk_data
      Submission.SectorEndpointAssembly.allFundamentalEndpointCornerTransports
      Submission.SectorOnWalkCornerMatches.allFundamentalOnWalkCornerMatches

end Submission
