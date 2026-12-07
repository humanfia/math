import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_point_separates_basin_from_equator.CompactConnections
import Submission.Obl.parabolic_point_separates_basin_from_equator.Basic
import Submission.Obl.parabolic_basin_jordan_boundary.JuliaAssembly
import Submission.Obl.parabolic_basin_jordan_boundary.FrontierConnectivity

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_point_separates_basin_from_equator

lemma locallyConnectedSpace_filled {c z : ℂ}
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hp : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    LocallyConnectedSpace (filled c) := by
  obtain ⟨_, hJ⟩ := parabolic_basin_jordan_boundary.julia_frontier_ulc hi hz hp hd hd2 ht
  apply parabolic_basin_jordan_boundary.locallyConnectedSpace_of_locallyConnected_frontier
    (isCompact_filled c)
  apply parabolic_basin_jordan_boundary.locallyConnectedSpace_of_ambient_connected_neighborhoods
  intro x hx ε hε
  obtain ⟨δ, hδ, hΛ⟩ := hJ (ε / 2) (half_pos hε)
  obtain ⟨Λ, hΛJ, _, hΛc, hΛin, hΛout⟩ := hΛ x hx
  refine ⟨δ, hδ, Λ, hΛc, ?_, ?_⟩
  · intro w hw
    exact ⟨hΛJ hw, Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp (hΛout hw)).trans_lt (half_lt_self hε))⟩
  · intro w hw
    exact hΛin ⟨hw.1, Metric.mem_closedBall.mpr (Metric.mem_ball.mp hw.2).le⟩

end Submission.Obl.parabolic_point_separates_basin_from_equator
