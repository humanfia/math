import Submission.Port.RealIrreducible
import Submission.Obl.equator_julia_point_separates_forward_image.Basic
import Submission.Obl.parabolic_basin_jordan_boundary.JuliaAssembly
import Submission.Obl.parabolic_basin_jordan_boundary.FrontierConnectivity

namespace Submission.Obl.equator_julia_point_separates_forward_image

open Set Filter Topology Metric
open LeanEval.ComplexAnalysis

/-- The accepted uniform local connectivity of the Julia frontier gives local
connectivity of the filled set, including its bounded interior components. -/
lemma locallyConnectedSpace_filled {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    LocallyConnectedSpace (filled c) := by
  apply parabolic_basin_jordan_boundary.locallyConnectedSpace_of_locallyConnected_frontier
    (isCompact_filled c)
  apply parabolic_basin_jordan_boundary.locallyConnectedSpace_of_ambient_connected_neighborhoods
  intro x hx ε hε
  obtain ⟨ρ, hρ, hΛ⟩ :=
    (parabolic_basin_jordan_boundary.julia_frontier_ulc hinj hfix hper hd hd2 ht).2
      (ε / 2) (half_pos hε)
  obtain ⟨Λ, hΛJ, _, hΛc, hΛin, hΛout⟩ := hΛ x hx
  refine ⟨ρ, hρ, Λ, hΛc, ?_, ?_⟩
  · intro y hy
    exact ⟨hΛJ hy, closedBall_subset_ball (by linarith : ε / 2 < ε) (hΛout hy)⟩
  · intro y hy
    exact hΛin ⟨hy.1, ball_subset_closedBall hy.2⟩

end Submission.Obl.equator_julia_point_separates_forward_image
