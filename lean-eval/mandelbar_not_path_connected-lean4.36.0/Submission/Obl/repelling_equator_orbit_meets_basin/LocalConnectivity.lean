import Submission.Port.RealIrreducible
import Submission.Obl.equator_julia_point_separates_forward_image.LocalConnectivity

open Set Filter Topology Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_basin_jordan_boundary

lemma locallyConnected_filledJulia {c z : ℂ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    LocallyConnectedSpace (filledJulia c) :=
  equator_julia_point_separates_forward_image.locallyConnectedSpace_filled hi hz hper hd1 hd2 ht

end Submission.Obl.repelling_equator_orbit_meets_basin
