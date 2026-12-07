import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.QuadraticNormalization

open Set Filter Function Topology Metric

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- Normalization preserves the image neighborhood filter. This identifies
image germs without choosing a defining equation or a representative disk. -/
theorem QuadraticPairNormalization.map_nhds_eq {p q : ℂ → ℂ} {z : ℂ}
    (M : QuadraticPairNormalization p q z) :
    Filter.map (fun w => (p w, q w)) (𝓝 z) =
      Filter.map (fun t => (M.first t, M.second t)) (𝓝 (0 : ℂ)) := by
  have hm0 : M.ramification ≠ 0 := by
    have := M.ramification_one_or_two
    omega
  have hlim : Tendsto (fun w : ℂ => M.coordinate w ^ M.ramification) (𝓝 z) (𝓝 0) := by
    simpa only [Pi.pow_def, M.coordinate_zero, zero_pow hm0] using
      ((M.coordinate.continuousAt M.mem_source).pow M.ramification).tendsto
  ext A
  change (fun w => (p w, q w)) ⁻¹' A ∈ 𝓝 z ↔
    (fun t => (M.first t, M.second t)) ⁻¹' A ∈ 𝓝 (0 : ℂ)
  constructor
  · intro hA
    obtain ⟨W, r, hWo, hzW, hWA, hr, hrR, hP, hsurj⟩ := M.exists_disk_lift hA
    apply mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) hr)
    intro t ht
    obtain ⟨w, hw, hwt⟩ := hsurj t ht
    have hAw := (hWA hw).1
    change (p w, q w) ∈ A at hAw
    change (M.first t, M.second t) ∈ A
    rwa [(hP w hw).1, (hP w hw).2, hwt] at hAw
  · intro hA
    filter_upwards [hlim.eventually hA, M.parametrizes] with w hw he
    change (p w, q w) ∈ A
    rw [he.1, he.2]
    exact hw

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
