import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_basin_antiquadratic_cover

/-!
# A local disk-chart criterion for attachment

Only the two boundary limits at the distinguished point are needed. A
continuous extension of the chart to the whole boundary is not assumed.
The final theorem supplies the analytic disk chart for the canonical basin
using the accepted simple-connectivity result.
-/

open Set Filter Topology Metric Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_characteristic_component_attachment

/-- Two compatible boundary limits of a disk chart give connected open local
overlaps. The limits are taken only from the two open domains. -/
theorem attachment_of_chart_limits {U : Set ℂ} {z ξ : ℂ}
    (e : OpenPartialHomeomorph ℂ ℂ)
    (hs : e.source = U) (ht : e.target = ball (0 : ℂ) 1)
    (hξ : ξ ∈ closure (ball (0 : ℂ) 1))
    (he : Tendsto (fun w => e w) (𝓝[U] z) (𝓝 ξ))
    (hi : Tendsto (fun w => e.symm w) (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 z)) :
    ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set ℂ,
      IsOpen V ∧ IsConnected V ∧ V ⊆ U ∩ ball z r ∧ U ∩ ball z δ ⊆ V := by
  intro r hr
  obtain ⟨ε, hε, hεsub⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp
    (hi.eventually (ball_mem_nhds z hr))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp
    (he.eventually (ball_mem_nhds ξ hε))
  let W : Set ℂ := ball (0 : ℂ) 1 ∩ ball ξ ε
  have hWne : W.Nonempty := by
    obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.mp hξ ε hε
    exact ⟨w, hw, by simpa only [mem_ball, dist_comm] using hd⟩
  have hWsub : W ⊆ e.target := by
    rw [ht]
    exact inter_subset_left
  have hWc : IsConnected W :=
    ((convex_ball (0 : ℂ) 1).inter (convex_ball ξ ε)).isConnected hWne
  refine ⟨δ, hδ, e.symm '' W,
    e.isOpen_image_symm_of_subset_target (isOpen_ball.inter isOpen_ball) hWsub,
    hWc.image e.symm (e.symm.continuousOn.mono hWsub), ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨hs ▸ e.map_target (hWsub hw), hεsub ⟨hw.2, hw.1⟩⟩
  · intro w hw
    have hws : w ∈ e.source := hs.symm ▸ hw.1
    exact ⟨e w, ⟨ht ▸ e.map_source hws, hδsub ⟨hw.2, hw.1⟩⟩, e.left_inv hws⟩

/-- The canonical simple parabolic basin has an analytic disk chart. This
uses only accepted basin geometry; no boundary extension enters the proof. -/
theorem characteristic_basin_disc_chart {c z : ℂ} {U : Set ℂ}
    (hz : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hU : U = connectedComponentIn
      (interior {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w)
        atTop (𝓝 z)}) c)
    (hc : c ∈ U) (hUo : IsOpen U) (hUc : IsConnected U)
    (hUb : Bornology.IsBounded U) (hzU : z ∈ frontier U)
    (hmap : MapsTo ((Tantibar c)^[10]) U U) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      e.source = U ∧ e.target = ball (0 : ℂ) 1 ∧
      AnalyticOnNhd ℂ (fun w => e w) e.source ∧
      AnalyticOnNhd ℂ (fun w => e.symm w) e.target ∧ e c = 0 := by
  have hne : U ≠ univ := by
    intro he
    exact NormedSpace.unbounded_univ ℂ ℂ (he ▸ hUb)
  have hU' : U = connectedComponentIn
      (interior (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z)) c := by
    simpa only [parabolic_characteristic_component_properties.basin_returnMap] using hU
  have hsc := characteristic_basin_antiquadratic_cover.characteristic_basin_simplyConnected
    hz hd1 hd2 hU' hc hUo hUc hne hzU hmap
  exact characteristic_basin_antiquadratic_cover.normalized_analytic_disc_chart hUo hsc hne hc

end Submission.Obl.parabolic_characteristic_component_attachment
