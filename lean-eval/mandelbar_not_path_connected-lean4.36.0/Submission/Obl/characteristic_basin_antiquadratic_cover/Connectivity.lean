import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_basin_antiquadratic_cover.Petal

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.characteristic_basin_antiquadratic_cover

open parabolic_characteristic_component_properties
open normalized_fatou_coordinates_five marked_parabolic_fatou_reflection

/-- The characteristic parabolic basin is exhausted by simply connected preimage components. -/
theorem characteristic_basin_simplyConnected {c z : ℂ} {U : Set ℂ}
    (hz : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) c)
    (hc : c ∈ U) (hUo : IsOpen U) (hUc : IsConnected U) (hne : U ≠ univ)
    (hzU : z ∈ frontier U) (hmap : MapsTo (returnMap c) U U) :
    IsSimplyConnected U := by
  obtain ⟨a, s, e, R1, C, ha, hg⟩ := exists_normalized_infinity hz hd1 hd2
  obtain ⟨K, R, hgood⟩ := hg.exists_good
  obtain ⟨P, hPo, hPsc, hPm, hPt, hPa⟩ :=
    reciprocal_halfplane_petal ha hz (fun _ => rfl) (hgood R le_rfl)
  have hF : (fun w => (Tantibar c)^[5] ((Tantibar c)^[5] w)) = returnMap c := by
    funext w
    rfl
  rw [hF] at hPm hPt hPa
  have hUs : U ⊆ basin (returnMap c) z := by
    rw [hU]
    exact (connectedComponentIn_subset _ _).trans interior_subset
  have habs : ∀ w ∈ U, ∃ n : ℕ, (returnMap c)^[n] w ∈ P := by
    intro w hw
    apply hPa w (hUs hw)
    intro n
    rw [returnMap_iterate]
    exact basin_orbit_ne hUo hzU hmap hw n
  have hPU : P ⊆ U := by
    apply petal_subset_component (by simpa only [basin_returnMap] using hU) hPo
      hPsc.isPathConnected.isConnected.isPreconnected
    · intro w hw
      simpa only [returnMap_iterate] using hPt w hw
    · obtain ⟨n, hn⟩ := habs c hc
      exact ⟨(returnMap c)^[n] c, hn, hmap.iterate n hc⟩
  exact basin_simplyConnected_of_absorbing_petal hU hUo hUc hne hPo hPsc hPU hPm habs

end Submission.Obl.characteristic_basin_antiquadratic_cover
