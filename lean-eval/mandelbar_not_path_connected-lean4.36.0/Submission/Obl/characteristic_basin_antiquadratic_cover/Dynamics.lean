import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_properties.Dynamics

open Set Filter Topology Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.characteristic_basin_antiquadratic_cover

open parabolic_characteristic_component_properties

/-- A nonempty invariant subset identifies the component preserved by the odd return.
The subset itself need not be connected. -/
theorem firstReturn_mapsTo {c z : ℂ} {U P : Set ℂ}
    (hfix : (Tantibar c)^[5] z = z)
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) c)
    (hP : P.Nonempty) (hPU : P ⊆ U) (hTP : MapsTo ((Tantibar c)^[5]) P P) :
    MapsTo ((Tantibar c)^[5]) U U := by
  obtain ⟨w, hw⟩ := hP
  have hwU : w ∈ connectedComponentIn (interior (basin (returnMap c) z)) c :=
    hU ▸ hPU hw
  have hUw : U = connectedComponentIn (interior (basin (returnMap c) z)) w :=
    hU.trans (connectedComponentIn_eq hwU)
  rw [hUw]
  apply mapsTo_component ((continuous_tantibar c).iterate 5) ?_
    (connectedComponentIn_subset _ _ hwU) ?_
  · exact mapsTo_interior_of_mapsTo (isOpenMap_iterate (isOpenMap_tantibar c) 5)
      (mapsTo_basin_of_commute ((continuous_tantibar c).iterate 5)
        (Commute.iterate_iterate_self (Tantibar c) 5 10) hfix)
  · exact hUw ▸ hPU (hTP hw)

/-- Iteration transports a parabolic basin to the corresponding phase of the cycle. -/
theorem iterate_mapsTo_basin (c z : ℂ) (j : ℕ) :
    MapsTo ((Tantibar c)^[j]) (basin (returnMap c) z)
      (basin (returnMap c) ((Tantibar c)^[j] z)) := by
  intro w hw
  have ht := (((continuous_tantibar c).iterate j).tendsto z).comp hw
  exact ht.congr fun n =>
    ((Commute.iterate_iterate_self (Tantibar c) j 10).iterate_right n) w

/-- Distinct limits give disjoint basins for the same map. -/
theorem disjoint_basins {F : ℂ → ℂ} {z v : ℂ} (hzv : z ≠ v) :
    Disjoint (basin F z) (basin F v) := by
  apply Set.disjoint_left.mpr
  intro w hwz hwv
  exact hzv (tendsto_nhds_unique hwz hwv)

/-- None of the four other phases meets the characteristic component. -/
theorem disjoint_first_phases {c z : ℂ} {U : Set ℂ}
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hU : U ⊆ basin (returnMap c) z) {j : ℕ} (hj : 0 < j) (hj5 : j < 5) :
    Disjoint U (((Tantibar c)^[j]) '' U) := by
  apply (disjoint_basins (hper j hj hj5).symm).mono hU
  rintro _ ⟨w, hw, rfl⟩
  exact iterate_mapsTo_basin c z j (hU hw)

/-- The only critical value is absent from the four other phases. -/
theorem critical_value_not_mem_phase {c z : ℂ} {U : Set ℂ}
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hU : U ⊆ basin (returnMap c) z) (hc : c ∈ U)
    {j : ℕ} (hj : 0 < j) (hj5 : j < 5) :
    c ∉ ((Tantibar c)^[j]) '' U :=
  Set.disjoint_left.mp (disjoint_first_phases hper hU hj hj5) hc

end Submission.Obl.characteristic_basin_antiquadratic_cover
