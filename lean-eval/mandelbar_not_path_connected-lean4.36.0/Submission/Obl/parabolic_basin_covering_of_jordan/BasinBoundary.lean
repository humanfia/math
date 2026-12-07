import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_covering_of_jordan.Postcritical
import Submission.Obl.parabolic_boundary_conjugacy_germs.CircleSeparation

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_covering_of_jordan

open parabolic_characteristic_component_properties

/-- A component of one attracting basin cannot meet the interior of any other
attracting basin at its boundary. -/
lemma frontier_disjoint_interior_basin {F : ℂ → ℂ} {z t a w : ℂ}
    (hw : w ∈ frontier (connectedComponentIn (interior (basin F z)) a)) :
    w ∉ interior (basin F t) := by
  intro hwt
  obtain ⟨v, hvt, hvU⟩ := mem_closure_iff_nhds.mp hw.1 _ (isOpen_interior.mem_nhds hwt)
  have hvz := interior_subset (connectedComponentIn_subset _ _ hvU)
  have he : t = z := tendsto_nhds_unique (interior_subset hvt) hvz
  subst t
  exact parabolic_boundary_conjugacy_germs.frontier_component_subset isOpen_interior a hw hwt

/-- An open commuting map carries the interior of a basin into the basin
interior for the image limit. -/
lemma mapsTo_interior_basin_image {F T : ℂ → ℂ} {z : ℂ}
    (hT : Continuous T) (hTo : IsOpenMap T) (hcomm : Function.Commute T F) :
    MapsTo T (interior (basin F z)) (interior (basin F (T z))) := by
  have hsub : T '' interior (basin F z) ⊆ basin F (T z) := by
    rintro _ ⟨v, hv, rfl⟩
    have hh := (hT.tendsto z).comp (interior_subset hv)
    exact hh.congr fun n => (hcomm.iterate_right n) v
  intro w hw
  exact (interior_maximal hsub (hTo _ isOpen_interior)) (mem_image_of_mem T hw)

lemma critical_orbit_not_mem_frontier {c z : ℂ}
    (hc : c ∈ interior (basin (returnMap c) z)) (j : ℕ) :
    (Tantibar c)^[j] c ∉ frontier (connectedComponentIn (interior (basin (returnMap c) z)) c) := by
  intro hj
  apply frontier_disjoint_interior_basin hj
  exact mapsTo_interior_basin_image (F := returnMap c) (z := z) ((continuous_tantibar c).iterate j)
    (isOpenMap_iterate (isOpenMap_tantibar c) j)
    (Commute.iterate_iterate_self (Tantibar c) j 10) hc

end Submission.Obl.parabolic_basin_covering_of_jordan
