import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_attachment.InverseDerivative
import Submission.Obl.parabolic_characteristic_component_attachment.TwoIterateNormality
import Submission.Obl.parabolic_basin_covering_of_jordan.OrbitClosure

/-!
# Expansion away from the limiting parabolic cycle

Every forward image of the basin is a region of bounded iterates. The critical
orbit is therefore disjoint from the basin frontier. Its only possible
accumulation points there are on the limiting five-cycle, and the inverse
branch estimates give uniform expansion on compact sets avoiding that cycle.
-/

open Set Filter Topology Metric Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_characteristic_component_attachment

open parabolic_characteristic_component_properties

/-- Forward images of the canonical basin remain in the locally bounded locus,
including images under odd antiholomorphic iterates. -/
theorem forward_basin_image_subset_normality (c z b : ℂ) {U : Set ℂ}
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) b)
    (m : ℕ) : (Tantibar c)^[m] '' U ⊆ twoIterateNormalitySet c := by
  have hUo : IsOpen U := hU ▸ isOpen_interior.connectedComponentIn
  have hVo := isOpenMap_iterate (isOpenMap_tantibar c) m U hUo
  intro w hw
  refine ⟨(Tantibar c)^[m] '' U, hVo, hw, ?_⟩
  intro K hK
  refine ⟨closedBall 0 (‖c‖ + 2), isCompact_closedBall _ _, ?_⟩
  intro n v hv
  obtain ⟨u, hu, rfl⟩ := hK.1 hv
  rw [mem_closedBall_zero_iff]
  change ‖(Tantibar c)^[2 * n] ((Tantibar c)^[m] u)‖ ≤ _
  rw [← Function.iterate_add_apply]
  exact norm_tantibar_iterate_le_on_closure c z b hU (2 * n + m) (subset_closure hu)

/-- No finite forward critical-orbit point lies on the characteristic basin
frontier. This includes every phase, not only the return subsequence. -/
theorem critical_orbit_disjoint_frontier (c z : ℂ) {U : Set ℂ}
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) c)
    (hc : c ∈ U) :
    Disjoint (frontier U) (range (fun n : ℕ => (Tantibar c)^[n] c)) := by
  rw [disjoint_left]
  rintro w hw ⟨n, rfl⟩
  exact disjoint_left.mp (frontier_disjoint_twoIterateNormalitySet c z c hU) hw
    (forward_basin_image_subset_normality c z c hU n (mem_image_of_mem _ hc))

/-- The postcritical closure meets the frontier only on the limiting cycle. -/
theorem frontier_postcritical_subset_cycle (c z : ℂ) {U : Set ℂ}
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) c)
    (hc : c ∈ U)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    frontier U ∩ parabolic_basin_covering_of_jordan.postcritical c ⊆
      range (fun j : Fin 5 => (Tantibar c)^[j.val] z) := by
  intro w hw
  rcases parabolic_basin_covering_of_jordan.postcritical_subset_orbit_union_cycle ht hw.2
    with horbit | hcycle
  · exact (disjoint_left.mp (critical_orbit_disjoint_frontier c z hU hc) hw.1 horbit).elim
  · exact hcycle

/-- Arbitrarily large expansion holds uniformly on every compact part of the
basin frontier separated from the limiting parabolic cycle. -/
theorem return_deriv_expands_on_frontier_away_cycle (c z : ℂ) {U K : Set ℂ}
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) c)
    (hc : c ∈ U) (hUb : Bornology.IsBounded U)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hK : IsCompact K) (hKU : K ⊆ frontier U)
    (hKC : Disjoint K (range (fun j : Fin 5 => (Tantibar c)^[j.val] z)))
    {R : ℝ} (hR : 0 < R) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x ∈ closure U,
      (returnMap c)^[n] x ∈ K → R < ‖deriv ((returnMap c)^[n]) x‖ := by
  apply return_deriv_expands_off_closed_critical_set c z c hU hUb
    (P := parabolic_basin_covering_of_jordan.postcritical c) isClosed_closure
    (parabolic_basin_covering_of_jordan.parabolic_mem_postcritical ht) ?_ hK ?_ hR
  · intro m hm
    have he : (Tantibar c)^[m] 0 = (Tantibar c)^[m - 1] c := by
      rw [show m = (m - 1) + 1 from by omega, Function.iterate_succ_apply]
      simp only [Tantibar, map_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
      congr 1
    rw [he]
    exact subset_closure (mem_range_self (m - 1))
  · rw [disjoint_left]
    intro w hw hwP
    exact disjoint_left.mp hKC hw (frontier_postcritical_subset_cycle c z hU hc ht ⟨hKU hw, hwP⟩)

end Submission.Obl.parabolic_characteristic_component_attachment
