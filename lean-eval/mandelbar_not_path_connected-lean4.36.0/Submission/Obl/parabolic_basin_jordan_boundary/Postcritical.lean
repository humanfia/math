import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.FilledJulia

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_jordan_boundary

lemma mem_filledJulia_of_mem_basin {c z w : ℂ}
    (hw : w ∈ parabolic_characteristic_component_properties.basin
      (parabolic_characteristic_component_properties.returnMap c) z) :
    w ∈ filledJulia c := by
  refine ⟨‖c‖ + 2, fun j => ?_⟩
  apply parabolic_characteristic_component_properties.norm_le_of_mem_basin
    (z := (Tantibar c)^[j] z)
  have ht := (((continuous_tantibar c).iterate j).tendsto z).comp hw
  exact ht.congr fun n =>
    ((Commute.iterate_iterate_self (Tantibar c) j 10).iterate_right n) w

lemma mapsTo_interior_filledJulia (c : ℂ) (j : ℕ) :
    MapsTo ((Tantibar c)^[j]) (interior (filledJulia c)) (interior (filledJulia c)) :=
  parabolic_characteristic_component_properties.mapsTo_interior_of_mapsTo
    (parabolic_characteristic_component_properties.isOpenMap_iterate
      (parabolic_characteristic_component_properties.isOpenMap_tantibar c) j)
    (fun _ hw => iterate_mem_filledJulia hw j)

lemma criticalTail_subset_interior_filledJulia {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    criticalTail c ⊆ interior (filledJulia c) := by
  have hcB := parabolic_characteristic_component_properties.critical_value_mem_interior
    hinj hfix hd hd2 ht
  have hcK : c ∈ interior (filledJulia c) :=
    interior_mono (fun _ hw => mem_filledJulia_of_mem_basin hw) hcB
  rintro _ ⟨n, rfl⟩
  exact mapsTo_interior_filledJulia c n hcK

lemma closure_criticalTail_inter_frontier_subset_cycle {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    closure (criticalTail c) ∩ frontier (filledJulia c) ⊆ markedCycle c z := by
  rintro w ⟨hw, hwJ⟩
  rw [closure_criticalTail ht] at hw
  rcases hw with hw | hw
  · exact (hwJ.2 (criticalTail_subset_interior_filledJulia hinj hfix hd hd2 ht hw)).elim
  · exact hw

/-- Positive forward images of critical points of the holomorphic second iterate. -/
def postcriticalOrbit (c : ℂ) : Set ℂ :=
  {v | ∃ w : ℂ, deriv ((Tantibar c)^[2]) w = 0 ∧
    ∃ n : ℕ, 0 < n ∧ v = (Tantibar c)^[2 * n] w}

lemma postcriticalOrbit_subset_criticalTail (c : ℂ) :
    postcriticalOrbit c ⊆ criticalTail c := by
  rintro v ⟨w, hw, n, hn, rfl⟩
  obtain ⟨j, hj, hj0⟩ := critical_even_iterate_hits_zero (n := 1) hw
  have hjn : j + 1 ≤ 2 * n := by omega
  refine ⟨2 * n - (j + 1), ?_⟩
  have hc : (Tantibar c)^[j + 1] w = c := by
    rw [Function.iterate_succ_apply', hj0]
    simp [Tantibar]
  change (Tantibar c)^[2 * n - (j + 1)] c = (Tantibar c)^[2 * n] w
  calc
    _ = (Tantibar c)^[2 * n - (j + 1)] ((Tantibar c)^[j + 1] w) :=
      congrArg ((Tantibar c)^[2 * n - (j + 1)]) hc.symm
    _ = _ := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjn]

lemma finite_postcritical_frontier {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    (closure (postcriticalOrbit c) ∩ frontier (filledJulia c)).Finite := by
  apply (finite_range (fun i : Fin 5 => (Tantibar c)^[i.val] z)).subset
  exact (Set.inter_subset_inter_left _ (closure_mono (postcriticalOrbit_subset_criticalTail c))).trans
    (closure_criticalTail_inter_frontier_subset_cycle hinj hfix hd hd2 ht)

end Submission.Obl.parabolic_basin_jordan_boundary
