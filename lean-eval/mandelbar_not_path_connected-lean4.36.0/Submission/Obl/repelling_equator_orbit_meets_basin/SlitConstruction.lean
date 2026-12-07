import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.CriticalCut
import Submission.Obl.repelling_equator_orbit_meets_basin.AttachedCut
import Submission.Obl.repelling_equator_orbit_meets_basin.ExternalLanding
import Submission.Obl.parabolic_basin_jordan_boundary.JuliaAssembly
import Submission.Obl.parabolic_basin_jordan_boundary.ContinuumExpansion

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties parabolic_basin_jordan_boundary
open jordan_biholomorph_uniform_continuity

/-- The critical orbit can be connected to infinity without meeting the Julia
set away from the marked parabolic cycle. -/
lemma exists_critical_orbit_cut {c z : ℂ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    ∃ T : Set ℂ, IsClosed T ∧ IsConnected T ∧ Bornology.IsBounded Tᶜ ∧
      criticalTail c ⊆ T ∧ T ∩ frontier (filledJulia c) ⊆ markedCycle c z := by
  obtain ⟨A, hAc, hAconn, hzA, hcritA, hAU⟩ := critical_return_compact_cut hi hz hper hd1 hd2 ht
  let B (j : Fin 10) := (Tantibar c)^[j.val] '' A
  let p (j : Fin 10) := (Tantibar c)^[j.val] z
  have hpS (j : Fin 10) : p j ∈ markedCycle c z :=
    ⟨⟨j.val % 5, Nat.mod_lt _ (by norm_num)⟩, (show IsPeriodicPt (Tantibar c) 5 z from hz).iterate_mod_apply _⟩
  have hBJ (j : Fin 10) : B j ∩ frontier (filledJulia c) ⊆ markedCycle c z := by
    rintro w ⟨⟨u, hu, rfl⟩, hwJ⟩
    rcases hAU hu with rfl | huU
    · exact hpS j
    · have huK : u ∈ interior (filledJulia c) := interior_mono
        (fun _ hw => mem_filledJulia_of_mem_basin hw) (connectedComponentIn_subset _ _ huU)
      exact False.elim (hwJ.2 (mapsTo_interior_filledJulia c j.val huK))
  have hPB : criticalTail c ⊆ ⋃ j, B j := by
    rintro _ ⟨n, rfl⟩
    refine mem_iUnion.mpr ⟨⟨n % 10, Nat.mod_lt _ (by norm_num)⟩,
      (Tantibar c)^[10 * (n / 10)] c, hcritA _, ?_⟩
    rw [← iterate_add_apply]
    congr 1
    change n % 10 + 10 * (n / 10) = n
    omega
  have hfix10 : returnMap c z = z := by
    change (Tantibar c)^[10] z = z
    rw [show 10 = 5 + 5 by norm_num, iterate_add_apply, hz, hz]
  have hzJ := parabolic_mem_frontier_filledJulia hfix10 hd1 hd2
  have hpJ (j : Fin 10) : p j ∈ frontier (filledJulia c) :=
    (iterate_mem_frontier_filledJulia_iff c z j.val).mpr hzJ
  obtain ⟨F, hFc, hFK, hFs, hFf, hFn, hFfar⟩ := exists_external_chart hi hz hper hd1 hd2 ht
  have hland := uniform_ray_landing hFc hFK hFf hFn
    (parabolic_pullbacks_shrink hi hz hper hd1 hd2 ht)
    (offcycle_pullbacks_shrink hi hz hper hd1 hd2 ht)
  have haccess (j : Fin 10) : ∃ C : Set ℂ, IsCompact C ∧ IsConnected C ∧ p j ∈ C ∧
      (∃ q ∈ C, q ∉ filledJulia c) ∧ C ∩ filledJulia c ⊆ {p j} := by
    obtain ⟨ξ, hξ, hξt⟩ := exists_radial_limit_at_frontier (isClosed_filledJulia c)
      hFc hFs hFfar hland (hpJ j)
    exact compact_access_of_radial_limit hFc hFK hξ hξt
  have hdomain : {ζ : ℂ | 1 < ‖ζ‖} = (closedBall (0 : ℂ) 1)ᶜ := by
    ext ζ
    simp
  have houtside : IsConnected (filledJulia c)ᶜ := by
    have himage : F '' {ζ : ℂ | 1 < ‖ζ‖} = (filledJulia c)ᶜ :=
      subset_antisymm hFK.image_subset hFs
    rw [← himage]
    exact (hdomain.symm ▸ (isPathConnected_compl_closedBall (0 : ℂ) 1).isConnected).image F hFc
  exact closed_cut_of_finite_attachments (isCompact_filledJulia c) houtside B p
    (fun j => hAc.image ((parabolic_basin_jordan_boundary.continuous_tantibar c).iterate j.val))
    (fun j => hAconn.image _ ((parabolic_basin_jordan_boundary.continuous_tantibar c).iterate j.val).continuousOn)
    (fun j => mem_image_of_mem _ hzA) hpS hBJ hPB haccess

end Submission.Obl.repelling_equator_orbit_meets_basin
