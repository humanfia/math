import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.SlitIsolation
import Submission.Obl.repelling_equator_orbit_meets_basin.CycleAvoidance

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties parabolic_basin_jordan_boundary

/-- A common critical-orbit inverse domain forces the real continuation to meet
the interior of the filled Julia set. -/
lemma real_continuation_meets_interior_of_slit_domain
    {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hiΨ : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hb : ∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ,
      ‖(Tantibar c)^[n] (Ψ (x : ℂ))‖ ≤ M)
    (hslit : (∀ t : ℝ, repellingContinuation c Ψ R t ∈ frontier (filledJulia c)) →
      ∃ D : Set ℂ, IsOpen D ∧ IsSimplyConnected D ∧ Bornology.IsBounded D ∧
        Disjoint D (criticalTail c) ∧
        (∀ t : ℝ, repellingContinuation c Ψ R t ∈ D) ∧
        frontier D ∩ frontier (filledJulia c) ⊆ markedCycle c z) :
    ∃ t : ℝ, repellingContinuation c Ψ R t ∈ interior (filledJulia c) := by
  by_contra hn
  push Not at hn
  have hJulia : ∀ t : ℝ, repellingContinuation c Ψ R t ∈ frontier (filledJulia c) := by
    intro t
    rw [frontier, (isClosed_filledJulia c).closure_eq]
    exact ⟨repellingContinuation_real_bounded he hb t, hn t⟩
  have hcycle := real_julia_continuation_avoids_cycle hi hz hper hd1 hd2 ht hΨ hiΨ he hJulia
  obtain ⟨D, hDo, hDc, hDb, hDP, hED, hboundary⟩ := hslit hJulia
  have houtside : (D ∩ (filledJulia c)ᶜ).Nonempty := by
    have h0 := hJulia 0
    have hne := mem_closure_iff_nhds.mp (frontier_subset_closure ((frontier_compl (filledJulia c)).symm ▸ h0)) D
      (hDo.mem_nhds (hED 0))
    simpa only [inter_comm] using hne
  have hproper : ∀ K : Set ℂ, IsCompact K → K ⊆ D →
      ∀ᶠ t : ℝ in atTop, repellingContinuation c Ψ R t ∉ K := by
    intro K hK hKD
    apply real_curve_escapes_compacts_of_inverse_shrinking
      ((repellingContinuation_differentiable hΨ he).continuous.comp continuous_ofReal)
      (repellingContinuation_left_limit he hΨt) _ hDo hDc.isPathConnected.isConnected.isPreconnected
      hDb houtside (hED 0) (inverse_on_real_continuation hΨ he hDo hDc hDP hED) hK hKD
    intro t ht
    apply hcycle t
    exact ht.symm ▸ Set.mem_range_self (f := fun j : Fin 5 => (Tantibar c)^[j.val] z) 0
  exact no_julia_curve_in_cycle_bounded_inverse_domain hz hd1 hd2 hJulia hcycle
    (fun t n => by
      rw [returnMap_iterate]
      simpa only [ofReal_add, ofReal_natCast] using
        (repellingContinuation_add_nat he (t : ℂ) n).symm)
    hDo hED hboundary hproper

end Submission.Obl.repelling_equator_orbit_meets_basin
