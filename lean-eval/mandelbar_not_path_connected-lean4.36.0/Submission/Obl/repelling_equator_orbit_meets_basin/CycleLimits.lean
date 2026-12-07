import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.EvenIntersection

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties parabolic_basin_jordan_boundary

/-- An even entry into the characteristic basin determines the limiting phase
of the original return orbit. -/
lemma return_limit_of_even_entry {c z w : ℂ} {n : ℕ}
    (hn : (Tantibar c)^[2 * n] w ∈
      connectedComponentIn (interior (basin (returnMap c) z)) c) :
    Tendsto (fun j : ℕ => (Tantibar c)^[10 * j] w) atTop
      (𝓝 ((Tantibar c)^[8 * n] z)) := by
  have ht : Tendsto (fun j : ℕ => (Tantibar c)^[10 * j]
      ((Tantibar c)^[2 * n] w)) atTop (𝓝 z) := by
    simpa only [basin, returnMap_iterate, Set.mem_ofPred_eq] using interior_subset (connectedComponentIn_subset _ _ hn)
  have hh := (((parabolic_basin_jordan_boundary.continuous_tantibar c).iterate (8 * n)).tendsto z).comp ht
  apply (tendsto_add_atTop_iff_nat n).mp
  convert hh using 1
  ext j
  dsimp only [Function.comp_apply]
  rw [← iterate_add_apply, ← iterate_add_apply]
  congr 1
  omega

lemma prime_five_cycle_iterate_ne {c z : ℂ} {m k : ℕ}
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hm : (Tantibar c)^[m] z ≠ z) (hk0 : 0 < k) (hk5 : k < 5) :
    (Tantibar c)^[m * k] z ≠ z := by
  have hperiod : IsPeriodicPt (Tantibar c) 5 z := hz
  have hm0 : m % 5 ≠ 0 := by
    intro he
    apply hm
    rw [← hperiod.iterate_mod_apply m, he, iterate_zero_apply]
  have hr0 : 0 < (m * k) % 5 := by
    interval_cases k <;> omega
  rw [← hperiod.iterate_mod_apply (m * k)]
  exact hper _ hr0 (Nat.mod_lt _ (by norm_num))

/-- The two successive marked phases occur as closure endpoints of every
translated even image of a bounded real continuation. -/
lemma continuation_phase_closure {c z : ℂ} {Ψ : ℂ → ℂ} {R t : ℝ} {m k : ℕ}
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    (hw : Tendsto (fun j : ℕ => (Tantibar c)^[10 * j]
      (repellingContinuation c Ψ R t)) atTop (𝓝 ((Tantibar c)^[m] z))) :
    (Tantibar c)^[m * (k + 1)] z ∈
      closure (range (fun s : ℝ => (Tantibar c)^[m * k] (repellingContinuation c Ψ R s))) := by
  have hh := (((parabolic_basin_jordan_boundary.continuous_tantibar c).iterate (m * k)).tendsto
    ((Tantibar c)^[m] z)).comp hw
  rw [← iterate_add_apply, ← Nat.mul_succ] at hh
  apply mem_closure_of_tendsto hh
  apply Eventually.of_forall
  intro j
  refine ⟨t + j, ?_⟩
  dsimp only [Function.comp_apply]
  rw [ofReal_add, ofReal_natCast, repellingContinuation_add_nat he]

end Submission.Obl.repelling_equator_orbit_meets_basin
