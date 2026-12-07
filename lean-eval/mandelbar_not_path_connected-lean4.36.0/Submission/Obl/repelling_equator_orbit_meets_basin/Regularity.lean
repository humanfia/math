import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.Curve
import Submission.LeanPool.RiemannMappingTheorem.DerivInj

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties normalized_fatou_coordinates_five

/-- A point mapping to the parabolic cycle cannot encounter a critical point. -/
lemma return_preimage_regular {c z w : ℂ} {n : ℕ}
    (hi : Function.Injective (fun k : ℕ => (Tantibar c)^[k] 0))
    (hz : (Tantibar c)^[5] z = z) (hw : (returnMap c)^[n] w = z) :
    deriv ((returnMap c)^[n]) w ≠ 0 := by
  intro hd
  obtain ⟨k, hk, hkd⟩ := critical_of_iterate (differentiable_returnMap c) n w hd
  obtain ⟨j, hj, hj0⟩ := critical_returnMap_hits_zero hkd
  have hk0 : (Tantibar c)^[10 * k + j] w = 0 := by
    rw [Nat.add_comm, iterate_add_apply, ← returnMap_iterate]
    exact hj0
  have hlen : 10 * k + j + 1 ≤ 10 * n := by omega
  have hland : (Tantibar c)^[10 * n - (10 * k + j)] 0 = z := by
    rw [← hk0, ← iterate_add_apply, Nat.sub_add_cancel (by omega), ← returnMap_iterate]
    exact hw
  apply iterate_c_ne hi hz (10 * n - (10 * k + j) - 1)
  have hzero : Tantibar c 0 = c := by simp [Tantibar]
  calc
    (Tantibar c)^[10 * n - (10 * k + j) - 1] c =
        (Tantibar c)^[10 * n - (10 * k + j) - 1 + 1] 0 := by
      rw [iterate_succ_apply, hzero]
    _ = z := by
      convert hland using 1
      congr 1
      omega

/-- Every preimage of the parabolic point under the entire continuation is regular. -/
lemma repellingContinuation_regular_over_limit {c z ξ : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hi : Function.Injective (fun k : ℕ => (Tantibar c)^[k] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hiΨ : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hξ : repellingContinuation c Ψ R ξ = z) :
    deriv (repellingContinuation c Ψ R) ξ ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_translate_left (-R - 2) ξ
  have hnR : (ξ - n).re < -R := by linarith
  have hop : IsOpen {ξ : ℂ | ξ.re < -R} := isOpen_lt continuous_re continuous_const
  have hdΨ := hΨ.differentiableAt (hop.mem_nhds hnR)
  have hdΨne : deriv Ψ (ξ - n) ≠ 0 := deriv_ne_zero_of_inj hop hΨ hiΨ hnR
  have hFn : (returnMap c)^[n] (Ψ (ξ - n)) = z := by
    rw [← continuation_eq (fun _ hξ => repelling_step he hξ) hn]
    exact hξ
  have hdFn := return_preimage_regular hi hz hFn
  have hEq : repellingContinuation c Ψ R =ᶠ[𝓝 ξ]
      (fun w : ℂ => (returnMap c)^[n] (Ψ (w - n))) := by
    have hnear : ∀ᶠ w : ℂ in 𝓝 ξ, (w - n).re < -R - 2 :=
      (isOpen_lt (continuous_re.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds hn
    filter_upwards [hnear] with w hw
    exact continuation_eq (fun _ hξ => repelling_step he hξ) hw
  have hD : HasDerivAt (fun w : ℂ => (returnMap c)^[n] (Ψ (w - n)))
      (deriv ((returnMap c)^[n]) (Ψ (ξ - n)) * deriv Ψ (ξ - n)) ξ := by
    convert (((differentiable_returnMap c).iterate n _).hasDerivAt).comp ξ
      (hdΨ.hasDerivAt.comp ξ ((hasDerivAt_id ξ).sub_const (n : ℂ))) using 1 <;> simp [Function.comp_def]
  rw [hEq.deriv_eq, hD.deriv]
  exact mul_ne_zero hdFn hdΨne

end Submission.Obl.repelling_equator_orbit_meets_basin
