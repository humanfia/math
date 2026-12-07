import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.DynamicalChain
import Submission.Obl.repelling_equator_orbit_meets_basin.ShiftAccess
import Submission.Obl.repelling_equator_orbit_meets_basin.LocalConnectivity

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties parabolic_basin_jordan_boundary

/-- If the required return has not already occurred, separation forces an even
preparabolic access with a compact bypass in the punctured filled Julia set. -/
lemma even_preparabolic_bypass_of_no_tenth_return {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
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
    (hsep : ∀ C : Set ℂ, C ⊆ filledJulia c → IsPreconnected C →
      (∃ w ∈ C, w ∈ connectedComponentIn (interior (basin (returnMap c) z)) c) →
      (∃ x : ℝ, x < -R ∧ Ψ (x : ℂ) ∈ C) → z ∈ C)
    (hnone : ¬ ∃ x : ℝ, x < -R - 2 ∧ ∃ k : ℕ, (Tantibar c)^[10 * k] (Ψ (x : ℂ)) ∈
      connectedComponentIn (interior
        {w : ℂ | Tendsto (fun k : ℕ => (Tantibar c)^[10 * k] w) atTop (𝓝 z)}) c) :
    ∃ n : ℕ, ∃ A B d : ℝ, ∃ D : Set ℂ,
      A < -R - 2 ∧ B < -R - 2 ∧ d < -R ∧
      (Tantibar c)^[2 * n] (Ψ (A : ℂ)) = z ∧
      (∀ s ∈ uIcc A B, s ≠ A → (Tantibar c)^[2 * n] (Ψ (s : ℂ)) ≠ z) ∧
      IsCompact D ∧ IsPreconnected D ∧ D ⊆ filledJulia c ∧ z ∉ D ∧
      (Tantibar c)^[2 * n] (Ψ (B : ℂ)) ∈ D ∧ Ψ (d : ℂ) ∈ D := by
  classical
  have hzero (s : ℝ) : repellingContinuation c Ψ R s ≠ z := by
    intro hs
    exact hnone (orbit_meets_basin_of_real_preparabolic hi hz hper hd1 hd2 ht hΨ hiΨ he ⟨s, hs⟩)
  obtain ⟨t, htint⟩ := real_continuation_meets_interior hi hz hper hd1 hd2 ht hΨ hiΨ he hΨt hb
  obtain ⟨n, hn⟩ := interior_eventually_even_characteristic hi hz hper hd1 hd2 ht htint
  have hwt := return_limit_of_even_entry hn
  have hm : (Tantibar c)^[8 * n] z ≠ z := by
    intro heq
    rw [heq] at hwt
    exact hnone (orbit_meets_basin_of_real_convergent hi hz hper hd1 hd2 ht hΨ hiΨ he ⟨t, hwt⟩)
  let d : ℝ := -R - 3
  have hd : d < -R - 2 := by dsimp [d]; linarith
  have hEd : repellingContinuation c Ψ R d = Ψ (d : ℂ) := repellingContinuation_of_left he hd
  have hlc := locallyConnected_filledJulia hi hz hper hd1 hd2 ht
  obtain ⟨k, hk0, hk4, a, b, ha, hba, hbefore, D, hDc, hD, hDK, hzD, hbD, hdD⟩ :=
    continuation_bypass_of_cycle_limit hi hz hper hd1 hd2 ht hΨ he hΨt hb hlc htint hwt hm hzero
      (d := d) (fun C hCK hCc hdC hUC => hsep C hCK hCc hUC
        ⟨d, by linarith, hEd ▸ hdC⟩)
  have harith : 8 * n * k = 2 * (4 * n * k) := by ring
  rw [harith] at ha hbefore hbD
  obtain ⟨m, A, B, hA, hB, hland, hne, hBD⟩ :=
    shift_even_access_to_left he ha hba hbefore hbD
  exact ⟨m, A, B, d, D, hA, hB, by linarith, hland, hne, hDc, hD, hDK, hzD,
    hBD, hEd ▸ hdD⟩

end Submission.Obl.repelling_equator_orbit_meets_basin
