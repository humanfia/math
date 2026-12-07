import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.BypassChoice
import Submission.Obl.repelling_equator_orbit_meets_basin.ClosureBarrier
import Submission.Obl.repelling_equator_orbit_meets_basin.Phase

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties parabolic_basin_jordan_boundary

/-- Separation produces a regular even preparabolic access with one side outside
the closed characteristic basin. No prior Fatou intersection is required. -/
lemma transversal_preparabolic_of_separation {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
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
 :
    ∃ x₀ x₂ : ℝ, x₀ < -R - 2 ∧ x₂ < -R - 2 ∧ x₀ ≠ x₂ ∧ ∃ n : ℕ,
      (Tantibar c)^[2 * n] (Ψ (x₀ : ℂ)) = z ∧ ∀ t : ℝ, t ∈ uIcc x₀ x₂ → t ≠ x₀ →
        (Tantibar c)^[2 * n] (Ψ (t : ℂ)) ∉ closure (connectedComponentIn (interior
          {w : ℂ | Tendsto (fun k : ℕ => (Tantibar c)^[10 * k] w) atTop (𝓝 z)}) c) := by
  classical
  obtain ⟨n, A, B, d, D, hA, hB, hd, hland, hne, hDc, hD, hDK, hzD, hBD, hdD⟩ :=
    even_preparabolic_bypass_of_separation hi hz hper hd1 hd2 ht hΨ hiΨ he hΨt hb hsep
  let V : Set ℂ := connectedComponentIn (interior
    {w : ℂ | Tendsto (fun k : ℕ => (Tantibar c)^[10 * k] w) atTop (𝓝 z)}) c
  obtain ⟨W, rfl, hcV, hVo, hVc, hVb, hzfront, hVF⟩ :=
    Submission.parabolic_characteristic_component_properties c z hi hz hper hd1 hd2 ht
  have hVK : V ⊆ filledJulia c := by
    apply subset_trans (connectedComponentIn_subset _ _)
    apply subset_trans interior_subset
    rw [← basin_returnMap]
    exact fun _ hw => mem_filledJulia_of_mem_basin hw
  have hzV : z ∉ V := by
    simpa only [hVo.interior_eq] using hzfront.2
  let γ : ℝ → ℂ := fun s => (Tantibar c)^[2 * n] (Ψ (s : ℂ))
  have hseg : ∀ s ∈ uIcc A B, s < -R := by
    intro s hs
    have hmax := hs.2
    have : max A B < -R := max_lt (by linarith) (by linarith)
    exact hmax.trans_lt this
  have hop : IsOpen {ξ : ℂ | ξ.re < -R} := isOpen_lt continuous_re continuous_const
  have hγ : ContinuousOn γ (uIcc A B) := by
    intro s hs
    apply (parabolic_basin_jordan_boundary.continuous_tantibar c |>.iterate (2 * n)).continuousAt.comp_continuousWithinAt
    exact (hΨ.continuousOn.continuousAt (hop.mem_nhds (hseg s hs))).comp_continuousWithinAt
      continuous_ofReal.continuousWithinAt
  have hγK : ∀ s ∈ uIcc A B, γ s ∈ filledJulia c := by
    intro s hs
    exact iterate_mem_filledJulia (hb s (hseg s hs)) _
  have hside : ∀ s ∈ uIcc A B, s ≠ A → γ s ∉ closure V :=
    access_segment_avoids_basin_closure hVc hVK hzV hγ hγK hland hne hD hDK hzD hBD hdD
      (fun C hCK hCc hdC hUC => hsep C hCK hCc (by simpa only [V, ← basin_returnMap] using hUC)
        ⟨d, hd, hdC⟩)
  have hAB : A ≠ B := by
    intro heq
    apply hzD
    rw [← hland, heq]
    exact hBD
  exact ⟨A, B, hA, hB, hAB, n, hland, hside⟩

end Submission.Obl.repelling_equator_orbit_meets_basin
