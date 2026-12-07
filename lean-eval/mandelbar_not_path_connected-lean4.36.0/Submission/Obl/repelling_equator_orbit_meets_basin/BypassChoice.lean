import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.BypassExistence
import Submission.Obl.equator_julia_point_separates_forward_image.Repelling

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties parabolic_basin_jordan_boundary

/-- Separation gives the preparabolic bypass whether or not the final orbit
intersection has already occurred. -/
lemma even_preparabolic_bypass_of_separation {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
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
    ∃ n : ℕ, ∃ A B d : ℝ, ∃ D : Set ℂ,
      A < -R - 2 ∧ B < -R - 2 ∧ d < -R ∧
      (Tantibar c)^[2 * n] (Ψ (A : ℂ)) = z ∧
      (∀ s ∈ uIcc A B, s ≠ A → (Tantibar c)^[2 * n] (Ψ (s : ℂ)) ≠ z) ∧
      IsCompact D ∧ IsPreconnected D ∧ D ⊆ filledJulia c ∧ z ∉ D ∧
      (Tantibar c)^[2 * n] (Ψ (B : ℂ)) ∈ D ∧ Ψ (d : ℂ) ∈ D := by
  classical
  by_cases hgoal : ∃ x : ℝ, x < -R - 2 ∧ ∃ k : ℕ, (Tantibar c)^[10 * k] (Ψ (x : ℂ)) ∈
      connectedComponentIn (interior
        {w : ℂ | Tendsto (fun k : ℕ => (Tantibar c)^[10 * k] w) atTop (𝓝 z)}) c
  · let γ : ℝ → ℂ := fun s => repellingContinuation c Ψ R s
    have hγ : Continuous γ :=
      (repellingContinuation_differentiable hΨ he).continuous.comp continuous_ofReal
    have hγK (s : ℝ) : γ s ∈ filledJulia c := repellingContinuation_real_bounded he hb s
    obtain ⟨t, htU⟩ := (real_intersection_iff he).mpr hgoal
    have hEd : γ (-R - 3) = Ψ ((-R - 3 : ℝ) : ℂ) :=
      repellingContinuation_of_left he (by change -R - 3 < -R - 2; linarith)
    have hland : ∃ t : ℝ, γ t = z := by
      apply hsep (range γ) (by rintro _ ⟨s, rfl⟩; exact hγK s)
        (isConnected_range hγ).isPreconnected
        ⟨γ t, mem_range_self t, by simpa only [basin_returnMap] using htU⟩
        ⟨-R - 3, by linarith, hEd ▸ mem_range_self (-R - 3)⟩
    let S : Set ℝ := {s | γ s = z}
    have hSc : IsClosed S := isClosed_eq hγ continuous_const
    have hSb : BddBelow S := by
      refine ⟨-R - 2, fun s hs => ?_⟩
      by_contra hle
      have hslt : s < -R - 2 := lt_of_not_ge hle
      have hs' : Ψ (s : ℂ) = z := by
        rw [← repellingContinuation_of_left he hslt]
        exact hs
      exact equator_julia_point_separates_forward_image.repelling_ne_limit hΨ hiΨ hΨt
        (by change s < -R; linarith) hs'
    let a := sInf S
    have ha : γ a = z := hSc.csInf_mem hland hSb
    have hbefore : ∀ s < a, γ s ≠ z := by
      intro s hs heq
      exact (not_le_of_gt hs) (csInf_le hSb heq)
    let b : ℝ := min (a - 1) (-R - 3)
    have hba : b < a := (min_le_left _ _).trans_lt (by linarith)
    have hbR : b < -R - 2 := (min_le_right _ _).trans_lt (by linarith)
    have hEb : γ b = Ψ (b : ℂ) := repellingContinuation_of_left he hbR
    let D : Set ℂ := {Ψ (b : ℂ)}
    have hbD : (Tantibar c)^[2 * 0] (repellingContinuation c Ψ R b) ∈ D := by
      change γ b = Ψ (b : ℂ)
      exact hEb
    obtain ⟨m, A, B, hA, hB, hland, hne, hBD⟩ :=
      shift_even_access_to_left he (m := 0) (by simpa using ha) hba
        (by simpa using hbefore) hbD
    refine ⟨m, A, B, b, D, hA, hB, by linarith, hland, hne,
      isCompact_singleton, isPreconnected_singleton, ?_, ?_, hBD, mem_singleton _⟩
    · exact singleton_subset_iff.mpr (hb b (by linarith))
    · intro hzD
      have hzb : z = Ψ (b : ℂ) := hzD
      exact hbefore b hba (hEb.trans hzb.symm)
  · exact even_preparabolic_bypass_of_no_tenth_return hi hz hper hd1 hd2 ht hΨ hiΨ he hΨt hb hsep hgoal

end Submission.Obl.repelling_equator_orbit_meets_basin
