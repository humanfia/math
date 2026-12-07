import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.SlitConstruction
import Submission.Obl.repelling_equator_orbit_meets_basin.CutDomains
import Submission.Obl.repelling_equator_orbit_meets_basin.SlitAssembly

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_basin_jordan_boundary

/-- The real continuation of a repelling equator contained in the filled Julia
set must meet its interior. -/
lemma real_continuation_meets_interior {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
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
      ‖(Tantibar c)^[n] (Ψ (x : ℂ))‖ ≤ M) :
    ∃ t : ℝ, repellingContinuation c Ψ R t ∈ interior (filledJulia c) := by
  apply real_continuation_meets_interior_of_slit_domain hi hz hper hd1 hd2 ht hΨ hiΨ he hΨt hb
  intro hJulia
  obtain ⟨T, hTclosed, hTconn, hTb, hcritT, hTJ⟩ := exists_critical_orbit_cut hi hz hper hd1 hd2 ht
  have hcycle := real_julia_continuation_avoids_cycle hi hz hper hd1 hd2 ht hΨ hiΨ he hJulia
  let C := range (fun t : ℝ => repellingContinuation c Ψ R t)
  have hC : IsConnected C := isConnected_range
    ((repellingContinuation_differentiable hΨ he).continuous.comp continuous_ofReal)
  have hCJ : C ⊆ frontier (filledJulia c) := by
    rintro _ ⟨t, rfl⟩
    exact hJulia t
  have hCS : Disjoint C (markedCycle c z) := by
    rw [disjoint_left]
    rintro _ ⟨t, rfl⟩ ht
    exact hcycle t ht
  obtain ⟨D, hDo, hDsc, hDb, hDP, hCD, hDJ⟩ :=
    inverse_domain_of_closed_cut hTclosed hTconn hTb hcritT hTJ hC hCJ hCS
  exact ⟨D, hDo, hDsc, hDb, hDP, fun t => hCD (mem_range_self t), hDJ⟩

/-- Every left equator tail contains a Fatou point. -/
lemma equator_meets_interior_arbitrarily_left {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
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
      ‖(Tantibar c)^[n] (Ψ (x : ℂ))‖ ≤ M) :
    ∀ A : ℝ, ∃ x : ℝ, x < A ∧ x < -R - 2 ∧ Ψ (x : ℂ) ∈ interior (filledJulia c) := by
  intro A
  obtain ⟨t, htint⟩ := real_continuation_meets_interior hi hz hper hd1 hd2 ht hΨ hiΨ he hΨt hb
  obtain ⟨x, hx, hxR, n, hn⟩ := repellingContinuation_real_representation he t A
  rw [hn] at htint
  exact ⟨x, hx, hxR, (iterate_mem_interior_filledJulia_iff c (Ψ (x : ℂ)) (10 * n)).mp htint⟩

end Submission.Obl.repelling_equator_orbit_meets_basin
