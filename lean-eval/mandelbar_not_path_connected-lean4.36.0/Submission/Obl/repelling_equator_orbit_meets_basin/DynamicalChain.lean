import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.CycleLimits
import Submission.Obl.repelling_equator_orbit_meets_basin.PhaseChain

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties parabolic_basin_jordan_boundary

/-- The five marked phases turn a nontrivial limiting phase into a first
preparabolic access joined to the original continuation by a compact bypass. -/
lemma continuation_bypass_of_cycle_limit {c z : ℂ} {Ψ : ℂ → ℂ} {R t d : ℝ} {m : ℕ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hb : ∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ,
      ‖(Tantibar c)^[n] (Ψ (x : ℂ))‖ ≤ M)
    (hlc : LocallyConnectedSpace (filledJulia c))
    (hw : repellingContinuation c Ψ R t ∈ interior (filledJulia c))
    (hwt : Tendsto (fun n : ℕ => (Tantibar c)^[10 * n]
      (repellingContinuation c Ψ R t)) atTop (𝓝 ((Tantibar c)^[m] z)))
    (hm : (Tantibar c)^[m] z ≠ z)
    (hzero : ∀ s : ℝ, repellingContinuation c Ψ R s ≠ z)
    (hsep : ∀ C : Set ℂ, C ⊆ filledJulia c → IsPreconnected C →
      repellingContinuation c Ψ R d ∈ C →
      (∃ w ∈ C, w ∈ connectedComponentIn (interior (basin (returnMap c) z)) c) → z ∈ C) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 4 ∧ ∃ a b : ℝ,
      (Tantibar c)^[m * k] (repellingContinuation c Ψ R a) = z ∧ b < a ∧
      (∀ s < a, (Tantibar c)^[m * k] (repellingContinuation c Ψ R s) ≠ z) ∧
      ∃ D : Set ℂ, IsCompact D ∧ IsPreconnected D ∧ D ⊆ filledJulia c ∧ z ∉ D ∧
        (Tantibar c)^[m * k] (repellingContinuation c Ψ R b) ∈ D ∧
        repellingContinuation c Ψ R d ∈ D := by
  let E := repellingContinuation c Ψ R
  let γ : ℕ → ℝ → ℂ := fun k s => (Tantibar c)^[m * k] (E s)
  let p : ℕ → ℂ := fun k => (Tantibar c)^[m * k] z
  have hEc : Continuous (fun s : ℝ => E s) :=
    (repellingContinuation_differentiable hΨ he).continuous.comp continuous_ofReal
  have hγ (k : ℕ) : Continuous (γ k) :=
    ((parabolic_basin_jordan_boundary.continuous_tantibar c).iterate (m * k)).comp hEc
  have hγK (k : ℕ) (s : ℝ) : γ k s ∈ filledJulia c :=
    iterate_mem_filledJulia (repellingContinuation_real_bounded he hb s) _
  have hleft (k : ℕ) : Tendsto (γ k) atBot (𝓝 (p k)) :=
    (((parabolic_basin_jordan_boundary.continuous_tantibar c).iterate (m * k)).tendsto z).comp
      (repellingContinuation_left_limit he hΨt)
  have hright (k : ℕ) : p (k + 1) ∈ closure (range (γ k)) :=
    continuation_phase_closure he hwt
  have hfinal : ∃ s, γ 4 s ∈ connectedComponentIn (interior (basin (returnMap c) z)) c := by
    let v := γ 4 t
    have hp5 : (Tantibar c)^[m * 4] ((Tantibar c)^[m] z) = z := by
      rw [← iterate_add_apply, show m * 4 + m = 5 * m by omega]
      exact (show IsPeriodicPt (Tantibar c) 5 z from hz).mul_const m
    have hvt : Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] v) atTop (𝓝 z) := by
      have hh := (((parabolic_basin_jordan_boundary.continuous_tantibar c).iterate (m * 4)).tendsto
        ((Tantibar c)^[m] z)).comp hwt
      rw [hp5] at hh
      convert hh using 1
      ext n
      dsimp [v, γ]
      rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm]
    have hvint : v ∈ interior (filledJulia c) :=
      (iterate_mem_interior_filledJulia_iff c (E t) (m * 4)).mpr hw
    have hfix10 : returnMap c z = z :=
      (show IsPeriodicPt (Tantibar c) 5 z from hz).mul_const 2
    have hzJ := parabolic_mem_frontier_filledJulia hfix10 hd1 hd2
    have hvne : ∀ n : ℕ, (Tantibar c)^[10 * n] v ≠ z := by
      intro n hn
      apply hzJ.2
      rw [← hn]
      exact (iterate_mem_interior_filledJulia_iff c v (10 * n)).mpr hvint
    obtain ⟨n, hn⟩ :=
      (convergent_nonlanding_eventually_in_characteristic hi hz hper hd1 hd2 ht hvt hvne).exists
    refine ⟨t + n, ?_⟩
    have heq : (Tantibar c)^[10 * n] v = γ 4 (t + n) := by
      dsimp [v, γ, E]
      rw [ofReal_add, ofReal_natCast, repellingContinuation_add_nat he]
      exact (Commute.iterate_iterate_self (Tantibar c) (10 * n) (m * 4)) _
    exact heq ▸ hn
  exact phase_chain_first_landing (isCompact_filledJulia c) hlc (by norm_num : 0 < 4)
    (fun k _ => hγ k) (fun k _ => hγK k) (fun k _ => hleft k)
    (fun k _ => hright k)
    (fun k hk hk0 => prime_five_cycle_iterate_ne hz hper hm hk0 (by omega))
    (by simpa only [γ, Nat.mul_zero, iterate_zero_apply] using hzero)
    ⟨d, by simp [γ]⟩ hfinal hsep

end Submission.Obl.repelling_equator_orbit_meets_basin
