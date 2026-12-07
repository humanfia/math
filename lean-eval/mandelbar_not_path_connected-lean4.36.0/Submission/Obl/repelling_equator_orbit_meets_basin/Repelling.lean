import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.Continuation
import Submission.Obl.parabolic_characteristic_component_properties

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties

lemma repelling_step {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    {ξ : ℂ} (hξ : ξ.re < -R - 2) :
    returnMap c (Ψ ξ) = Ψ (ξ + 1) := by
  have hξ' : (conj ξ + 1 / 2).re < -R - 1 := by
    simp only [add_re, conj_re, div_ofNat_re, one_re]
    linarith
  change (Tantibar c)^[10] (Ψ ξ) = _
  rw [show 10 = 5 + 5 from rfl, iterate_add_apply, he ξ (by linarith), he _ hξ']
  congr 1
  simp only [map_add, map_div₀, map_one, map_ofNat, conj_conj]
  ring

/-- The entire repelling parametrization, normalized by the supplied left half-plane. -/
noncomputable def repellingContinuation (c : ℂ) (Ψ : ℂ → ℂ) (R : ℝ) : ℂ → ℂ :=
  continuation (returnMap c) Ψ (-R - 2)

lemma repellingContinuation_differentiable {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2)) :
    Differentiable ℂ (repellingContinuation c Ψ R) :=
  continuation_differentiable (differentiable_returnMap c)
    (hΨ.mono (by intro ξ hξ; change ξ.re < -R - 2 at hξ; change ξ.re < -R; linarith))
    (fun _ hξ => repelling_step he hξ)

lemma repellingContinuation_step {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2)) (ξ : ℂ) :
    repellingContinuation c Ψ R (ξ + 1) = returnMap c (repellingContinuation c Ψ R ξ) :=
  continuation_step (fun _ hξ => repelling_step he hξ) ξ

/-- Integer translation of the continued parameter is forward iteration. -/
lemma repellingContinuation_add_nat {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2)) (ξ : ℂ) (n : ℕ) :
    repellingContinuation c Ψ R (ξ + n) =
      (Tantibar c)^[10 * n] (repellingContinuation c Ψ R ξ) := by
  rw [← returnMap_iterate]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, repellingContinuation_step he, ih,
      iterate_succ_apply']

lemma repellingContinuation_of_left {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    {ξ : ℂ} (hξ : ξ.re < -R - 2) : repellingContinuation c Ψ R ξ = Ψ ξ :=
  continuation_of_left (fun _ hξ => repelling_step he hξ) hξ

lemma repellingContinuation_real_representation {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (t A : ℝ) : ∃ x : ℝ, x < A ∧ x < -R - 2 ∧ ∃ n : ℕ,
      repellingContinuation c Ψ R t = (Tantibar c)^[10 * n] (Ψ (x : ℂ)) := by
  obtain ⟨x, hx, hxR, n, hn⟩ :=
    continuation_real_representation (fun _ hξ => repelling_step he hξ) t A
  exact ⟨x, hx, hxR, n, by simpa only [repellingContinuation, returnMap_iterate] using hn⟩

lemma norm_le_of_bounded_orbit {c w : ℂ}
    (hb : ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M) : ‖w‖ ≤ ‖c‖ + 2 := by
  obtain ⟨M, hM⟩ := hb
  by_contra hn
  obtain ⟨n, hnM⟩ := exists_nat_gt M
  have hg := linear_escape (lt_of_not_ge hn).le n
  have hb := hM n
  linarith [norm_nonneg w]

lemma repellingContinuation_real_bounded {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hb : ∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] (Ψ (x : ℂ))‖ ≤ M)
    (t : ℝ) : ∃ M : ℝ, ∀ n : ℕ,
      ‖(Tantibar c)^[n] (repellingContinuation c Ψ R t)‖ ≤ M := by
  obtain ⟨x, _, hx, k, hk⟩ := repellingContinuation_real_representation he t (-R - 2)
  obtain ⟨M, hM⟩ := hb x (by linarith)
  refine ⟨M, fun n => ?_⟩
  rw [hk, ← iterate_add_apply]
  exact hM _

lemma repellingContinuation_real_norm_le {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hb : ∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] (Ψ (x : ℂ))‖ ≤ M)
    (t : ℝ) : ‖repellingContinuation c Ψ R t‖ ≤ ‖c‖ + 2 :=
  norm_le_of_bounded_orbit (repellingContinuation_real_bounded he hb t)

/-- The requested orbit intersection is equivalent to an intersection of the entire real curve. -/
lemma real_intersection_iff {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {V : Set ℂ}
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2)) :
    (∃ t : ℝ, repellingContinuation c Ψ R t ∈ V) ↔
      ∃ x : ℝ, x < -R - 2 ∧ ∃ n : ℕ, (Tantibar c)^[10 * n] (Ψ (x : ℂ)) ∈ V := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨x, _, hx, n, hn⟩ := repellingContinuation_real_representation he t (-R - 2)
    exact ⟨x, hx, n, hn ▸ ht⟩
  · rintro ⟨x, hx, n, hn⟩
    refine ⟨x + n, ?_⟩
    have hx' : (((x + n : ℝ) : ℂ) - n).re < -R - 2 := by
      simpa using hx
    rw [repellingContinuation, continuation_eq (fun _ hξ => repelling_step he hξ) hx',
      returnMap_iterate]
    simpa using hn

end Submission.Obl.repelling_equator_orbit_meets_basin
