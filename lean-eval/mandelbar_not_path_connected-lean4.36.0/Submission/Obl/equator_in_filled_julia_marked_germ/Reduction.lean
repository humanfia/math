import Submission.Port.RealIrreducible
import Submission.Obl.equator_in_filled_julia_marked_germ.Dynamics
import Submission.Obl.equator_in_filled_julia_marked_germ.LocalReflection
import Submission.Obl.equator_in_filled_julia_marked_germ.Noncritical

open Filter Function
open LeanEval.ComplexAnalysis
open scoped Topology ComplexConjugate

namespace Submission.Obl.equator_in_filled_julia_marked_germ

/-- Only an analytic interpolant is needed: its value and nonsingular
derivative, as well as the conjugacy equation, follow from the orbit tail. -/
theorem marked_germ_of_analytic_interpolation (c z : ℂ) (h : ℂ → ℂ)
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (ha : AnalyticAt ℂ h z)
    (hm : ∀ᶠ n : ℕ in atTop,
      h ((Tantibar c)^[5 * n] c) = conj ((Tantibar c)^[5 * n] c)) :
    AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = conj z ∧
      (∀ᶠ w : ℂ in 𝓝 z,
        h ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (h w)) ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        h ((Tantibar c)^[5 * n] c) = conj ((Tantibar c)^[5 * n] c) := by
  have ht' : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall ?_⟩
    exact critical_five_subsequence_ne c z hi hz
  have hd := norm_deriv_eq_one_of_sequence ha.differentiableAt ht' hm
  refine ⟨ha, ?_, eq_conj_of_sequence ha.continuousAt ht hm,
    conjugates_of_marked_tail c z h hi hz ht ha hm, eventually_atTop.mp hm⟩
  intro he
  simp [he] at hd

/-- The local analytic part of the equator argument: it suffices to straighten
an analytic arc containing the tail of the critical orbit. -/
theorem marked_germ_of_real_chart (c z : ℂ) (σ : ℂ → ℂ)
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hσ : AnalyticAt ℂ σ z) (hσ' : deriv σ z ≠ 0)
    (hr : ∀ᶠ n : ℕ in atTop, (σ ((Tantibar c)^[5 * n] c)).im = 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = conj z ∧
      (∀ᶠ w : ℂ in 𝓝 z,
        h ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (h w)) ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        h ((Tantibar c)^[5 * n] c) = conj ((Tantibar c)^[5 * n] c) := by
  obtain ⟨h, ha, hd, hv, hm⟩ :=
    reflection_of_real_chart_on_sequence σ _ z hσ hσ' ht hr
  exact ⟨h, ha, hd, hv, conjugates_of_marked_tail c z h hi hz ht ha hm,
    eventually_atTop.mp hm⟩

/-- In the geometric construction, a forward image of an equator interval is
an analytic parametrization through `z`. It suffices that the critical orbit
tail lifts to real parameters converging to its regular base point. -/
theorem marked_germ_of_real_parameterization (c z : ℂ) (E : ℂ → ℂ)
    (a : ℝ) (t : ℕ → ℝ)
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hE : AnalyticAt ℂ E (a : ℂ)) (hE' : deriv E (a : ℂ) ≠ 0)
    (ha : E (a : ℂ) = z) (htt : Tendsto t atTop (𝓝 a))
    (hm : ∀ᶠ n : ℕ in atTop, (Tantibar c)^[5 * n] c = E (t n : ℂ)) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = conj z ∧
      (∀ᶠ w : ℂ in 𝓝 z,
        h ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (h w)) ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        h ((Tantibar c)^[5 * n] c) = conj ((Tantibar c)^[5 * n] c) := by
  obtain ⟨h, hh, hmark⟩ := analytic_interpolation_of_real_parameterization E a _ t hE hE' htt hm
  rw [ha] at hh
  exact ⟨h, marked_germ_of_analytic_interpolation c z h hi hz ht hh hmark⟩

/-- Reduction to the two geometric ingredients in the parabolic-tree proof:
a pre-parabolic point on the equator and real lifts of the critical orbit to
the resulting arc through `z`. -/
theorem marked_germ_of_equator_arc_lift (c z : ℂ) (Ψ : ℂ → ℂ) (R a : ℝ)
    (m : ℕ) (t : ℕ → ℝ)
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hΨ : Set.InjOn Ψ {ξ : ℂ | ξ.re < -R}) (ha : a < -R)
    (hpre : (Tantibar c)^[2 * m] (Ψ (a : ℂ)) = z)
    (htt : Tendsto t atTop (𝓝 a))
    (hm : ∀ᶠ n : ℕ in atTop,
      (Tantibar c)^[2 * m] (Ψ (t n : ℂ)) = (Tantibar c)^[5 * n] c) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = conj z ∧
      (∀ᶠ w : ℂ in 𝓝 z,
        h ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (h w)) ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        h ((Tantibar c)^[5 * n] c) = conj ((Tantibar c)^[5 * n] c) := by
  obtain ⟨hE, hE'⟩ := preparabolic_equator_regular c z Ψ R a hi hz hd hΨ ha m hpre
  exact marked_germ_of_real_parameterization c z (fun ξ => (Tantibar c)^[2 * m] (Ψ ξ))
    a t hi hz ht hE hE' hpre htt (hm.mono fun _ hn => hn.symm)

end Submission.Obl.equator_in_filled_julia_marked_germ
