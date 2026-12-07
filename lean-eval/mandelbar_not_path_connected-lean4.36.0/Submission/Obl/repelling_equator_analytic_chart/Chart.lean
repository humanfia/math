import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.repelling_equator_analytic_chart.Regularity

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Straightening and analytic continuation of the repelling equator

This module isolates the analytic argument after a pre-parabolic landing point
and accumulating common points of the two real arcs have been supplied.
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_analytic_chart

lemma repelling_real_tendsto {Ψ : ℂ → ℂ} {R : ℝ} {z : ℂ}
    (hΨ : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z)) :
    Tendsto (fun x : ℝ => Ψ (x : ℂ)) atBot (𝓝 z) := by
  apply hΨ.comp
  apply tendsto_inf.2
  constructor
  · rw [← Metric.cobounded_eq_cocompact]
    apply tendsto_norm_atTop_iff_cobounded.mp
    have hneg : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
    exact tendsto_atTop_mono (fun x => by simpa using neg_le_abs x) hneg
  · apply tendsto_principal.2
    simpa only [mem_ofPred_eq, Complex.ofReal_re] using eventually_lt_atBot (-R)

lemma exists_analytic_inverse_chart {E : ℂ → ℂ} {a : ℝ} {z : ℂ}
    (hE : AnalyticAt ℂ E (a : ℂ)) (hd : deriv E (a : ℂ) ≠ 0)
    (hz : E (a : ℂ) = z) :
    ∃ σ : ℂ → ℂ, AnalyticAt ℂ σ z ∧ deriv σ z ≠ 0 ∧ σ z = a ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t - a| < ε → σ (E (t : ℂ)) = t := by
  let σ := hE.hasStrictDerivAt.localInverse E (deriv E (a : ℂ)) (a : ℂ) hd
  have hσ : AnalyticAt ℂ σ z := hz ▸ hE.analyticAt_localInverse hd
  have hσderiv : deriv σ z = (deriv E (a : ℂ))⁻¹ := by
    rw [← hz]
    exact (hE.hasStrictDerivAt.to_localInverse hd).hasDerivAt.deriv
  have hσz : σ z = a := by
    rw [← hz]
    exact HasStrictFDerivAt.localInverse_apply_image ..
  have hleft : ∀ᶠ w in 𝓝 (a : ℂ), σ (E w) = w :=
    hE.hasStrictDerivAt.eventually_left_inverse hd
  obtain ⟨ε, hε, heq⟩ := Metric.eventually_nhds_iff.mp hleft
  refine ⟨σ, hσ, by rw [hσderiv]; exact inv_ne_zero hd, hσz, ε, hε, ?_⟩
  intro t ht
  apply heq
  simpa only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using ht

lemma analyticAt_im_restriction {F : ℂ → ℂ} {a : ℝ}
    (hF : AnalyticAt ℂ F (a : ℂ)) :
    AnalyticAt ℝ (fun x : ℝ => (F (x : ℂ)).im) a := by
  exact (Complex.imCLM.analyticAt _).comp
    ((hF.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt _))

lemma real_tail_of_accumulating_intersections {E Ψ σ : ℂ → ℂ}
    {a R ε : ℝ} {z : ℂ}
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hσ : AnalyticAt ℂ σ z)
    (hleft : ∀ t : ℝ, |t - a| < ε → σ (E (t : ℂ)) = t)
    (hacc : ∀ B : ℝ, ∃ b : ℝ, b < B ∧
      ∃ᶠ (x : ℝ) in 𝓝[≠] b, ∃ t : ℝ, |t - a| < ε ∧ Ψ (x : ℂ) = E (t : ℂ)) :
    ∃ x₀ : ℝ, x₀ < -R ∧ ∀ x : ℝ, x < x₀ → (σ (Ψ (x : ℂ))).im = 0 := by
  have ht := repelling_real_tendsto hΨt
  obtain ⟨B, hB⟩ := eventually_atBot.mp (ht.eventually hσ.eventually_analyticAt)
  let x₀ := min B (-R) - 1
  have hcut : x₀ < -R := by dsimp [x₀]; linarith [min_le_right B (-R)]
  have hcutB : x₀ < B := by dsimp [x₀]; linarith [min_le_left B (-R)]
  have ho : IsOpen {ξ : ℂ | ξ.re < -R} :=
    isOpen_lt Complex.continuous_re continuous_const
  have ha : AnalyticOnNhd ℝ (fun x : ℝ => (σ (Ψ (x : ℂ))).im) (Iio x₀) := by
    intro x hx
    apply analyticAt_im_restriction (F := σ ∘ Ψ)
    exact (hB x (le_of_lt (hx.trans hcutB))).comp
      (hΨ.analyticAt (ho.mem_nhds (hx.trans hcut)))
  obtain ⟨b, hb, hfreq⟩ := hacc x₀
  have hzero : ∃ᶠ (x : ℝ) in 𝓝[≠] b, (σ (Ψ (x : ℂ))).im = 0 := by
    apply hfreq.mono
    rintro x ⟨t, ht, hxt⟩
    rw [hxt, hleft t ht, Complex.ofReal_im]
  have hident := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_Iio hb hzero
  exact ⟨x₀, hcut, fun x hx => hident hx⟩

/-- A geometric witness stated entirely in terms of the two parametrized arcs:
arbitrarily small pieces of the arc landing at `z` have nonisolated intersections
with every sufficiently far end of the repelling equator. -/
def AccumulatingArcOverlap (E Ψ : ℂ → ℂ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ b : ℝ, b < B ∧
    ∃ᶠ (x : ℝ) in 𝓝[≠] b, ∃ t : ℝ, |t - a| < ε ∧ Ψ (x : ℂ) = E (t : ℂ)

lemma chart_of_preparabolic_accumulation {c z : ℂ} {Ψ : ℂ → ℂ} {R a : ℝ} {m : ℕ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (ha : a < -R) (hland : (Tantibar c)^[2 * m] (Ψ (a : ℂ)) = z)
    (hoverlap : AccumulatingArcOverlap (fun ξ => (Tantibar c)^[2 * m] (Ψ ξ)) Ψ a) :
    ∃ σ : ℂ → ℂ, AnalyticAt ℂ σ z ∧ deriv σ z ≠ 0 ∧
      ∃ x₀ : ℝ, x₀ < -R ∧ ∀ x : ℝ, x < x₀ → (σ (Ψ (x : ℂ))).im = 0 := by
  obtain ⟨hE, hd⟩ := preparabolic_equator_regular hinj hz hΨ hΨi ha hland
  obtain ⟨σ, hσ, hσd, -, ε, hε, hleft⟩ := exists_analytic_inverse_chart hE hd hland
  exact ⟨σ, hσ, hσd,
    real_tail_of_accumulating_intersections
      (E := fun ξ => (Tantibar c)^[2 * m] (Ψ ξ)) (a := a) (ε := ε)
      hΨ hΨt hσ hleft (hoverlap ε hε)⟩

end Submission.Obl.repelling_equator_analytic_chart
