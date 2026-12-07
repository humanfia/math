import Submission.Port.RealIrreducible
import Mathlib

open Filter Function
open scoped Topology ComplexConjugate

namespace Submission.Obl.equator_in_filled_julia_marked_germ

/-- Interpolation of conjugation on a convergent sequence forces the value at
its limit, provided the interpolant is continuous there. -/
lemma eq_conj_of_sequence {h : ℂ → ℂ} {u : ℕ → ℂ} {z : ℂ}
    (hh : ContinuousAt h z) (ht : Tendsto u atTop (𝓝 z))
    (hm : ∀ᶠ n : ℕ in atTop, h (u n) = conj (u n)) : h z = conj z := by
  apply tendsto_nhds_unique (hh.tendsto.comp ht)
  exact (Complex.continuous_conj.continuousAt.tendsto.comp ht).congr'
    (hm.mono fun _ hn => hn.symm)

/-- The derivative of any differentiable interpolation of conjugation on a
sequence accumulating at its base point has norm one. -/
lemma norm_deriv_eq_one_of_sequence {h : ℂ → ℂ} {u : ℕ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (ht : Tendsto u atTop (𝓝[≠] z))
    (hm : ∀ᶠ n : ℕ in atTop, h (u n) = conj (u n)) : ‖deriv h z‖ = 1 := by
  have hv := eq_conj_of_sequence hh.continuousAt
    (tendsto_nhdsWithin_iff.mp ht).1 hm
  have hl := (hh.hasDerivAt.tendsto_slope.comp ht).norm
  have he : ∀ᶠ n : ℕ in atTop, ‖slope h z (u n)‖ = 1 := by
    filter_upwards [hm, (tendsto_nhdsWithin_iff.mp ht).2] with n hn hne
    have hnez : u n - z ≠ 0 := sub_ne_zero.mpr hne
    rw [slope_def_field, hn, hv, ← map_sub, norm_div, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr hnez)]
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' (he.mono fun _ hn => hn.symm))

/-- Conjugate both the source and target of a holomorphic germ. -/
lemma analyticAt_conjugate {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => conj (f (conj w))) (conj z) := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝 (conj z)) (𝓝 z) := by
    simpa only [starRingEnd_apply, star_star] using
      (Complex.continuous_conj.continuousAt (x := conj z)).tendsto
  filter_upwards [ht.eventually hf.eventually_analyticAt] with w hw
  simpa only [starRingEnd_apply, star_star] using! hw.differentiableAt.conj_conj

/-- A holomorphic germ with real values on real points accumulating at its
real base point is a real germ. This is the analytic arc coincidence step. -/
theorem real_germ_of_real_sequence (f : ℂ → ℂ) (a : ℝ) (t : ℕ → ℝ)
    (hf : AnalyticAt ℂ f (a : ℂ)) (ht : Tendsto t atTop (𝓝 a))
    (hne : ∀ᶠ n : ℕ in atTop, t n ≠ a)
    (hr : ∀ᶠ n : ℕ in atTop, (f (t n : ℂ)).im = 0) :
    ∀ᶠ w : ℂ in 𝓝 (a : ℂ), f w = conj (f (conj w)) := by
  have hfc : AnalyticAt ℂ (fun w => conj (f (conj w))) (a : ℂ) := by
    simpa only [Complex.conj_ofReal] using analyticAt_conjugate hf
  apply (hf.frequently_eq_iff_eventually_eq hfc).mp
  have htt : Tendsto (fun n => (t n : ℂ)) atTop (𝓝[≠] (a : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp ht, ?_⟩
    filter_upwards [hne] with n hn
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_inj] using hn
  apply htt.frequently
  apply Eventually.frequently
  filter_upwards [hr] with n hn
  rw [Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr hn]

/-- Reflection in a nonsingular real analytic arc, followed by ordinary complex
conjugation, is holomorphic. This formulation uses a local straightening chart. -/
theorem local_reflection_of_real_chart (σ : ℂ → ℂ) (z : ℂ)
    (hσ : AnalyticAt ℂ σ z) (hσ' : deriv σ z ≠ 0) (hσz : (σ z).im = 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = conj z ∧
      ∀ᶠ w : ℂ in 𝓝 z, (σ w).im = 0 → h w = conj w := by
  let r := hσ.hasStrictDerivAt.localInverse σ (deriv σ z) z hσ'
  have hr : AnalyticAt ℂ r (σ z) := hσ.analyticAt_localInverse hσ'
  have hrz : r (σ z) = z := HasStrictFDerivAt.localInverse_apply_image ..
  have hr' : HasDerivAt r (deriv σ z)⁻¹ (σ z) :=
    (hσ.hasStrictDerivAt.to_localInverse hσ').hasDerivAt
  have hreal : conj (σ z) = σ z := Complex.conj_eq_iff_im.mpr hσz
  let h : ℂ → ℂ := fun w => conj (r (conj (σ w)))
  have hrc : AnalyticAt ℂ (fun w => conj (r (conj w))) (σ z) := by
    simpa only [hreal] using analyticAt_conjugate hr
  have hd : HasDerivAt h (conj ((deriv σ z)⁻¹) * deriv σ z) z := by
    have hrc' : HasDerivAt (fun w => conj (r (conj w)))
        (conj ((deriv σ z)⁻¹)) (σ z) := by
      simpa only [hreal] using! hr'.conj_conj
    exact hrc'.comp z hσ.differentiableAt.hasDerivAt
  refine ⟨h, hrc.comp hσ, ?_, ?_, ?_⟩
  · rw [hd.deriv]
    exact mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr (inv_ne_zero hσ')) hσ'
  · change conj (r (conj (σ z))) = conj z
    rw [hreal, hrz]
  · filter_upwards [hσ.hasStrictDerivAt.eventually_left_inverse hσ'] with w hw hwr
    change r (σ w) = w at hw
    change conj (r (conj (σ w))) = conj w
    rw [Complex.conj_eq_iff_im.mpr hwr, hw]

/-- A real chart containing the tail of a convergent sequence gives a holomorphic
germ agreeing with complex conjugation on that tail. -/
theorem reflection_of_real_chart_on_sequence (σ : ℂ → ℂ) (u : ℕ → ℂ) (z : ℂ)
    (hσ : AnalyticAt ℂ σ z) (hσ' : deriv σ z ≠ 0)
    (ht : Tendsto u atTop (𝓝 z))
    (hr : ∀ᶠ n : ℕ in atTop, (σ (u n)).im = 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = conj z ∧
      ∀ᶠ n : ℕ in atTop, h (u n) = conj (u n) := by
  have hσz : (σ z).im = 0 := by
    have hl := Complex.continuous_im.continuousAt.tendsto.comp
      (hσ.continuousAt.tendsto.comp ht)
    exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' (hr.mono fun _ hn => hn.symm))
  obtain ⟨h, ha, hd, hz, he⟩ := local_reflection_of_real_chart σ z hσ hσ' hσz
  refine ⟨h, ha, hd, hz, ?_⟩
  filter_upwards [ht.eventually he, hr] with n hn hnr using hn hnr

/-- The parametrized form of the reflection construction. Real parameters
converging to a regular point of an analytic curve carry a conjugation germ. -/
theorem analytic_interpolation_of_real_parameterization
    (E : ℂ → ℂ) (a : ℝ) (u : ℕ → ℂ) (t : ℕ → ℝ)
    (hE : AnalyticAt ℂ E (a : ℂ)) (hE' : deriv E (a : ℂ) ≠ 0)
    (ht : Tendsto t atTop (𝓝 a))
    (hu : ∀ᶠ n : ℕ in atTop, u n = E (t n : ℂ)) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h (E (a : ℂ)) ∧
      ∀ᶠ n : ℕ in atTop, h (u n) = conj (u n) := by
  let r := hE.hasStrictDerivAt.localInverse E (deriv E (a : ℂ)) (a : ℂ) hE'
  have hr : AnalyticAt ℂ r (E (a : ℂ)) := hE.analyticAt_localInverse hE'
  have hra : r (E (a : ℂ)) = (a : ℂ) :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hEc : AnalyticAt ℂ (fun w => conj (E (conj w))) (r (E (a : ℂ))) := by
    rw [hra]
    simpa only [Complex.conj_ofReal] using analyticAt_conjugate hE
  refine ⟨fun w => conj (E (conj (r w))), hEc.comp hr, ?_⟩
  have htt : Tendsto (fun n => (t n : ℂ)) atTop (𝓝 (a : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  filter_upwards [htt.eventually (hE.hasStrictDerivAt.eventually_left_inverse hE'), hu]
    with n hn hun
  change r (E (t n : ℂ)) = (t n : ℂ) at hn
  rw [hun, hn, Complex.conj_ofReal]

end Submission.Obl.equator_in_filled_julia_marked_germ
