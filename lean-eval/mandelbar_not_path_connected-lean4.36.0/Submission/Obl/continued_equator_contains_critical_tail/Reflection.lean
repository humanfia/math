import Submission.Port.RealIrreducible
import Submission.Obl.continued_equator_contains_critical_tail.Comparison

open Complex Filter Topology Set Metric Function
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.continued_equator_contains_critical_tail

open marked_parabolic_fatou_reflection normalized_fatou_coordinates_five

lemma conj_eq_of_im_zero {w : ℂ} (hw : w.im = 0) : conj w = w := by
  apply Complex.ext <;> simp [hw]

/-- Reflection in the real locus of a nonsingular analytic chart. -/
theorem reflection_in_chart {σ : ℂ → ℂ} {z : ℂ}
    (hσ : AnalyticAt ℂ σ z) (hd : deriv σ z ≠ 0) (hz : (σ z).im = 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = conj z ∧
      (∀ᶠ w in 𝓝 z, conj (h (conj (h w))) = w) ∧
      (∀ᶠ w in 𝓝 z, σ (conj (h w)) = conj (σ w)) ∧
      (∀ᶠ w in 𝓝 z, (σ w).im = 0 → conj (h w) = w) := by
  let r := hσ.hasStrictDerivAt.localInverse _ _ _ hd
  have hr : AnalyticAt ℂ r (σ z) := hσ.analyticAt_localInverse hd
  have hleft : ∀ᶠ w in 𝓝 z, r (σ w) = w := hσ.hasStrictDerivAt.eventually_left_inverse hd
  have hright : ∀ᶠ t in 𝓝 (σ z), σ (r t) = t := hσ.hasStrictDerivAt.eventually_right_inverse hd
  have hrz : r (σ z) = z := hleft.self_of_nhds
  have hreal : conj (σ z) = σ z := conj_eq_of_im_zero hz
  let h : ℂ → ℂ := fun w => conj (r (conj (σ w)))
  have hha : AnalyticAt ℂ h z := by
    have hbar : AnalyticAt ℂ (fun t => conj (r (conj t))) (σ z) :=
      analyticAt_reflected (hreal.symm ▸ hr)
    exact hbar.comp hσ
  have hhz : h z = conj z := by simp only [h, hreal, hrz]
  have ht : Tendsto (fun w => conj (σ w)) (𝓝 z) (𝓝 (σ z)) := by
    simpa only [hreal, comp_def] using (continuous_conj.tendsto (σ z)).comp hσ.continuousAt
  have hσh : ∀ᶠ w in 𝓝 z, σ (conj (h w)) = conj (σ w) := by
    simpa only [h, conj_conj] using ht.eventually hright
  have hinv : ∀ᶠ w in 𝓝 z, conj (h (conj (h w))) = w := by
    filter_upwards [hσh, hleft] with w hw hl
    simp only [h, conj_conj] at hw ⊢
    rw [hw, conj_conj, hl]
  have hhder : deriv h z ≠ 0 := by
    have hbar : AnalyticAt ℂ (fun v => conj (h (conj v))) (h z) := by
      apply analyticAt_reflected
      simpa only [hhz, conj_conj] using hha
    have he : (fun w => conj (h (conj (h w)))) =ᶠ[𝓝 z] id := hinv
    have hder := (hbar.differentiableAt.hasDerivAt.comp z hha.differentiableAt.hasDerivAt).deriv
    change deriv (fun w => conj (h (conj (h w)))) z = _ at hder
    rw [he.deriv_eq, deriv_id] at hder
    intro hezero
    rw [hezero, mul_zero] at hder
    exact one_ne_zero hder
  refine ⟨h, hha, hhder, hhz, hinv, hσh, ?_⟩
  filter_upwards [hleft] with w hw hwr
  simp only [h, conj_conj, conj_eq_of_im_zero hwr, hw]

lemma real_axis_atBot (R : ℝ) :
    Tendsto (fun x : ℝ => (x : ℂ)) atBot
      (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) := by
  apply tendsto_inf.mpr
  constructor
  · apply tendsto_cocompact_of_norm
    apply tendsto_atTop_mono (f := fun x : ℝ => -x) _ tendsto_neg_atBot_atTop
    intro x
    simpa only [Complex.norm_real, Real.norm_eq_abs] using neg_le_abs x
  · apply tendsto_principal.mpr
    simpa only [mem_ofPred_eq, ofReal_re] using (eventually_lt_atBot (-R))

/-- The repelling real tail determines the local reflection and its commutation relation. -/
theorem reflection_from_repelling {c z : ℂ} {Ψ σ : ℂ → ℂ} {R x₀ : ℝ}
    (hfix : (Tantibar c)^[5] z = z)
    (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨeq : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hσ : AnalyticAt ℂ σ z) (hd : deriv σ z ≠ 0)
    (hx : ∀ x : ℝ, x < x₀ → (σ (Ψ (x : ℂ))).im = 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = conj z ∧
      (∀ᶠ w in 𝓝 z, conj (h (conj (h w))) = w) ∧
      (∀ᶠ w in 𝓝 z, conj (h ((Tantibar c)^[5] w)) =
        (Tantibar c)^[5] (conj (h w))) ∧
      (∀ᶠ w in 𝓝 z, σ (conj (h w)) = conj (σ w)) := by
  have htail : Tendsto (fun x : ℝ => Ψ (x : ℂ)) atBot (𝓝 z) :=
    hΨt.comp (real_axis_atBot R)
  have hzreal : (σ z).im = 0 := by
    have ht := (continuous_im.tendsto (σ z)).comp (hσ.continuousAt.tendsto.comp htail)
    have he : ∀ᶠ x : ℝ in atBot, (σ (Ψ (x : ℂ))).im = 0 :=
      (eventually_lt_atBot x₀).mono hx
    exact tendsto_nhds_unique (ht.congr' he) tendsto_const_nhds
  obtain ⟨h, hh, hhder, hhz, hinv, hchart, hreal⟩ := reflection_in_chart hσ hd hzreal
  refine ⟨h, hh, hhder, hhz, hinv, ?_, hchart⟩
  obtain ⟨Q, hQ⟩ := exists_Q c
  have hQz : Q.eval z = conj z := by
    simpa only [conj_conj] using congrArg conj ((hQ z).symm.trans hfix)
  have hla : AnalyticAt ℂ (fun w => conj (h ((Tantibar c)^[5] w))) z := by
    have hb : AnalyticAt ℂ (fun v => conj (h (conj v))) (Q.eval z) := by
      apply analyticAt_reflected
      simpa only [hQz, conj_conj] using hh
    simpa only [comp_def, hQ] using hb.comp (f := fun w : ℂ => Q.eval w) (Q.differentiable.analyticAt z)
  have hra : AnalyticAt ℂ (fun w => (Tantibar c)^[5] (conj (h w))) z := by
    have hb := analyticAt_reflected (Q.differentiable.analyticAt (conj (h z)))
    simpa only [comp_def, hQ] using hb.comp hh
  have hne : ∀ᶠ x : ℝ in atBot, Ψ (x : ℂ) ≠ z := by
    filter_upwards [eventually_lt_atBot (-R - 1)] with x hxl he
    have h1 : (x : ℂ).re < -R := by simp only [ofReal_re]; linarith
    have h2 : (conj (x : ℂ) + 1 / 2).re < -R := by
      simp only [add_re, conj_re, ofReal_re, div_ofNat_re, one_re]; linarith
    have hi : (x : ℂ) = conj (x : ℂ) + 1 / 2 := by
      apply hΨi h1 h2
      rw [he, ← hΨeq (x : ℂ) hxl, he, hfix]
    have hre := congrArg Complex.re hi
    simp only [add_re, conj_re, ofReal_re, div_ofNat_re, one_re] at hre
    linarith
  have hpunct : Tendsto (fun x : ℝ => Ψ (x : ℂ)) atBot (𝓝[≠] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨htail, hne⟩
  apply (hla.frequently_eq_iff_eventually_eq hra).mp
  apply hpunct.frequently
  have hg : Tendsto (fun x : ℝ => (Tantibar c)^[5] (Ψ (x : ℂ))) atBot (𝓝 z) := by
    have hgcont : Continuous ((Tantibar c)^[5]) := by
      rw [show (Tantibar c)^[5] = fun w => conj (Q.eval w) from funext hQ]
      exact continuous_conj.comp Q.continuous
    simpa only [hfix, comp_def] using (hgcont.tendsto z).comp htail
  have hev : ∀ᶠ x : ℝ in atBot,
      conj (h ((Tantibar c)^[5] (Ψ (x : ℂ)))) =
        (Tantibar c)^[5] (conj (h (Ψ (x : ℂ)))) := by
    filter_upwards [htail.eventually hreal, hg.eventually hreal,
      eventually_lt_atBot x₀, eventually_lt_atBot (x₀ - 1),
      eventually_lt_atBot (-R - 1)] with x hw hgw hx0 hx1 hxR
    rw [hw (hx x hx0)]
    apply hgw
    rw [hΨeq (x : ℂ) hxR]
    have he : conj (x : ℂ) + 1 / 2 = ((x + 1 / 2 : ℝ) : ℂ) := by push_cast; simp
    rw [he]
    exact hx _ (by linarith)
  exact hev.frequently

end Submission.Obl.continued_equator_contains_critical_tail
