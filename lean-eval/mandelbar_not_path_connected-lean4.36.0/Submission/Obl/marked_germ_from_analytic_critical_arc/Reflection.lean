import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_biholomorphic_boundary_gluing

open Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.marked_germ_from_analytic_critical_arc

/-- Reflecting an analytic real chart marks any convergent sequence on its real locus. -/
theorem reflection_of_real_chart {σ : ℂ → ℂ} {z : ℂ} {u : ℕ → ℂ}
    (hσ : AnalyticAt ℂ σ z) (hd : deriv σ z ≠ 0)
    (hu : Tendsto u atTop (𝓝 z))
    (hreal : ∀ᶠ n in atTop, (σ (u n)).im = 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = conj z ∧
      ∀ᶠ n in atTop, h (u n) = conj (u n) := by
  have him : (σ z).im = 0 := by
    have hlim := (Complex.continuous_im.continuousAt.comp hσ.continuousAt).tendsto.comp hu
    have hzero : Tendsto (fun n => (σ (u n)).im) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (EventuallyEq.symm hreal)
    exact tendsto_nhds_unique hlim hzero
  have hconj : conj (σ z) = σ z := by
    apply Complex.ext <;> simp [him]
  let r := hσ.hasStrictDerivAt.localInverse _ _ _ hd
  have hra : AnalyticAt ℂ r (σ z) := hσ.analyticAt_localInverse hd
  have hleft : ∀ᶠ w in 𝓝 z, r (σ w) = w :=
    hσ.hasStrictDerivAt.eventually_left_inverse hd
  let q : ℂ → ℂ := fun v => conj (r (conj v))
  have hqa : AnalyticAt ℂ q (σ z) :=
    symmetric_biholomorphic_boundary_gluing.analyticAt_conj_comp_conj (by
      simpa only [hconj] using hra)
  have hqd : HasDerivAt q (conj ((deriv σ z)⁻¹)) (σ z) := by
    have h := (hσ.hasStrictDerivAt.to_localInverse hd).hasDerivAt.conj_conj
    convert! h using 1
    simp only [hconj]
  let h : ℂ → ℂ := q ∘ σ
  have hh : HasDerivAt h (conj ((deriv σ z)⁻¹) * deriv σ z) z :=
    hqd.comp z hσ.differentiableAt.hasDerivAt
  refine ⟨h, hqa.comp hσ, ?_, ?_, ?_⟩
  · rw [hh.deriv]
    exact mul_ne_zero (by simpa using inv_ne_zero hd) hd
  · change conj (r (conj (σ z))) = conj z
    rw [hconj, EventuallyEq.eq_of_nhds hleft]
  · filter_upwards [hu.eventually hleft, hreal] with n hn hnreal
    have hcn : conj (σ (u n)) = σ (u n) := by
      apply Complex.ext <;> simp [hnreal]
    change conj (r (conj (σ (u n)))) = conj (u n)
    rw [hcn, hn]

end Submission.Obl.marked_germ_from_analytic_critical_arc
