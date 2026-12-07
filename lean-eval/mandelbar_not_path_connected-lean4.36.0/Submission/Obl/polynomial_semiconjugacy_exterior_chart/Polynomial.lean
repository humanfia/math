import Submission.Port.RealIrreducible
import Submission.Obl.polynomial_semiconjugacy_exterior_chart.Local

open Set Filter Topology Function Metric

namespace Submission.Obl.polynomial_semiconjugacy_exterior_chart

noncomputable def reciprocalPolynomial (H : Polynomial ℂ) (z : ℂ) : ℂ :=
  z ^ H.natDegree / H.reverse.eval z

lemma reverse_eval_zero (H : Polynomial ℂ) : H.reverse.eval 0 = H.leadingCoeff := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse]

lemma reciprocalPolynomial_eq (H : Polynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    reciprocalPolynomial H z = (H.eval z⁻¹)⁻¹ := by
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have he : H.reverse.eval z * (z⁻¹) ^ H.natDegree = H.eval z⁻¹ := by
    simpa only [invOf_eq_inv, inv_inv, Polynomial.eval₂_id] using
      Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ H
  rw [reciprocalPolynomial, ← he, mul_inv_rev, ← inv_pow, inv_inv, div_eq_mul_inv]

lemma reciprocalPolynomial_zero (H : Polynomial ℂ) (hd : 0 < H.natDegree) :
    reciprocalPolynomial H 0 = 0 := by
  simp [reciprocalPolynomial, ne_of_gt hd]

lemma reciprocalPolynomial_analytic (H : Polynomial ℂ) (hH : H ≠ 0) :
    AnalyticAt ℂ (reciprocalPolynomial H) 0 := by
  have hP : H.reverse.eval 0 ≠ 0 := by
    rw [reverse_eval_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hH
  exact (analyticAt_id.pow H.natDegree).div (H.reverse.differentiable.analyticAt 0) hP

lemma reciprocalPolynomial_deriv_zero (H : Polynomial ℂ) (hd : 2 ≤ H.natDegree) :
    HasDerivAt (reciprocalPolynomial H) 0 0 := by
  have hH : H ≠ 0 := by intro h; simp [h] at hd
  have hP : H.reverse.eval 0 ≠ 0 := by
    rw [reverse_eval_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hH
  convert! (hasDerivAt_pow H.natDegree (0 : ℂ)).div (H.reverse.hasDerivAt 0) hP using 1
  simp [show H.natDegree ≠ 0 by omega, show H.natDegree - 1 ≠ 0 by omega]

lemma reciprocalPolynomial_local_boettcher (H : Polynomial ℂ) (hd : 2 ≤ H.natDegree) :
    ∃ φ ψ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ AnalyticAt ℂ ψ 0 ∧
      φ 0 = 0 ∧ ψ 0 = 0 ∧ deriv φ 0 ≠ 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), ψ (φ z) = z) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), φ (ψ z) = z) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), ψ (z ^ H.natDegree) = reciprocalPolynomial H (ψ z)) := by
  have hH : H ≠ 0 := by intro h; simp [h] at hd
  have hc : H.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hH
  have hP : H.reverse.eval 0 ≠ 0 := by rwa [reverse_eval_zero]
  let f := reciprocalPolynomial H
  let u : ℂ → ℂ := fun z => H.leadingCoeff / H.reverse.eval z
  let L : ℂ → ℂ := fun z => Complex.log (u z)
  have hu0 : u 0 = 1 := by simp [u, reverse_eval_zero, hc]
  have hua : AnalyticAt ℂ u 0 :=
    analyticAt_const.div (H.reverse.differentiable.analyticAt 0) hP
  have hLa : AnalyticAt ℂ L 0 := hua.clog (by rw [hu0]; exact Complex.one_mem_slitPlane)
  have hL0 : L 0 = 0 := by simp [L, hu0]
  have hfa : AnalyticAt ℂ f 0 := reciprocalPolynomial_analytic H hH
  have hf0 : f 0 = 0 := reciprocalPolynomial_zero H (by omega)
  have hfc : ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
    simpa only [reciprocalPolynomial_zero H (by omega), sub_zero, smul_zero] using
      (reciprocalPolynomial_deriv_zero H hd).isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  have hLb : ∀ᶠ z in 𝓝 (0 : ℂ), ‖L z‖ < 1 :=
    hLa.continuousAt.norm.tendsto.eventually (gt_mem_nhds (by simp [hL0]))
  have hPn : ∀ᶠ z in 𝓝 (0 : ℂ), H.reverse.eval z ≠ 0 :=
    H.reverse.continuous.continuousAt.tendsto.eventually (eventually_ne_nhds hP)
  have hall : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ f z ∧ DifferentiableAt ℂ L z ∧
      ‖f z‖ ≤ (1 / 2 : ℝ) * ‖z‖ ∧ ‖L z‖ ≤ 1 ∧
      f z = H.leadingCoeff⁻¹ * z ^ H.natDegree * Complex.exp (L z) := by
    filter_upwards [hfa.eventually_analyticAt, hLa.eventually_analyticAt, hfc, hLb, hPn]
      with z hfz hLz hcz hbz hPz
    refine ⟨hfz.differentiableAt, hLz.differentiableAt, hcz, hbz.le, ?_⟩
    change z ^ H.natDegree / H.reverse.eval z =
      H.leadingCoeff⁻¹ * z ^ H.natDegree * Complex.exp (Complex.log (u z))
    rw [Complex.exp_log (div_ne_zero hc hPz)]
    field_simp
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  have hfm : MapsTo f (ball 0 r) (ball 0 r) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    exact (hball z (mem_ball_zero_iff.mpr hz)).2.2.1.trans_lt (by nlinarith [norm_nonneg z])
  obtain ⟨φ, hφ, hφ0, hφd, he⟩ := local_boettcher_from_log_factor hd (inv_ne_zero hc) hr
    (fun z hz => (hball z hz).1.differentiableWithinAt) hf0 hfm
    (fun z hz => (hball z hz).2.1.differentiableWithinAt) hL0
    (fun z hz => (hball z hz).2.2.2.1) (fun z hz => (hball z hz).2.2.2.2)
  obtain ⟨ψ, hψ, hψ0, hl, hright⟩ := analytic_local_inverse hφ hφ0 hφd
  exact ⟨φ, ψ, hφ, hψ, hφ0, hψ0, hφd, hl, hright,
    inverse_conjugacy hfa.continuousAt hf0 hψ.continuousAt hψ0 hl hright he⟩

end Submission.Obl.polynomial_semiconjugacy_exterior_chart
