import Submission.Port.RealIrreducible
import Submission.Obl.polynomial_semiconjugacy_exterior_chart.LogSeries

open Set Filter Topology Function Metric

namespace Submission.Obl.polynomial_semiconjugacy_exterior_chart

lemma local_boettcher_from_log_factor {d : ℕ} (hd : 2 ≤ d)
    {a : ℂ} (ha : a ≠ 0) {f L : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r)) (hf0 : f 0 = 0)
    (hm : MapsTo f (ball 0 r) (ball 0 r))
    (hL : DifferentiableOn ℂ L (ball 0 r)) (hL0 : L 0 = 0)
    (hLb : ∀ z ∈ ball (0 : ℂ) r, ‖L z‖ ≤ M)
    (he : ∀ z ∈ ball (0 : ℂ) r, f z = a * z ^ d * Complex.exp (L z)) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ deriv φ 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), φ (f z) = (φ z) ^ d := by
  have hdpos : 0 < d := by omega
  have hdsub : 0 < d - 1 := by omega
  have hdn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hdpos)
  have hq : ‖(d : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_natCast]
    apply (inv_lt_one₀ (by exact_mod_cast hdpos : (0 : ℝ) < d)).2
    exact_mod_cast (show 1 < d by omega)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq a hdsub
  have hαn : α ≠ 0 := by
    intro h
    apply ha
    simpa [h, ne_of_gt hdsub] using hα.symm
  have hαd : α ^ d = α * a := by
    calc
      α ^ d = α ^ (d - 1 + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
      _ = α * a := by rw [pow_succ, hα, mul_comm]
  let h := logSeries (d : ℂ)⁻¹ f L
  have hhd : DifferentiableOn ℂ h (ball 0 r) :=
    differentiableOn_logSeries hq isOpen_ball hf hm hL hLb
  have hh0 : h 0 = 0 := logSeries_zero hf0 hL0
  have hha : AnalyticAt ℂ h 0 := hhd.analyticAt (ball_mem_nhds 0 hr)
  have hhe : ∀ z ∈ ball (0 : ℂ) r, (d : ℂ) * h z = L z + h (f z) := by
    intro z hz
    rw [show h z = (d : ℂ)⁻¹ * (L z + h (f z)) from logSeries_equation hq hm hLb hz,
      ← mul_assoc, mul_inv_cancel₀ hdn, one_mul]
  let φ : ℂ → ℂ := fun z => α * z * Complex.exp (h z)
  have hφa : AnalyticAt ℂ φ 0 := (analyticAt_const.mul analyticAt_id).mul hha.cexp
  have hφd : HasDerivAt φ α 0 := by
    convert! ((hasDerivAt_id (0 : ℂ)).const_mul α).mul
      hha.differentiableAt.hasDerivAt.cexp using 1
    simp [hh0]
  refine ⟨φ, hφa, by simp [φ], hφd.deriv.symm ▸ hαn, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
  change α * f z * Complex.exp (h (f z)) = (α * z * Complex.exp (h z)) ^ d
  nth_rw 1 [he z hz]
  rw [mul_pow, mul_pow, hαd, ← Complex.exp_nat_mul, hhe z hz, Complex.exp_add]
  ring

lemma analytic_local_inverse {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    (hφ0 : φ 0 = 0) (hφd : deriv φ 0 ≠ 0) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), ψ (φ z) = z) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), φ (ψ z) = z) := by
  let hs := hφ.hasStrictDerivAt.hasStrictFDerivAt_equiv hφd
  let e := hs.toOpenPartialHomeomorph φ
  have he : (e : ℂ → ℂ) = φ := hs.toOpenPartialHomeomorph_coe
  have h0 : (0 : ℂ) ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have he0 : e 0 = 0 := by rw [he, hφ0]
  have hψ : AnalyticAt ℂ (fun z => e.symm z) 0 := by
    rw [← he0]
    apply e.analyticAt_symm' h0
    · rwa [he]
    · rw [he]
      exact hs.hasFDerivAt.fderiv
  refine ⟨e.symm, hψ, ?_, ?_, ?_⟩
  · simpa only [he0] using e.left_inv h0
  · simpa only [he] using e.eventually_left_inverse h0
  · simpa only [he, hφ0] using e.eventually_right_inverse' h0

lemma inverse_conjugacy {d : ℕ} {f φ ψ : ℂ → ℂ}
    (hf : ContinuousAt f 0) (hf0 : f 0 = 0)
    (hψ : ContinuousAt ψ 0) (hψ0 : ψ 0 = 0)
    (hl : ∀ᶠ z in 𝓝 (0 : ℂ), ψ (φ z) = z)
    (hr : ∀ᶠ z in 𝓝 (0 : ℂ), φ (ψ z) = z)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), φ (f z) = φ z ^ d) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ψ (z ^ d) = f (ψ z) := by
  have hp : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa only [ContinuousAt, hψ0] using hψ
  have hft : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [ContinuousAt, hf0] using hf
  have hfp : Tendsto (fun z => f (ψ z)) (𝓝 0) (𝓝 0) := hft.comp hp
  filter_upwards [hr, hp.eventually he, hfp.eventually hl] with z hz hez hlz
  rw [hez, hz] at hlz
  exact hlz

end Submission.Obl.polynomial_semiconjugacy_exterior_chart
