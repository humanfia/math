import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.NonStationary

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling

open Set MeasureTheory
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]

/-- The accepted nonstationary estimate, specialized to a linear frequency. -/
theorem exists_uniform_dual_fourier_decay (A : ℕ → ℝ) (S : Set E) (hS : IsCompact S) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : E → ℂ, ContDiff ℝ ∞ a → tsupport a ⊆ S →
      (∀ j z, ‖iteratedFDeriv ℝ j a z‖ ≤ A j) → ∀ ξ : E →L[ℝ] ℝ,
      ‖∫ z, a z * Complex.exp (-Complex.I * ((ξ z : ℝ) : ℂ)) ∂μ‖ ≤
        C / (1 + ‖ξ‖) ^ n := by
  obtain ⟨C1, hC1, hdecay⟩ :=
    br3_restricted_root_packet_bounds.GramDecay.NonStationary.norm_integral_phaseExp_mul_le
      (E := E) μ (fun _ => 0) A n
  let C0 : ℝ := |A 0| * μ.real S
  refine ⟨2 ^ n * C0 + 4 ^ n * C1 * μ.real S, by dsimp only [C0]; positivity, ?_⟩
  intro a ha haS haD ξ
  have htriv : ‖∫ z, a z * Complex.exp (-Complex.I * ((ξ z : ℝ) : ℂ)) ∂μ‖ ≤ C0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
      (fun z hz => by rw [image_eq_zero_of_notMem_tsupport (fun hz' => hz (haS hz')), zero_mul])]
    apply norm_setIntegral_le_of_norm_le_const hS.measure_lt_top
    intro z _
    rw [norm_mul]
    have hAz0 : ‖a z‖ ≤ A 0 := by simpa only [norm_iteratedFDeriv_zero] using haD 0 z
    have hAz : ‖a z‖ ≤ |A 0| := hAz0.trans (le_abs_self _)
    simpa only [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
      sub_zero, neg_zero, Real.exp_zero, mul_one] using hAz
  apply (le_div_iff₀ (pow_pos (by positivity : 0 < 1 + ‖ξ‖) n)).mpr
  by_cases hsmall : ‖ξ‖ ≤ 1
  · calc
      _ ≤ C0 * 2 ^ n := mul_le_mul htriv
        (pow_le_pow_left₀ (by positivity) (by linarith) n) (by positivity)
        (by dsimp only [C0]; positivity)
      _ ≤ _ := by have h : 0 ≤ C1 * μ.real S := by positivity
                  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n]
  · have hn : 0 < ‖ξ‖ := by linarith [norm_nonneg ξ]
    obtain ⟨e, he, hfreq⟩ := ξ.exists_lt_apply_of_lt_opNorm
      (r := ‖ξ‖ / 2) (by linarith)
    have hne : ξ e ≠ 0 := by
      apply norm_ne_zero_iff.mp
      exact (lt_of_le_of_lt (by positivity) hfreq).ne'
    let φ : E →L[ℝ] ℝ := (ξ e)⁻¹ • ξ
    have hd (z : E) : fderiv ℝ φ z e = 1 := by
      simp only [φ, ContinuousLinearMap.fderiv, smul_apply, smul_eq_mul, inv_mul_cancel₀ hne]
    have hhigh (k : ℕ) (z : E) (hk : 2 ≤ k) :
        ‖iteratedFDeriv ℝ k φ z‖ ≤ 0 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      rw [← norm_iteratedFDeriv_fderiv]
      have hdf : fderiv ℝ (φ : E → ℝ) = fun _ => φ := by
        funext x
        exact φ.fderiv
      rw [hdf]
      have hz : iteratedFDeriv ℝ (j + 1) (fun _ : E => φ) z = 0 :=
        congrFun (iteratedFDeriv_succ_const j φ) z
      rw [hz]
      exact norm_zero.le
    have hb := hdecay φ e a φ.contDiff he.le (fun z => (hd z).ge)
      hhigh ha (HasCompactSupport.of_support_subset_isCompact hS
        (fun z hz => haS (subset_tsupport a hz))) haD
      (-(ξ e)) (neg_ne_zero.mpr hne)
    have hf (z : E) : (-(ξ e)) * φ z = -(ξ z) := by
      simp only [φ, smul_apply, smul_eq_mul]
      field_simp
    simp only [br3_restricted_root_packet_bounds.GramDecay.NonStationary.phaseExp,
      hf, Complex.ofReal_neg, mul_neg, neg_mul, abs_neg] at hb
    simp only [mul_comm (Complex.exp _) (a _)] at hb
    simp only [neg_mul] at htriv ⊢
    have hvol : μ.real (tsupport a) ≤ μ.real S :=
      measureReal_mono haS hS.measure_lt_top.ne
    have hrel : (|ξ e|⁻¹) * (1 + ‖ξ‖) ≤ 4 := by
      have hp : 0 < |ξ e| := abs_pos.mpr hne
      rw [inv_mul_le_iff₀ hp]
      rw [Real.norm_eq_abs] at hfreq
      linarith
    calc
      _ ≤ (C1 * μ.real (tsupport a) * (|ξ e|⁻¹) ^ n) * (1 + ‖ξ‖) ^ n :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = C1 * μ.real (tsupport a) * ((|ξ e|⁻¹) * (1 + ‖ξ‖)) ^ n := by
        rw [mul_pow]
        ring
      _ ≤ C1 * μ.real S * 4 ^ n :=
        mul_le_mul (mul_le_mul_of_nonneg_left hvol hC1)
          (pow_le_pow_left₀ (by positivity) hrel n) (by positivity) (by positivity)
      _ ≤ _ := by have h : 0 ≤ 2 ^ n * C0 := by dsimp only [C0]; positivity
                  nlinarith

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling
