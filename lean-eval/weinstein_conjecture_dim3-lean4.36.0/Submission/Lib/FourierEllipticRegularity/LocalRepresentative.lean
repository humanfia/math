-- Adapted from: here:o018
import Submission.Lib.FourierEllipticRegularity.LocalDecay

/-! # Smooth representatives from local Fourier decay -/

noncomputable section
namespace Submission.Lib.FourierEllipticRegularity

open Set Filter Function MeasureTheory FourierTransform Module
open scoped Topology ContDiff SchwartzMap RealInnerProductSpace

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem fourier_inversion_ae {v : V → F} (hv : Integrable v) (hhat : Integrable (𝓕 v)) :
    v =ᵐ[volume] 𝓕⁻ (𝓕 v) := by
  have hcont : Continuous (𝓕⁻ (𝓕 v)) := by
    simpa only [Function.comp_def, funext (Real.fourierInv_eq_fourier_neg (𝓕 v))] using
      (fourier_continuous hhat).comp continuous_neg
  apply ae_eq_of_integral_contDiff_smul_eq hv.locallyIntegrable hcont.locallyIntegrable
  intro g hg hgc
  let a : 𝓢(V,ℂ) := (hgc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hp := VectorFourier.integral_bilin_fourierIntegral_eq_flip (L := innerₗ V)
    (ContinuousLinearMap.lsmul ℂ ℂ (E := F)) Real.continuous_fourierChar
    continuous_inner (μ := volume) (𝓕⁻ a).integrable hv
  have hn := VectorFourier.integral_bilin_fourierIntegral_eq_flip (L := -innerₗ V)
    (ContinuousLinearMap.lsmul ℂ ℂ (E := F)) Real.continuous_fourierChar
    (by change Continuous (fun p : V × V ↦ -⟪p.1, p.2⟫); fun_prop) (μ := volume) a.integrable hhat
  have hf : (innerₗ V).flip = innerₗ V := by ext x y; exact real_inner_comm x y
  have hnf : (-innerₗ V).flip = -innerₗ V := by ext x y; exact congrArg Neg.neg (real_inner_comm x y)
  rw [hf] at hp
  rw [hnf] at hn
  change (∫ x, 𝓕 ((𝓕⁻ a : 𝓢(V,ℂ)) : V → ℂ) x • v x) = ∫ x, 𝓕⁻ a x • 𝓕 v x at hp
  change (∫ x, 𝓕⁻ (a : V → ℂ) x • 𝓕 v x) = ∫ x, a x • 𝓕⁻ (𝓕 v) x at hn
  rw [← SchwartzMap.fourier_coe, fourier_fourierInv_eq] at hp
  rw [← SchwartzMap.fourierInv_coe] at hn
  have h := hp.trans hn
  change (∫ x, (g x : ℂ) • v x) = ∫ x, (g x : ℂ) • 𝓕⁻ (𝓕 v) x at h
  simpa only [Complex.coe_smul] using h

omit [CompleteSpace F] in
theorem integrable_moment_of_fourierBound {k : ℕ} {v : V → F} (hv : Integrable v)
    (hf : FourierBound (k + (finrank ℝ V + 1)) v) {j : ℕ} (hj : j ≤ k) :
    Integrable (fun ξ ↦ ‖ξ‖^j * ‖𝓕 v ξ‖) := by
  obtain ⟨C, _, h⟩ := hf
  let d := finrank ℝ V + 1
  have hi : Integrable (fun ξ : V ↦ (1+‖ξ‖)^(-(d:ℝ))) :=
    integrable_one_add_norm (by dsimp [d]; push_cast; linarith)
  apply (hi.const_mul C).mono' (((continuous_norm.pow _).mul (fourier_continuous hv).norm).aestronglyMeasurable)
  filter_upwards with ξ
  change ‖‖ξ‖^j * ‖𝓕 v ξ‖‖ ≤ C * (1+‖ξ‖)^(-(d:ℝ))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hw : ‖ξ‖^j ≤ (1+‖ξ‖)^k := (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _).trans
    (pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) hj)
  calc
    _ ≤ ((1+‖ξ‖)^k * ‖𝓕 v ξ‖) * (1+‖ξ‖)^d := by gcongr
    _ = freqWeight 1 (k+d) ξ * ‖𝓕 v ξ‖ := by simp [freqWeight, pow_add]; ring
    _ ≤ _ := h ξ

theorem exists_local_Ck_rep {p : V} {v : V → F} (hv : Integrable v)
    (h : ∀ n : ℕ, ∃ φ : ContDiffBump p, FourierBound n (fun x ↦ φ x • v x)) (k : ℕ) :
    ∃ f : V → F, ContDiff ℝ k f ∧ ∃ U ∈ 𝓝 p, IsOpen U ∧ v =ᵐ[volume.restrict U] f := by
  obtain ⟨φ, hd⟩ := h (k + (finrank ℝ V + 1))
  let v' (x : V) := φ x • v x
  have hv' : Integrable v' := integrable_bump_smul hv φ
  have hm (j : ℕ) (hj : j ≤ k) : Integrable (fun ξ ↦ ‖ξ‖^j * ‖𝓕 v' ξ‖) :=
    integrable_moment_of_fourierBound hv' hd hj
  have hh : Integrable (𝓕 v') :=
    (integrable_norm_iff (fourier_continuous hv').aestronglyMeasurable).mp (by simpa using hm 0 (Nat.zero_le _))
  have hdiff : ContDiff ℝ k (𝓕 (𝓕 v')) :=
    Real.contDiff_fourier (fun j hj ↦ hm j (by exact_mod_cast hj))
  let U := Metric.ball p φ.rIn
  have hU : IsOpen U := Metric.isOpen_ball
  refine ⟨𝓕⁻ (𝓕 v'), ?_, U, Metric.ball_mem_nhds _ φ.rIn_pos, hU, ?_⟩
  · simpa only [Function.comp_def, funext (Real.fourierInv_eq_fourier_neg (𝓕 v'))] using hdiff.comp contDiff_neg
  · filter_upwards [ae_restrict_mem hU.measurableSet, ae_restrict_of_ae (fourier_inversion_ae hv' hh)] with x hx heq
    simpa [v', φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)] using heq

end Submission.Lib.FourierEllipticRegularity
