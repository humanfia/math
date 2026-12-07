-- Adapted from: here:o018
import Submission.Lib.FourierEllipticRegularity.FourierDecay

/-! # Multiplication by smooth coefficients in local Fourier estimates -/

noncomputable section
namespace Submission.Lib.FourierEllipticRegularity

open MeasureTheory FourierTransform Set Filter Function Module Real
open scoped SchwartzMap RealInnerProductSpace Topology ContDiff

variable {V F G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem flip_neg_inner : (-innerₗ V).flip = -innerₗ V := by
  ext x y
  exact congrArg Neg.neg (real_inner_comm x y)

theorem fourier_mulOp (a : 𝓢(V, F →L[ℂ] G)) {v : V → F} (hv : Integrable v) (ξ : V) :
    𝓕 (fun x ↦ a x (v x)) ξ = ∫ η, 𝓕 a η (𝓕 v (ξ-η)) := by
  let g := fun x ↦ 𝐞 (-⟪x, ξ⟫) • v x
  have hg : Integrable g := (Real.fourierIntegral_convergent_iff ξ).mpr hv
  have hi : ∀ η, 𝓕⁻ g η = 𝓕 v (ξ-η) := by
    intro η
    rw [Real.fourierInv_eq, Real.fourier_eq]
    apply integral_congr_ae
    filter_upwards with x
    simp only [g, smul_smul, ← AddChar.map_add_eq_mul, inner_sub_right]
    congr 2
    abel
  have he := VectorFourier.integral_bilin_fourierIntegral_eq_flip (L := -innerₗ V) (μ := volume) (ν := volume)
    (ContinuousLinearMap.id ℂ (F →L[ℂ] G)) continuous_fourierChar
    (by change Continuous (fun p : V × V ↦ -⟪p.1, p.2⟫); fun_prop)
    (𝓕 a).integrable hg
  rw [flip_neg_inner] at he
  change (∫ x, 𝓕⁻ ((𝓕 a : 𝓢(V, F →L[ℂ] G)) : V → (F →L[ℂ] G)) x (g x)) = ∫ η, 𝓕 a η (𝓕⁻ g η) at he
  rw [← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq] at he
  simp_rw [hi] at he
  rw [← he, Real.fourier_eq]
  simp only [g, ContinuousLinearMap.map_smul_of_tower]

theorem norm_fourier_mulOp_le (a : 𝓢(V, F →L[ℂ] G)) {v : V → F} (hv : Integrable v) (ξ : V) :
    ‖𝓕 (fun x ↦ a x (v x)) ξ‖ ≤ ∫ η, ‖𝓕 a η‖ * ‖𝓕 v (ξ-η)‖ := by
  rw [fourier_mulOp a hv]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (Eventually.of_forall fun η ↦ (𝓕 a η).le_opNorm _)
  apply Integrable.mono' ((𝓕 a).integrable.norm.mul_const (∫ x, ‖v x‖))
  · exact ((𝓕 a).continuous.norm.mul ((show Continuous (𝓕 v) from VectorFourier.fourierIntegral_continuous
      continuous_fourierChar continuous_inner hv).comp
      (continuous_const.sub continuous_id)).norm).aestronglyMeasurable
  · filter_upwards with η
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _)

omit [CompleteSpace F] in
theorem norm_fourier_rescale (v : V → F) (x₀ ξ : V) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖𝓕 (fun x ↦ v (ρ⁻¹ • (x - x₀))) ξ‖ = ρ ^ finrank ℝ V * ‖𝓕 v (ρ • ξ)‖ := by
  let f := fun x ↦ v (ρ⁻¹ • x)
  have ht := congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ V) f (-x₀)) ξ
  change 𝓕 (fun x ↦ v (ρ⁻¹ • (x + -x₀))) ξ = _ at ht
  simp only [sub_eq_add_neg]
  rw [ht, Circle.norm_smul]
  change ‖𝓕 f ξ‖ = _
  rw [Real.fourier_eq, Real.fourier_eq]
  have he : (fun x ↦ 𝐞 (-⟪x, ξ⟫) • f x) =
      fun x ↦ (fun y ↦ 𝐞 (-⟪y, ρ • ξ⟫) • v y) (ρ⁻¹ • x) := by
    ext1 x
    simp [f, real_inner_smul_left, real_inner_smul_right, hρ.ne']
  rw [he, Measure.integral_comp_inv_smul_of_nonneg volume (fun y ↦ 𝐞 (-⟪y, ρ • ξ⟫) • v y) hρ.le, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hρ.le _)]

omit [CompleteSpace F] in
theorem integral_rescale_weight (a : V → F) (x₀ : V) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    (∫ ξ, ‖𝓕 (fun x ↦ a (ρ⁻¹ • (x - x₀))) ξ‖ * freqWeight ρ n ξ) =
      ∫ ξ, ‖𝓕 a ξ‖ * freqWeight 1 n ξ := by
  have hw (ξ : V) : freqWeight ρ n ξ = freqWeight 1 n (ρ • ξ) := by
    simp [freqWeight, norm_smul, Real.norm_of_nonneg hρ.le]
  simp_rw [norm_fourier_rescale a _ _ hρ, hw, mul_assoc, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun ξ ↦ ‖𝓕 a ξ‖ * freqWeight 1 n ξ) ρ
    (hR := hρ.le), smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero _ hρ.ne')]

end Submission.Lib.FourierEllipticRegularity
