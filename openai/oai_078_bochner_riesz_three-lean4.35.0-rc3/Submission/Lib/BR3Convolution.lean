import Mathlib
import Submission.Seed.BR3.Basic

/-!
Adapted from: here:root

Complex L¹-L³ Young inequality, and the convolution representation of the
Bochner–Riesz operator for Schwartz inputs. Written in this tree from the pinned
Mathlib API and the supplied seed. No external formal code was used.
-/

open MeasureTheory FourierTransform
open scoped ENNReal Convolution Real

namespace Submission.Lib.BR3Convolution

lemma lintegral_mul_cube_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {k g : α → ℝ≥0∞} (hk : AEMeasurable k μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, k x * g x ∂μ) ^ 3 ≤
      (∫⁻ x, k x ∂μ) ^ 2 * ∫⁻ x, k x * g x ^ 3 ∂μ := by
  have hh := ENNReal.lintegral_mul_norm_pow_le hk (hk.mul (hg.pow_const (3 : ℕ)))
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (2 / 3 : ℝ) + 1 / 3 = 1)
  have heq (a b : ℝ≥0∞) :
      a ^ (2 / 3 : ℝ) * (a * b ^ 3) ^ (1 / 3 : ℝ) = a * b := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      ← ENNReal.rpow_natCast_mul]
    norm_num
  simp only [Pi.mul_apply] at hh
  simp_rw [heq] at hh
  calc
    _ ≤ ((∫⁻ x, k x ∂μ) ^ (2 / 3 : ℝ) *
        (∫⁻ x, k x * g x ^ 3 ∂μ) ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left' hh 3
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast]
      norm_num

local notation "R3" => EuclideanSpace ℝ (Fin 3)

lemma eLpNorm_three_cube {u : R3 → ℂ} (hu : AEStronglyMeasurable u volume) :
    eLpNorm u 3 volume ^ 3 = ∫⁻ x, ‖u x‖ₑ ^ 3 := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 3) (by norm_num) hu

theorem young_l1_l3 {K f : R3 → ℂ} (hK : Measurable K) (hf : Measurable f) :
    eLpNorm (fun x => ∫ y, K y * f (x - y)) 3 volume ≤
      eLpNorm K 1 volume * eLpNorm f 3 volume := by
  have hc : AEStronglyMeasurable (fun x => ∫ y, K y * f (x - y)) volume :=
    hK.aestronglyMeasurable.convolution (ContinuousLinearMap.mul ℂ ℂ)
      hf.aestronglyMeasurable
  have hm : Measurable (fun p : R3 × R3 => ‖K p.2‖ₑ * ‖f (p.1 - p.2)‖ₑ ^ 3) :=
    (hK.enorm.comp measurable_snd).mul
      ((hf.enorm.comp (measurable_fst.sub measurable_snd)).pow_const (3 : ℕ))
  apply (ENNReal.pow_le_pow_left_iff (n := 3) (by decide)).mp
  rw [eLpNorm_three_cube hc, mul_pow, eLpNorm_three_cube hf.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hK.aestronglyMeasurable]
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, ‖K y‖ₑ * ‖f (x - y)‖ₑ) ^ 3 := by
      apply lintegral_mono
      intro x
      apply ENNReal.pow_le_pow_left
      simpa only [enorm_mul] using enorm_integral_le_lintegral_enorm
        (fun y => K y * f (x - y))
    _ ≤ ∫⁻ x, (∫⁻ y, ‖K y‖ₑ) ^ 2 * ∫⁻ y, ‖K y‖ₑ * ‖f (x - y)‖ₑ ^ 3 := by
      apply lintegral_mono
      intro x
      exact lintegral_mul_cube_le hK.enorm.aemeasurable
        (hf.enorm.comp (measurable_const.sub measurable_id)).aemeasurable
    _ = (∫⁻ y, ‖K y‖ₑ) ^ 2 * ∫⁻ x, ∫⁻ y, ‖K y‖ₑ * ‖f (x - y)‖ₑ ^ 3 := by
      rw [lintegral_const_mul _ hm.lintegral_prod_right]
    _ = (∫⁻ y, ‖K y‖ₑ) ^ 2 * ∫⁻ y, ∫⁻ x, ‖K y‖ₑ * ‖f (x - y)‖ₑ ^ 3 := by
      rw [lintegral_lintegral_swap hm.aemeasurable]
    _ = (∫⁻ y, ‖K y‖ₑ) ^ 2 * ∫⁻ y, ‖K y‖ₑ * ∫⁻ x, ‖f x‖ₑ ^ 3 := by
      congr 1
      apply lintegral_congr
      intro y
      have hmy : Measurable (fun x : R3 => ‖f (x - y)‖ₑ ^ 3) := by fun_prop
      rw [lintegral_const_mul _ hmy]
      rw [lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ 3) y]
    _ = (∫⁻ y, ‖K y‖ₑ) ^ 3 * ∫⁻ x, ‖f x‖ₑ ^ 3 := by
      rw [lintegral_mul_const _ hK.enorm]
      simp only [pow_succ, mul_assoc]

theorem young_l1_l3_ae {K f : R3 → ℂ}
    (hK : AEStronglyMeasurable K volume) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => ∫ y, K y * f (x - y)) 3 volume ≤
      eLpNorm K 1 volume * eLpNorm f 3 volume := by
  have heq : (fun x => ∫ y, K y * f (x - y)) =ᵐ[volume]
      (fun x => ∫ y, hK.mk K y * hf.mk f (x - y)) :=
    Filter.Eventually.of_forall (congrFun
      (convolution_congr (L := ContinuousLinearMap.mul ℂ ℂ) hK.ae_eq_mk hf.ae_eq_mk))
  rw [eLpNorm_congr_ae heq, eLpNorm_congr_ae hK.ae_eq_mk,
    eLpNorm_congr_ae hf.ae_eq_mk]
  exact young_l1_l3 hK.measurable_mk hf.measurable_mk

theorem young_l1_l3_sub {K f : R3 → ℂ}
    (hK : Integrable K volume) (hf : MemLp f 3 volume) :
    eLpNorm (fun x => ∫ y, K (x - y) * f y) 3 volume ≤
      eLpNorm K 1 volume * eLpNorm f 3 volume := by
  have heq : (fun x => ∫ y, K (x - y) * f y) =
      (fun x => ∫ y, K y * f (x - y)) := by
    funext x
    simpa only [sub_sub_cancel] using
      integral_sub_left_eq_self (fun y => K y * f (x - y)) volume x
  rw [heq]
  exact young_l1_l3_ae hK.aestronglyMeasurable hf.aestronglyMeasurable


noncomputable def brKernel (δ : ℝ) : R3 → ℂ :=
  𝓕⁻ (fun ξ : R3 => (Submission.Seed.BR3.brMult δ ξ : ℂ))

theorem brKernel_eq_integral (δ : ℝ) (x : R3) :
    brKernel δ x = ∫ ξ : R3, (Submission.Seed.BR3.brMult δ ξ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ)) := by
  rw [brKernel, Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  rw [smul_eq_mul]
  have h : (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I : ℂ) =
      2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ) := by
    rw [real_inner_comm x ξ]
    push_cast
    ring
  rw [h, mul_comm]

theorem continuous_brKernel {δ : ℝ} (hδ : 0 < δ) : Continuous (brKernel δ) := by
  have hc : Continuous (𝓕 (fun ξ : R3 => (Submission.Seed.BR3.brMult δ ξ : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (Submission.Seed.BR3.integrable_brMult hδ)
  have heq : brKernel δ = (𝓕 (fun ξ : R3 => (Submission.Seed.BR3.brMult δ ξ : ℂ))) ∘
      (fun x : R3 => -x) := by
    funext x
    exact Real.fourierInv_eq_fourier_neg _ x
  rw [heq]
  exact hc.comp continuous_neg

theorem fourierInv_mul_fourier_eq_convolution {m f : R3 → ℂ}
    (hm : Integrable m) (hf : Integrable f) (x : R3) :
    𝓕⁻ (fun ξ => m ξ * 𝓕 f ξ) x = ∫ y, 𝓕⁻ m (x - y) * f y := by
  let g : R3 → ℂ := fun ξ => 𝐞 (inner ℝ ξ x) • m ξ
  have hg : Integrable g := by
    simpa only [g, inner_neg_right, neg_neg] using
      (Real.fourierIntegral_convergent_iff (-x)).mpr hm
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ R3) Real.continuous_fourierChar continuous_inner hf hg
  simp only [flip_innerₗ] at hswap
  change (∫ ξ, 𝓕 f ξ • g ξ) = ∫ y, f y • 𝓕 g y at hswap
  have htrans (y : R3) : 𝓕 g y = 𝓕⁻ m (x - y) := by
    rw [Real.fourier_eq, Real.fourierInv_eq]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [g, smul_smul, ← AddChar.map_add_eq_mul, inner_sub_right]
    congr 2
    ring
  calc
    _ = ∫ ξ, 𝓕 f ξ • g ξ := by
      rw [Real.fourierInv_eq]
      apply integral_congr_ae
      filter_upwards with ξ
      simp only [g, Circle.smul_def, smul_eq_mul]
      ring
    _ = ∫ y, f y • 𝓕 g y := hswap
    _ = _ := by simp only [htrans, smul_eq_mul, mul_comm]

theorem bochnerRiesz_eq_kernel_convolution {δ : ℝ} (hδ : 0 < δ)
    (f : SchwartzMap R3 ℂ) (x : R3) :
    bochnerRiesz δ f x = ∫ y, brKernel δ (x - y) * f y := by
  rw [Submission.Seed.BR3.bochnerRiesz_eq_fourierInv,
    fourierInv_mul_fourier_eq_convolution (Submission.Seed.BR3.integrable_brMult hδ)
      f.integrable]
  rfl

theorem bochnerRiesz_l3_kernel_bound {δ : ℝ} (hδ : 0 < δ)
    (f : SchwartzMap R3 ℂ) :
    eLpNorm (bochnerRiesz δ f) 3 volume ≤
      eLpNorm (brKernel δ) 1 volume * eLpNorm (⇑f) 3 volume := by
  have hfun : bochnerRiesz δ f = fun x => ∫ y, brKernel δ y * f (x - y) := by
    funext x
    rw [bochnerRiesz_eq_kernel_convolution hδ f]
    simpa [sub_sub_cancel, mul_comm] using
      (integral_sub_left_eq_self (fun y => brKernel δ y * f (x - y)) volume x)
  rw [hfun]
  exact young_l1_l3 (continuous_brKernel hδ).measurable f.continuous.measurable

theorem bochnerRiesz_l3_of_integrable_kernel {δ : ℝ} (hδ : 0 < δ)
    (hK : Integrable (brKernel δ)) :
    ∃ C : ℝ, ∀ f : SchwartzMap R3 ℂ,
      eLpNorm (bochnerRiesz δ f) 3 volume ≤ ENNReal.ofReal C * eLpNorm (⇑f) 3 volume := by
  refine ⟨∫ x, ‖brKernel δ x‖, fun f => ?_⟩
  rw [ofReal_integral_norm_eq_lintegral_enorm hK,
    ← eLpNorm_one_eq_lintegral_enorm hK.aestronglyMeasurable]
  exact bochnerRiesz_l3_kernel_bound hδ f

/-- The canonical A3 statement, expanded into the problem's vocabulary. -/
theorem kernel_representation (δ : ℝ) (hδ : 0 < δ)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    bochnerRiesz δ (⇑f) x = ∫ y : EuclideanSpace ℝ (Fin 3),
      (∫ ξ : EuclideanSpace ℝ (Fin 3),
        ((max (1 - ‖ξ‖ ^ 2) 0 ^ δ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (x - y) ξ : ℝ))) * f y := by
  simpa only [brKernel_eq_integral, Submission.Seed.BR3.brMult] using
    bochnerRiesz_eq_kernel_convolution hδ f x

end Submission.Lib.BR3Convolution
