import Mathlib

/-!
Adapted from: here:root

Measurable changes of phase for the oscillatory-integral route to Bochner--Riesz.
The pinned `eLpNorm` tests strong measurability before taking the norm integral,
so the measurability of the factor is an essential hypothesis.
-/

open MeasureTheory
open scoped ENNReal

namespace Submission.Lib.BR3Phase

/-- Multiplying by an almost everywhere measurable unit preserves strong measurability. -/
theorem aestronglyMeasurable_unit_mul_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u f : α → ℂ} (hu : AEStronglyMeasurable u μ)
    (hu1 : ∀ᵐ x ∂μ, ‖u x‖ = 1) :
    AEStronglyMeasurable (fun x => u x * f x) μ ↔ AEStronglyMeasurable f μ := by
  constructor
  · intro h
    apply (hu.inv₀.mul h).congr
    filter_upwards [hu1] with x hx
    have hx0 : u x ≠ 0 := by
      intro hx0
      simp [hx0] at hx
    simp [hx0]
  · exact hu.mul

/-- The full extended Lp norm is invariant under a measurable unit factor, even
when the function itself fails to be strongly measurable. -/
theorem eLpNorm_unit_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℂ} (hu : AEStronglyMeasurable u μ) (hu1 : ∀ᵐ x ∂μ, ‖u x‖ = 1)
    (f : α → ℂ) (p : ℝ≥0∞) :
    eLpNorm (fun x => u x * f x) p μ = eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · apply eLpNorm_congr_norm_ae (hu.mul hf) hf
    filter_upwards [hu1] with x hx
    simp only [Pi.mul_apply, norm_mul, hx, one_mul]
  · have huf : ¬ AEStronglyMeasurable (fun x => u x * f x) μ := by
      simpa only [aestronglyMeasurable_unit_mul_iff hu hu1] using hf
    simp only [eLpNorm_of_not_aestronglyMeasurable hf,
      eLpNorm_of_not_aestronglyMeasurable huf]

/-- A measurable real phase gives a unit factor for every real frequency. -/
theorem eLpNorm_exp_phase_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {θ : α → ℝ} (hθ : AEMeasurable θ μ) (lam : ℝ) (f : α → ℂ) (p : ℝ≥0∞) :
    eLpNorm (fun x => Complex.exp (Complex.I * ((lam * θ x : ℝ) : ℂ)) * f x) p μ =
      eLpNorm f p μ := by
  apply eLpNorm_unit_mul
  · exact ((aemeasurable_const.mul
      (Complex.continuous_ofReal.measurable.comp_aemeasurable
        (aemeasurable_const.mul hθ))).cexp).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => Complex.norm_exp_I_mul_ofReal _

/-- Joint measurability of phase, amplitude and input suffices for the output's
strong measurability; no integrability assumption is needed for this fact. -/
theorem stronglyMeasurable_oscillatoryIntegral {Q V : Type*}
    [MeasurableSpace Q] [MeasurableSpace V] {μ : Measure V} [SFinite μ]
    {Φ : Q × V → ℝ} {B : Q × V → ℂ} {f : V → ℂ}
    (hΦ : Measurable Φ) (hB : Measurable B) (hf : Measurable f) (lam : ℝ) :
    StronglyMeasurable (fun q =>
      ∫ v, Complex.exp (Complex.I * ((lam * Φ (q, v) : ℝ) : ℂ)) * B (q, v) * f v ∂μ) := by
  apply StronglyMeasurable.integral_prod_right
  exact (((measurable_const.mul ((measurable_const.mul hΦ).complex_ofReal)).cexp.mul hB).mul
    (hf.comp measurable_snd)).stronglyMeasurable

/-- An almost everywhere strongly measurable input has a strongly measurable
output too: the same measurable representative works at every parameter. -/
theorem stronglyMeasurable_oscillatoryIntegral_aeInput {Q V : Type*}
    [MeasurableSpace Q] [MeasurableSpace V] {μ : Measure V} [SFinite μ]
    {Φ : Q × V → ℝ} {B : Q × V → ℂ} {f : V → ℂ}
    (hΦ : Measurable Φ) (hB : Measurable B) (hf : AEStronglyMeasurable f μ) (lam : ℝ) :
    StronglyMeasurable (fun q =>
      ∫ v, Complex.exp (Complex.I * ((lam * Φ (q, v) : ℝ) : ℂ)) * B (q, v) * f v ∂μ) := by
  have heq : (fun q =>
      ∫ v, Complex.exp (Complex.I * ((lam * Φ (q, v) : ℝ) : ℂ)) * B (q, v) * f v ∂μ) =
      (fun q => ∫ v, Complex.exp (Complex.I * ((lam * Φ (q, v) : ℝ) : ℂ)) *
        B (q, v) * hf.mk f v ∂μ) := by
    funext q
    exact integral_congr_ae (hf.ae_eq_mk.mono fun v hv =>
      congrArg (fun z : ℂ =>
        Complex.exp (Complex.I * ((lam * Φ (q, v) : ℝ) : ℂ)) * B (q, v) * z) hv)
  rw [heq]
  exact stronglyMeasurable_oscillatoryIntegral hΦ hB hf.measurable_mk lam

/-- Equal gradients determine a phase up to its value at a base point. -/
theorem sub_eq_sub_of_hasGradientAt {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {φ ψ : V → ℝ} {ζ : V → V}
    (hφ : ∀ v, HasGradientAt φ (ζ v) v) (hψ : ∀ v, HasGradientAt ψ (ζ v) v)
    (v v₀ : V) : φ v - ψ v = φ v₀ - ψ v₀ := by
  have hd (v : V) : HasFDerivAt (fun w => φ w - ψ w) (0 : V →L[ℝ] ℝ) v := by
    convert! (hφ v).hasFDerivAt.sub (hψ v).hasFDerivAt using 1
    simp
  exact is_const_of_fderiv_eq_zero (fun w => (hd w).differentiableAt)
    (fun w => (hd w).fderiv) v v₀

/-- A phase offset factors out of the oscillatory integral.  Phase equality is
needed only where the amplitude is nonzero. -/
theorem oscillatoryIntegral_phase_offset {Q V : Type*} [MeasurableSpace V]
    {μ : Measure V} (Φ Ψ : Q × V → ℝ) (θ : Q → ℝ) (B : Q × V → ℂ)
    (f : V → ℂ) (lam : ℝ)
    (hphase : ∀ q v, B (q, v) ≠ 0 → Φ (q, v) = Ψ (q, v) + θ q) (q : Q) :
    (∫ v, Complex.exp (Complex.I * ((lam * Φ (q, v) : ℝ) : ℂ)) * B (q, v) * f v ∂μ) =
      Complex.exp (Complex.I * ((lam * θ q : ℝ) : ℂ)) *
        ∫ v, Complex.exp (Complex.I * ((lam * Ψ (q, v) : ℝ) : ℂ)) * B (q, v) * f v ∂μ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  by_cases hB : B (q, v) = 0
  · simp only [hB, mul_zero, zero_mul]
  · rw [hphase q v hB]
    have he : (Complex.I * ((lam * (Ψ (q, v) + θ q) : ℝ) : ℂ)) =
        Complex.I * ((lam * θ q : ℝ) : ℂ) +
          Complex.I * ((lam * Ψ (q, v) : ℝ) : ℂ) := by push_cast; ring
    rw [he, Complex.exp_add]
    ring

/-- Measurability of the phase offset restores equality of the full extended
Lp norms, including the measurability test in their definition. -/
theorem eLpNorm_oscillatoryIntegral_phase_offset {Q V : Type*}
    [MeasurableSpace Q] [MeasurableSpace V] {μ : Measure V} {ν : Measure Q}
    (Φ Ψ : Q × V → ℝ) (θ : Q → ℝ) (B : Q × V → ℂ) (f : V → ℂ)
    (hθ : AEMeasurable θ ν) (lam : ℝ) (p : ℝ≥0∞)
    (hphase : ∀ q v, B (q, v) ≠ 0 → Φ (q, v) = Ψ (q, v) + θ q) :
    eLpNorm (fun q => ∫ v,
      Complex.exp (Complex.I * ((lam * Φ (q, v) : ℝ) : ℂ)) * B (q, v) * f v ∂μ) p ν =
    eLpNorm (fun q => ∫ v,
      Complex.exp (Complex.I * ((lam * Ψ (q, v) : ℝ) : ℂ)) * B (q, v) * f v ∂μ) p ν := by
  simp_rw [oscillatoryIntegral_phase_offset Φ Ψ θ B f lam hphase]
  exact eLpNorm_exp_phase_mul hθ lam _ p

/-- Normalizing a jointly measurable phase at a fixed input point preserves
the full extended Lp norm. -/
theorem eLpNorm_oscillatoryIntegral_normalize {Q V : Type*}
    [MeasurableSpace Q] [MeasurableSpace V] {μ : Measure V} {ν : Measure Q}
    (Φ : Q × V → ℝ) (hΦ : Measurable Φ) (B : Q × V → ℂ) (f : V → ℂ)
    (v₀ : V) (lam : ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun q => ∫ v,
      Complex.exp (Complex.I * ((lam * Φ (q, v) : ℝ) : ℂ)) * B (q, v) * f v ∂μ) p ν =
    eLpNorm (fun q => ∫ v,
      Complex.exp (Complex.I * ((lam * (Φ (q, v) - Φ (q, v₀)) : ℝ) : ℂ)) *
        B (q, v) * f v ∂μ) p ν := by
  apply eLpNorm_oscillatoryIntegral_phase_offset Φ
    (fun qv => Φ qv - Φ (qv.1, v₀)) (fun q => Φ (q, v₀)) B f
    (hΦ.comp (measurable_id.prodMk measurable_const)).aemeasurable lam p
  intro q v _
  exact (sub_add_cancel _ _).symm

/-- Phase normalization leaves its gradient in the integration variable intact. -/
theorem hasGradientAt_phase_normalize {Q V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (Φ : Q → V → ℝ) (ζ : Q → V → V)
    {q : Q} {v : V} (hΦ : HasGradientAt (Φ q) (ζ q v) v) (v₀ : V) :
    HasGradientAt (fun w => Φ q w - Φ q v₀) (ζ q v) v :=
  hasGradientAt_iff_hasFDerivAt.mpr (hΦ.hasFDerivAt.sub_const (Φ q v₀))

end Submission.Lib.BR3Phase
