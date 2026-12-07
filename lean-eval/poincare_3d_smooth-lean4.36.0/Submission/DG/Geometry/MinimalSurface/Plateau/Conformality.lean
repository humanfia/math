-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Fourier/PeriodicVariations.lean, DifferentialGeometry/Analysis/Integration/PolarDisk.lean, DifferentialGeometry/Analysis/Complex/HolomorphicMoments.lean, DifferentialGeometry/Analysis/Integration/Integral/Recovery.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/RecoveryStationarity.lean, DifferentialGeometry/Geometry/HarmonicMap/ChartSource.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/SmoothHarmonicMap.lean, DifferentialGeometry/Geometry/HarmonicMap/HopfDifferential.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Conformality.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Continuity
import Submission.DG.Analysis.Sobolev.Interpolation.BoundaryRecovery
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.RadialStationarity
import Submission.DG.Geometry.HarmonicMap.WeakEquation
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Submission.DG.Geometry.MinimalSurface.Plateau.Regularity.GradientHolder
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Classical
import Submission.DG.Geometry.MinimalSurface.Plateau.Regularity.WeakHarmonicMap
import Submission.DG.Analysis.Elliptic.Euclidean.SemilinearRegularity
import Submission.DG.Analysis.Schauder.Holder.QuadraticSource
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Divergence.Local
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Laplacian
import Submission.DG.Geometry.HarmonicMap.ChartTension
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskLocality
import Mathlib.Analysis.Complex.Conformal
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskCovariantCoordinates
import Submission.DG.Geometry.Metric.Pullback.Coefficients
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Attainment
import Submission.DG.Analysis.Sobolev.Euclidean.Gradient.QuadraticConvergence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Fourier/PeriodicVariations.lean ======
section


noncomputable section

open MeasureTheory
open scoped ComplexConjugate NNReal

namespace DifferentialGeometry.Analysis

private theorem hasDerivAt_sin_div_frequency {m : ℕ} (hm : 0 < m) (s : ℝ) :
    HasDerivAt (fun r : ℝ => Real.sin (2 * Real.pi * m * r) / (2 * Real.pi * m))
      (Real.cos (2 * Real.pi * m * s)) s := by
  have hfreq : 2 * Real.pi * (m : ℝ) ≠ 0 := by positivity
  simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hfreq] using
    (((hasDerivAt_id s).const_mul (2 * Real.pi * m)).sin).div_const (2 * Real.pi * m)

private theorem hasDerivAt_neg_cos_div_frequency {m : ℕ} (hm : 0 < m) (s : ℝ) :
    HasDerivAt (fun r : ℝ => -Real.cos (2 * Real.pi * m * r) / (2 * Real.pi * m))
      (Real.sin (2 * Real.pi * m * s)) s := by
  have hfreq : 2 * Real.pi * (m : ℝ) ≠ 0 := by positivity
  simpa only [id_eq, Pi.neg_apply, mul_one, neg_mul, neg_neg, mul_div_cancel_right₀ _ hfreq] using
    ((((hasDerivAt_id s).const_mul (2 * Real.pi * m)).cos).neg).div_const
      (2 * Real.pi * m)

private theorem periodic_sin_div_frequency (m : ℕ) :
    Function.Periodic
      (fun s : ℝ => Real.sin (2 * Real.pi * m * s) / (2 * Real.pi * m)) 1 := by
  intro s
  dsimp only
  rw [show 2 * Real.pi * (m : ℝ) * (s + 1) =
    2 * Real.pi * m * s + m * (2 * Real.pi) by ring, Real.sin_add_nat_mul_two_pi]

private theorem periodic_neg_cos_div_frequency (m : ℕ) :
    Function.Periodic
      (fun s : ℝ => -Real.cos (2 * Real.pi * m * s) / (2 * Real.pi * m)) 1 := by
  intro s
  dsimp only
  rw [show 2 * Real.pi * (m : ℝ) * (s + 1) =
    2 * Real.pi * m * s + m * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi]

private theorem lipschitzWith_sin_div_frequency {m : ℕ} (hm : 0 < m) :
    LipschitzWith 1
      (fun s : ℝ => Real.sin (2 * Real.pi * m * s) / (2 * Real.pi * m)) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun s => (hasDerivAt_sin_div_frequency hm s).differentiableAt)
  intro s
  rw [(hasDerivAt_sin_div_frequency hm s).deriv]
  exact_mod_cast Real.abs_cos_le_one (2 * Real.pi * m * s)

private theorem lipschitzWith_neg_cos_div_frequency {m : ℕ} (hm : 0 < m) :
    LipschitzWith 1
      (fun s : ℝ => -Real.cos (2 * Real.pi * m * s) / (2 * Real.pi * m)) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun s => (hasDerivAt_neg_cos_div_frequency hm s).differentiableAt)
  intro s
  rw [(hasDerivAt_neg_cos_div_frequency hm s).deriv]
  exact_mod_cast Real.abs_sin_le_one (2 * Real.pi * m * s)

private theorem conj_exp_mul_I_pow (θ : ℝ) (m : ℕ) :
    conj (Complex.exp ((θ : ℂ) * Complex.I)) ^ m =
      (Real.cos ((m : ℝ) * θ) : ℂ) - (Real.sin ((m : ℝ) * θ) : ℂ) * Complex.I := by
  rw [← map_pow, ← Complex.exp_nat_mul]
  have he : (m : ℂ) * ((θ : ℂ) * Complex.I) = ((m * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_ofReal_mul_I]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem integral_fourier_eq_zero_of_periodic_variations
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (θ : P → ℝ) (hθ : AEMeasurable θ μ) {F : P → ℝ} (hF : Integrable F μ)
    (hvariation : ∀ ψ : ℝ → ℝ, Differentiable ℝ ψ →
      (∃ C : ℝ≥0, LipschitzWith C ψ) → Function.Periodic ψ 1 →
      (∫ p, deriv ψ (θ p / (2 * Real.pi)) * F p ∂μ) = 0)
    {m : ℕ} (hm : 0 < m) :
    (∫ p, (F p : ℂ) * conj (Complex.exp ((θ p : ℂ) * Complex.I)) ^ m ∂μ) = 0 := by
  have hcos := hvariation
    (fun s : ℝ => Real.sin (2 * Real.pi * m * s) / (2 * Real.pi * m))
    (fun s => (hasDerivAt_sin_div_frequency hm s).differentiableAt)
    ⟨1, lipschitzWith_sin_div_frequency hm⟩ (periodic_sin_div_frequency m)
  have hsin := hvariation
    (fun s : ℝ => -Real.cos (2 * Real.pi * m * s) / (2 * Real.pi * m))
    (fun s => (hasDerivAt_neg_cos_div_frequency hm s).differentiableAt)
    ⟨1, lipschitzWith_neg_cos_div_frequency hm⟩ (periodic_neg_cos_div_frequency m)
  have harg (r : ℝ) : 2 * Real.pi * (m : ℝ) * (r / (2 * Real.pi)) = m * r := by
    field_simp
  simp only [(hasDerivAt_sin_div_frequency hm _).deriv, harg] at hcos
  simp only [(hasDerivAt_neg_cos_div_frequency hm _).deriv, harg] at hsin
  have hem : AEStronglyMeasurable
      (fun p => conj (Complex.exp ((θ p : ℂ) * Complex.I)) ^ m) μ := by
    have he := (Complex.continuous_exp.measurable.comp_aemeasurable
      ((Complex.measurable_ofReal.comp_aemeasurable hθ).mul_const Complex.I)).aestronglyMeasurable
    exact (Complex.continuous_conj.comp_aestronglyMeasurable he).pow m
  have he_bound : ∀ᵐ p ∂μ, ‖conj (Complex.exp ((θ p : ℂ) * Complex.I)) ^ m‖ ≤ (1 : ℝ) := by
    filter_upwards with p
    simp only [norm_pow, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, one_pow, le_refl]
  have hi := hF.ofReal.mul_bdd hem he_bound
  apply Complex.ext
  · change (∫ p, (F p : ℂ) * conj (Complex.exp ((θ p : ℂ) * Complex.I)) ^ m ∂μ).re = 0
    have hre := integral_re hi
    change (∫ p, ((F p : ℂ) * conj (Complex.exp ((θ p : ℂ) * Complex.I)) ^ m).re ∂μ) =
      (∫ p, (F p : ℂ) * conj (Complex.exp ((θ p : ℂ) * Complex.I)) ^ m ∂μ).re at hre
    rw [← hre]
    calc
      _ = ∫ p, Real.cos (m * θ p) * F p ∂μ := by
        apply integral_congr_ae
        filter_upwards with p
        rw [conj_exp_mul_I_pow]
        simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          mul_one, sub_zero]
        ring
      _ = 0 := hcos
  · change (∫ p, (F p : ℂ) * conj (Complex.exp ((θ p : ℂ) * Complex.I)) ^ m ∂μ).im = 0
    have him := integral_im hi
    change (∫ p, ((F p : ℂ) * conj (Complex.exp ((θ p : ℂ) * Complex.I)) ^ m).im ∂μ) =
      (∫ p, (F p : ℂ) * conj (Complex.exp ((θ p : ℂ) * Complex.I)) ^ m ∂μ).im at him
    rw [← him]
    calc
      _ = ∫ p, -(Real.sin (m * θ p) * F p) ∂μ := by
        apply integral_congr_ae
        filter_upwards with p
        rw [conj_exp_mul_I_pow]
        simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          mul_one, zero_sub]
        ring
      _ = 0 := by rw [integral_neg, hsin, neg_zero]

private theorem integrable_radial_real_part
    {h : ℂ → ℂ} (hh : IntegrableOn h (Metric.ball 0 1)) :
    IntegrableOn (fun z => (h z * Complex.exp ((z.arg : ℂ) * Complex.I) ^ 2).re)
      (Metric.ball 0 1) := by
  have hem : AEStronglyMeasurable
      (fun z : ℂ => Complex.exp ((z.arg : ℂ) * Complex.I) ^ 2)
        (volume.restrict (Metric.ball 0 1)) :=
    ((Complex.continuous_exp.measurable.comp
      ((Complex.measurable_ofReal.comp Complex.measurable_arg).mul_const Complex.I)).pow_const 2).aestronglyMeasurable
  have he_bound : ∀ᵐ z : ℂ ∂(volume.restrict (Metric.ball 0 1)),
      ‖Complex.exp ((z.arg : ℂ) * Complex.I) ^ 2‖ ≤ (1 : ℝ) := by
    filter_upwards with z
    simp only [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, le_refl]
  exact (hh.mul_bdd hem he_bound).re

theorem integrable_radial_fourier_moment
    {h : ℂ → ℂ} (hh : IntegrableOn h (Metric.ball 0 1)) (m : ℕ) :
    IntegrableOn (fun z =>
      ((h z * Complex.exp ((z.arg : ℂ) * Complex.I) ^ 2).re : ℂ) *
        conj (Complex.exp ((z.arg : ℂ) * Complex.I)) ^ m) (Metric.ball 0 1) := by
  have he : AEStronglyMeasurable
      (fun z : ℂ => Complex.exp ((z.arg : ℂ) * Complex.I))
        (volume.restrict (Metric.ball 0 1)) :=
    (Complex.continuous_exp.measurable.comp
      ((Complex.measurable_ofReal.comp Complex.measurable_arg).mul_const Complex.I)).aestronglyMeasurable
  have hem := (Complex.continuous_conj.comp_aestronglyMeasurable he).pow m
  have he_bound : ∀ᵐ z : ℂ ∂(volume.restrict (Metric.ball 0 1)),
      ‖conj (Complex.exp ((z.arg : ℂ) * Complex.I)) ^ m‖ ≤ (1 : ℝ) := by
    filter_upwards with z
    simp only [norm_pow, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, one_pow, le_refl]
  exact (integrable_radial_real_part hh).ofReal.mul_bdd hem he_bound

theorem integral_radial_fourier_eq_zero_of_periodic_variations
    {h : ℂ → ℂ} (hh : IntegrableOn h (Metric.ball 0 1))
    (hvariation : ∀ ψ : ℝ → ℝ, Differentiable ℝ ψ →
      (∃ C : ℝ≥0, LipschitzWith C ψ) → Function.Periodic ψ 1 →
      (∫ z in Metric.ball 0 1, deriv ψ (z.arg / (2 * Real.pi)) *
        (h z * Complex.exp ((z.arg : ℂ) * Complex.I) ^ 2).re) = 0)
    (n : ℕ) :
    (∫ z in Metric.ball 0 1,
      ((h z * Complex.exp ((z.arg : ℂ) * Complex.I) ^ 2).re : ℂ) *
        conj (Complex.exp ((z.arg : ℂ) * Complex.I)) ^ (n + 2)) = 0 := by
  exact integral_fourier_eq_zero_of_periodic_variations Complex.arg
    Complex.measurable_arg.aemeasurable (integrable_radial_real_part hh) hvariation (by positivity)

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Fourier/PeriodicVariations.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/PolarDisk.lean ======
section


noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem integrableOn_polar_of_integrableOn_ball
    {F : ℂ → E} {R : ℝ} (hF : IntegrableOn F (Metric.ball (0 : ℂ) R)) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • F (Complex.polarCoord.symm p))
      (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) := by
  let f : ℂ → E := (Metric.ball (0 : ℂ) R).indicator F
  have hfi : Integrable f := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hF
  let G : ℝ × ℝ → E := f ∘ Complex.measurableEquivRealProd.symm
  have hG : Integrable G :=
    Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable hfi
  have hpolar := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    polarCoord.open_target.measurableSet
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    polarCoord.symm.injOn G).mp hG.integrableOn
  have hsub : Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    intro p hp
    exact ⟨hp.1.1, hp.2⟩
  apply (hpolar.mono_set hsub).congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  have hz : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) R := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
      abs_of_pos hp.1.1] using hp.1.2
  simp only [det_fderivPolarCoordSymm, abs_of_pos hp.1.1, G, Function.comp_apply,
    Complex.measurableEquivRealProd_symm_polarCoord_symm_apply, f, indicator_of_mem hz]

private theorem integral_ball_zero_eq_polar
    (F : ℂ → E) (R : ℝ) :
    (∫ z in Metric.ball (0 : ℂ) R, F z) =
      ∫ p in Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 • F (Complex.polarCoord.symm p) := by
  let A := Metric.ball (0 : ℂ) R
  let B : Set (ℝ × ℝ) := Iio R ×ˢ (univ : Set ℝ)
  have hB : MeasurableSet B := measurableSet_Iio.prod MeasurableSet.univ
  rw [← integral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  have heq : (∫ p in polarCoord.target, p.1 • A.indicator F (Complex.polarCoord.symm p)) =
      ∫ p in polarCoord.target, B.indicator
        (fun p => p.1 • F (Complex.polarCoord.symm p)) p := by
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    have hp0 : 0 < p.1 := hp.1
    have hm : Complex.polarCoord.symm p ∈ A ↔ p ∈ B := by
      simp only [A, B, Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
        abs_of_pos hp0, mem_prod, mem_Iio, mem_univ, and_true]
    by_cases h : p ∈ B
    · simp only [indicator_of_mem (hm.mpr h), indicator_of_mem h]
    · simp only [indicator_of_notMem (mt hm.mp h), indicator_of_notMem h, smul_zero]
  rw [heq, setIntegral_indicator hB]
  have hs : polarCoord.target ∩ B = Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    simp only [polarCoord_target, B, mem_inter_iff, mem_prod, mem_Ioi, mem_Iio,
      mem_univ, and_true, mem_Ioo]
    tauto
  rw [hs]

theorem integral_ball_zero_eq_integral_circle
    {F : ℂ → E} {R : ℝ} (hF : IntegrableOn F (Metric.ball (0 : ℂ) R)) :
    (∫ z in Metric.ball (0 : ℂ) R, F z) =
      ∫ r in Ioo (0 : ℝ) R, r • ∫ θ in Ioo (-Real.pi) Real.pi, F (circleMap 0 r θ) := by
  have hi := integrableOn_polar_of_integrableOn_ball hF
  rw [integral_ball_zero_eq_polar F R, Measure.volume_eq_prod,
    setIntegral_prod _ (by simpa only [Measure.volume_eq_prod] using hi)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hp (θ : ℝ) : Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
    simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  simp_rw [hp]
  rw [integral_smul]

variable [CompleteSpace E]

theorem integral_unit_disk_eq_of_circle_integral
    {F : ℂ → E} (hF : IntegrableOn F (Metric.ball (0 : ℂ) 1))
    (n : ℕ) (c : E)
    (hcircle : ∀ r ∈ Ioo (0 : ℝ) 1,
      (∫ θ in Ioo (-Real.pi) Real.pi, F (circleMap 0 r θ)) = r ^ n • c) :
    (∫ z in Metric.ball (0 : ℂ) 1, F z) = (1 / ((n : ℝ) + 2)) • c := by
  rw [integral_ball_zero_eq_integral_circle hF]
  have hradial : (∫ r in Ioo (0 : ℝ) 1, r • ∫ θ in Ioo (-Real.pi) Real.pi,
      F (circleMap 0 r θ)) = ∫ r in Ioo (0 : ℝ) 1, r ^ (n + 1) • c := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    change r • (∫ θ in Ioo (-Real.pi) Real.pi, F (circleMap 0 r θ)) = r ^ (n + 1) • c
    rw [hcircle r hr, smul_smul, pow_succ']
  rw [hradial, integral_smul_const]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp [integral_pow, Nat.cast_add, Nat.cast_one]
  ring

theorem integral_unit_disk_eq_of_complex_circle_integral
    {F : ℂ → ℂ} (hF : IntegrableOn F (Metric.ball (0 : ℂ) 1))
    (n : ℕ) (c : ℂ)
    (hcircle : ∀ r ∈ Ioo (0 : ℝ) 1,
      (∫ θ in Ioo (-Real.pi) Real.pi, F (circleMap 0 r θ)) = c * (r : ℂ) ^ n) :
    (∫ z in Metric.ball (0 : ℂ) 1, F z) = c / ((n : ℂ) + 2) := by
  have hc : ∀ r ∈ Ioo (0 : ℝ) 1,
      (∫ θ in Ioo (-Real.pi) Real.pi, F (circleMap 0 r θ)) = r ^ n • c := by
    intro r hr
    rw [hcircle r hr, Complex.real_smul, Complex.ofReal_pow, mul_comm]
  rw [integral_unit_disk_eq_of_circle_integral hF n c hc, Complex.real_smul]
  push_cast
  ring

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/PolarDisk.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/HolomorphicMoments.lean ======
section


section

namespace DifferentialGeometry.Analysis

theorem integral_circleMap_mul_pow_eq_zero {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ h (Metric.ball 0 r)) (k : ℕ) :
    (∫ θ in 0..2 * Real.pi, h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (k + 1)) = 0 := by
  have hg : DiffContOnCl ℂ (fun z : ℂ => z ^ k * h z) (Metric.ball 0 r) := by
    simpa only [smul_eq_mul, Pi.pow_apply, id_eq] using (differentiable_id.pow k).diffContOnCl.smul hf
  have hz := hg.circleIntegral_eq_zero hr.le
  have hfactor : (∮ z in C(0, r), z ^ k * h z) =
      ((r : ℂ) ^ (k + 1) * Complex.I) *
        ∫ θ in 0..2 * Real.pi, h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (k + 1) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ hθ
    simp only [deriv_circleMap, smul_eq_mul]
    have hcircle : circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ := by
      simp [circleMap_zero]
    simp only [hcircle, mul_pow, pow_succ]
    ring
  rw [hfactor] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')) Complex.I_ne_zero)

end DifferentialGeometry.Analysis

end

section

open MeasureTheory Set
open scoped ComplexConjugate

namespace DifferentialGeometry.Analysis

theorem integral_circleMap_mul_conj_pow {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ h (Metric.ball 0 r)) (n : ℕ) :
    (∫ θ in 0..2 * Real.pi, h (circleMap 0 r θ) * conj (circleMap 0 1 θ) ^ n) =
      (2 * (Real.pi : ℂ) * (r : ℂ) ^ n / (n.factorial : ℂ)) * iteratedDeriv n h 0 := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hkernel (θ : ℝ) :
      deriv (circleMap 0 r) θ *
          ((1 / circleMap 0 r θ ^ (n + 1)) * h (circleMap 0 r θ)) =
        (Complex.I / (r : ℂ) ^ n) *
          (h (circleMap 0 r θ) * conj (circleMap 0 1 θ) ^ n) := by
    have he : circleMap 0 1 θ ≠ 0 := circleMap_ne_center (by norm_num : (1 : ℝ) ≠ 0)
    have hconj : conj (circleMap 0 1 θ) = (circleMap 0 1 θ)⁻¹ :=
      (Complex.inv_eq_conj (by simp)).symm
    have hcircle : circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ := by
      simp [circleMap_zero]
    rw [deriv_circleMap, hconj, hcircle]
    simp only [mul_pow, pow_succ, inv_pow]
    field_simp [hrC, he]
  have hcauchy := DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hr n hf
  simp only [circleIntegral, sub_zero, smul_eq_mul] at hcauchy
  simp_rw [hkernel] at hcauchy
  rw [intervalIntegral.integral_const_mul] at hcauchy
  apply mul_left_cancel₀ (div_ne_zero Complex.I_ne_zero (pow_ne_zero n hrC))
  calc
    _ = (2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) *
        iteratedDeriv n h 0 := hcauchy
    _ = _ := by field_simp [hrC, hfac]

end DifferentialGeometry.Analysis

end

section

open MeasureTheory Set
open scoped ComplexConjugate

namespace DifferentialGeometry.Analysis

theorem integral_re_circleMap_mul_sq_mul_conj_pow
    {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ h (Metric.ball 0 r)) (n : ℕ) :
    (∫ θ in 0..2 * Real.pi,
      (((h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ 2).re : ℝ) : ℂ) *
        conj (circleMap 0 1 θ) ^ (n + 2)) =
      ((Real.pi : ℂ) * (r : ℂ) ^ n / (n.factorial : ℂ)) * iteratedDeriv n h 0 := by
  have hcont : Continuous (fun θ => h (circleMap 0 r θ)) :=
    hf.continuousOn_ball.comp_continuous (continuous_circleMap 0 r)
      (fun θ => circleMap_mem_closedBall 0 hr.le θ)
  have hneg : IntervalIntegrable (fun θ =>
      h (circleMap 0 r θ) * conj (circleMap 0 1 θ) ^ n) volume 0 (2 * Real.pi) :=
    (hcont.mul ((Complex.continuous_conj.comp (continuous_circleMap 0 1)).pow n)).intervalIntegrable _ _
  have hpos : IntervalIntegrable (fun θ =>
      conj (h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (n + 4)))
      volume 0 (2 * Real.pi) :=
    (Complex.continuous_conj.comp (hcont.mul ((continuous_circleMap 0 1).pow (n + 4)))).intervalIntegrable _ _
  have hsplit (θ : ℝ) :
      (((h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ 2).re : ℝ) : ℂ) *
          conj (circleMap 0 1 θ) ^ (n + 2) =
        (h (circleMap 0 r θ) * conj (circleMap 0 1 θ) ^ n +
          conj (h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (n + 4))) / 2 := by
    have he : circleMap 0 1 θ ≠ 0 := circleMap_ne_center (by norm_num : (1 : ℝ) ≠ 0)
    have hconj : conj (circleMap 0 1 θ) = (circleMap 0 1 θ)⁻¹ :=
      (Complex.inv_eq_conj (by simp)).symm
    rw [Complex.re_eq_add_conj]
    simp only [map_mul, map_pow, hconj, pow_add, inv_pow]
    field_simp [he]
  have hzero : (∫ θ in 0..2 * Real.pi,
      conj (h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ (n + 4))) = 0 := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_conj,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hz := integral_circleMap_mul_pow_eq_zero hr
      hf (n + 3)
    simpa only [Nat.add_assoc, Nat.reduceAdd, map_zero] using congrArg conj hz
  simp_rw [hsplit]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hneg hpos,
    integral_circleMap_mul_conj_pow hr hf n, hzero]
  ring


theorem setIntegral_re_circleMap_mul_sq_mul_conj_pow
    {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ h (Metric.ball 0 r)) (n : ℕ) :
    (∫ θ in Ioo (-Real.pi) Real.pi,
      (((h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ 2).re : ℝ) : ℂ) *
        conj (circleMap 0 1 θ) ^ (n + 2)) =
      ((Real.pi : ℂ) * (r : ℂ) ^ n / (n.factorial : ℂ)) * iteratedDeriv n h 0 := by
  let f : ℝ → ℂ := fun θ =>
    (((h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ 2).re : ℝ) : ℂ) *
      conj (circleMap 0 1 θ) ^ (n + 2)
  have hp : Function.Periodic f (2 * Real.pi) := by
    intro θ
    dsimp only [f]
    rw [periodic_circleMap 0 r θ, periodic_circleMap 0 1 θ]
  have hshift := hp.intervalIntegral_add_eq (-Real.pi) 0
  simp only [zero_add] at hshift
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hend, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo] at hshift
  exact hshift.trans (integral_re_circleMap_mul_sq_mul_conj_pow hr hf n)

theorem setIntegral_re_circleMap_exp_arg_sq_mul_conj_pow
    {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ h (Metric.ball 0 r)) (n : ℕ) :
    (∫ θ in Ioo (-Real.pi) Real.pi,
      (((h (circleMap 0 r θ) *
        Complex.exp ((Complex.arg (circleMap 0 r θ) : ℂ) * Complex.I) ^ 2).re : ℝ) : ℂ) *
        conj (Complex.exp ((Complex.arg (circleMap 0 r θ) : ℂ) * Complex.I)) ^ (n + 2)) =
      (((Real.pi : ℂ) / (n.factorial : ℂ)) * iteratedDeriv n h 0) * (r : ℂ) ^ n := by
  calc
    _ = ∫ θ in Ioo (-Real.pi) Real.pi,
        (((h (circleMap 0 r θ) * (circleMap 0 1 θ) ^ 2).re : ℝ) : ℂ) *
          conj (circleMap 0 1 θ) ^ (n + 2) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ hθ
      have harg : Complex.arg (circleMap 0 r θ) = θ := by
        rw [circleMap_zero, Complex.exp_mul_I]
        exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hθ.1, hθ.2.le⟩
      dsimp only
      rw [harg]
      simp [circleMap_zero]
    _ = _ := by
      rw [setIntegral_re_circleMap_mul_sq_mul_conj_pow hr hf n]
      ring

end DifferentialGeometry.Analysis

end

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ComplexConjugate NNReal

namespace DifferentialGeometry.Analysis

theorem integral_re_holomorphic_radial_moment
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hi : IntegrableOn h (Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    (∫ z in Metric.ball (0 : ℂ) 1,
      (((h z * Complex.exp ((Complex.arg z : ℂ) * Complex.I) ^ 2).re : ℝ) : ℂ) *
        conj (Complex.exp ((Complex.arg z : ℂ) * Complex.I)) ^ (n + 2)) =
      (((Real.pi : ℂ) / (n.factorial : ℂ)) * iteratedDeriv n h 0) / ((n : ℂ) + 2) := by
  apply integral_unit_disk_eq_of_complex_circle_integral
    (integrable_radial_fourier_moment hi (n + 2)) n
  intro r hr
  exact setIntegral_re_circleMap_exp_arg_sq_mul_conj_pow hr.1
    ((hh.mono (Metric.closedBall_subset_ball hr.2)).diffContOnCl_ball subset_rfl) n

theorem eq_zero_on_unit_disk_of_holomorphic_radial_variations
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hi : IntegrableOn h (Metric.ball (0 : ℂ) 1))
    (hvariation : ∀ ψ : ℝ → ℝ, Differentiable ℝ ψ →
      (∃ C : ℝ≥0, LipschitzWith C ψ) → Function.Periodic ψ 1 →
      (∫ z in Metric.ball (0 : ℂ) 1, deriv ψ (Complex.arg z / (2 * Real.pi)) *
        (h z * Complex.exp ((Complex.arg z : ℂ) * Complex.I) ^ 2).re) = 0) :
    EqOn h 0 (Metric.ball (0 : ℂ) 1) := by
  have hderiv (n : ℕ) : iteratedDeriv n h 0 = 0 := by
    have hmoment := integral_radial_fourier_eq_zero_of_periodic_variations hi hvariation n
    rw [integral_re_holomorphic_radial_moment hh hi n] at hmoment
    have hden : (n : ℂ) + 2 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 2).ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hmoment).resolve_right hden)).resolve_left
      (div_ne_zero hpi hfac)
  intro z hz
  have ht := Complex.taylorSeries_eq_on_ball' hz hh
  simp only [hderiv, mul_zero, zero_mul, tsum_zero] at ht
  exact ht.symm

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/HolomorphicMoments.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/Recovery.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace MeasureTheory

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem tendsto_integral_of_eq_on_core_of_integral_tendsto
    {μ : Measure X} {T : ℕ → Set X} (hT : ∀ n, MeasurableSet (T n))
    {e : X → ℝ} {en : ℕ → X → ℝ} (he : Integrable e μ)
    (hen : ∀ n, Integrable (en n) μ)
    {f : X → F} {fn : ℕ → X → F} (hf : Integrable f μ)
    (hfn : ∀ n, Integrable (fn n) μ)
    {C : ℝ} (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * e x)
    (hboundn : ∀ n, ∀ᵐ x ∂μ, ‖fn n x‖ ≤ C * en n x)
    (hcore : ∀ n, en n =ᵐ[μ.restrict (T n)] e)
    (hcoref : ∀ n, fn n =ᵐ[μ.restrict (T n)] f)
    (henergy : Tendsto (fun n => ∫ x, en n x ∂μ) atTop (𝓝 (∫ x, e x ∂μ)))
    (htail : Tendsto (fun n => ∫ x in (T n)ᶜ, e x ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, fn n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have htailn : Tendsto (fun n => ∫ x in (T n)ᶜ, en n x ∂μ) atTop (𝓝 0) := by
    have heq (n : ℕ) : (∫ x in (T n)ᶜ, en n x ∂μ) =
        (∫ x, en n x ∂μ) - (∫ x, e x ∂μ) + ∫ x in (T n)ᶜ, e x ∂μ := by
      have hn := integral_add_compl (hT n) (hen n)
      have h := integral_add_compl (hT n) he
      rw [integral_congr_ae (hcore n)] at hn
      linarith
    have h := (henergy.sub_const (∫ x, e x ∂μ)).add htail
    simpa only [sub_self, zero_add, ← heq] using h
  have htailfn (n : ℕ) : ‖∫ x in (T n)ᶜ, fn n x ∂μ‖ ≤
      C * ∫ x in (T n)ᶜ, en n x ∂μ := by
    calc
      _ ≤ ∫ x in (T n)ᶜ, C * en n x ∂μ :=
        norm_integral_le_of_norm_le ((hen n).restrict.const_mul C)
          (ae_restrict_of_ae (hboundn n))
      _ = _ := integral_const_mul _ _
  have htailf (n : ℕ) : ‖∫ x in (T n)ᶜ, f x ∂μ‖ ≤
      C * ∫ x in (T n)ᶜ, e x ∂μ := by
    calc
      _ ≤ ∫ x in (T n)ᶜ, C * e x ∂μ :=
        norm_integral_le_of_norm_le (he.restrict.const_mul C) (ae_restrict_of_ae hbound)
      _ = _ := integral_const_mul _ _
  have hdiff (n : ℕ) : (∫ x, fn n x ∂μ) - ∫ x, f x ∂μ =
      (∫ x in (T n)ᶜ, fn n x ∂μ) - ∫ x in (T n)ᶜ, f x ∂μ := by
    rw [← integral_add_compl (hT n) (hfn n), ← integral_add_compl (hT n) hf,
      integral_congr_ae (hcoref n)]
    abel
  have hlim : Tendsto (fun n => (∫ x, fn n x ∂μ) - ∫ x, f x ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_)
      (show Tendsto (fun n => C * (∫ x in (T n)ᶜ, en n x ∂μ) +
        C * ∫ x in (T n)ᶜ, e x ∂μ) atTop (𝓝 0) by
        simpa only [mul_zero, add_zero] using (htailn.const_mul C).add (htail.const_mul C))
    rw [hdiff]
    exact (norm_sub_le _ _).trans (add_le_add (htailfn n) (htailf n))
  simpa only [sub_add_cancel, zero_add] using hlim.add_const (∫ x, f x ∂μ)

end MeasureTheory

end

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/Recovery.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/RecoveryStationarity.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private def radialStress (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : ℂ → M) (ψ : ℝ → ℝ) (z : ℂ) : ℝ :=
  deriv ψ (Complex.arg z / (2 * Real.pi)) *
    (diskMapDirectionalEnergyDensity g U (fun z => radialDirection z) z -
      diskMapDirectionalEnergyDensity g U
        (fun z => Complex.I * (radialDirection z : ℂ)) z) / 2

private theorem norm_radialStress_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M)
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ) (z : ℂ) :
    ‖radialStress g U ψ z‖ ≤ (C : ℝ) * diskMapEnergyDensity g U z := by
  let A := diskMapDirectionalEnergyDensity g U (fun z => radialDirection z) z
  let B := diskMapDirectionalEnergyDensity g U (fun z => Complex.I * (radialDirection z : ℂ)) z
  have hA : 0 ≤ A := diskMapDirectionalEnergyDensity_nonneg g U _ z
  have hB : 0 ≤ B := diskMapDirectionalEnergyDensity_nonneg g U _ z
  have hsub : |A - B| ≤ A + B := by rw [abs_le]; constructor <;> linarith
  have hd : |deriv ψ (Complex.arg z / (2 * Real.pi))| ≤ (C : ℝ) :=
    norm_deriv_le_of_lipschitz hψ
  have hb := mul_le_mul hd hsub (abs_nonneg (A - B)) C.coe_nonneg
  rw [diskMapEnergyDensity_eq_radial_add_tangential]
  change ‖deriv ψ _ * (A - B) / 2‖ ≤ (C : ℝ) * ((A + B) / 2)
  rw [Real.norm_eq_abs, abs_div, abs_mul]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith

variable [FiniteDimensional ℝ E]

private theorem integrable_radialStress
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} (hU : Continuous U)
    {μ : Measure ℂ} (hE : Integrable (diskMapEnergyDensity g U) μ)
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ) :
    Integrable (radialStress g U ψ) μ := by
  have hA := measurable_diskMapDirectionalEnergyDensity g hU measurable_coe_radialDirection
  have hB := measurable_diskMapDirectionalEnergyDensity g hU
    (measurable_coe_radialDirection.const_mul Complex.I)
  have hd := (measurable_deriv ψ).comp (Complex.measurable_arg.div_const (2 * Real.pi))
  exact (hE.const_mul (C : ℝ)).mono' ((hd.mul (hA.sub hB)).div_const 2).aestronglyMeasurable
    (Eventually.of_forall fun z => norm_radialStress_le g U hψ z)

theorem tendsto_radialDiskEnergyFirstVariation_of_eqOn_exhausting_closedBall
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (q : C(closedDisk, M)) (qn : ℕ → C(closedDisk, M))
    {a : ℕ → ℝ} (ha : ∀ n, a n ≤ 1) (halim : Tendsto a atTop (𝓝 1))
    (hcore : ∀ n, EqOn (diskExtension (qn n)) (diskExtension q) (Metric.closedBall 0 (a n)))
    (hE : IntegrableOn (diskMapEnergyDensity g (diskExtension q)) (Metric.closedBall (0 : ℂ) 1))
    (hEn : ∀ n, IntegrableOn (diskMapEnergyDensity g (diskExtension (qn n)))
      (Metric.closedBall (0 : ℂ) 1))
    (henergy : Tendsto (fun n => riemannianDiskEnergy g (qn n)) atTop
      (𝓝 (riemannianDiskEnergy g q)))
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ) :
    Tendsto (fun n => radialDiskEnergyFirstVariation g (qn n) ψ) atTop
      (𝓝 (radialDiskEnergyFirstVariation g q ψ)) := by
  let μ := volume.restrict (Metric.closedBall (0 : ℂ) 1)
  let T := fun n => Metric.closedBall (0 : ℂ) (a n)
  have hrestrict (n : ℕ) : μ.restrict (T n) = volume.restrict (T n) := by
    rw [Measure.restrict_restrict measurableSet_closedBall,
      inter_eq_left.mpr (Metric.closedBall_subset_closedBall (ha n))]
  have hgerm (n : ℕ) : ∀ᵐ z ∂μ.restrict (T n),
      diskExtension (qn n) =ᶠ[𝓝 z] diskExtension q := by
    rw [hrestrict]
    filter_upwards [ae_mem_ball_of_measure_sphere_eq_zero
      (Measure.addHaar_sphere volume (0 : ℂ) (a n))] with z hz
    filter_upwards [Metric.closedBall_mem_nhds_of_mem hz] with w hw
    exact hcore n hw
  have hcoreE (n : ℕ) : diskMapEnergyDensity g (diskExtension (qn n)) =ᵐ[μ.restrict (T n)]
      diskMapEnergyDensity g (diskExtension q) := by
    filter_upwards [hgerm n] with z hz
    unfold diskMapEnergyDensity diskMapPartial
    rw [hz.mfderiv_eq, hz.eq_of_nhds]
    rfl
  have hcoreS (n : ℕ) : radialStress g (diskExtension (qn n)) ψ =ᵐ[μ.restrict (T n)]
      radialStress g (diskExtension q) ψ := by
    filter_upwards [hgerm n] with z hz
    unfold radialStress diskMapDirectionalEnergyDensity
    rw [hz.mfderiv_eq, hz.eq_of_nhds]
    rfl
  have htail : Tendsto (fun n => ∫ z in (T n)ᶜ,
      diskMapEnergyDensity g (diskExtension q) z ∂μ) atTop (𝓝 0) := by
    have hh := tendsto_integral_closedBall_sdiff_of_tendsto_radius hE
      (Measure.addHaar_sphere volume (0 : ℂ) 1) halim
    convert hh using 1
    funext n
    rw [Measure.restrict_restrict measurableSet_closedBall.compl]
    congr 2
    exact inter_comm _ _
  exact tendsto_integral_of_eq_on_core_of_integral_tendsto
    (fun _ => measurableSet_closedBall) hE hEn
    (integrable_radialStress g (q.continuous.comp diskRetraction_lipschitz.continuous) hE hψ)
    (fun n => integrable_radialStress g
      ((qn n).continuous.comp diskRetraction_lipschitz.continuous) (hEn n) hψ)
    (Eventually.of_forall fun z => norm_radialStress_le g _ hψ z)
    (fun n => Eventually.of_forall fun z => norm_radialStress_le g _ hψ z)
    hcoreE hcoreS henergy htail

variable [T3Space M]

theorem radialDiskEnergyFirstVariation_eq_zero_of_exhausting_recovery
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (q : C(closedDisk, M)) (qn : ℕ → C(closedDisk, M))
    (hqn : ∀ n, qn n ∈ weaklyMonotoneDiskCompetitors g γ)
    {a : ℕ → ℝ} (ha : ∀ n, a n ≤ 1) (halim : Tendsto a atTop (𝓝 1))
    (hcore : ∀ n, EqOn (diskExtension (qn n)) (diskExtension q) (Metric.closedBall 0 (a n)))
    (hE : IntegrableOn (diskMapEnergyDensity g (diskExtension q)) (Metric.closedBall (0 : ℂ) 1))
    (henergy : Tendsto (fun n => riemannianDiskEnergy g (qn n)) atTop
      (𝓝 (riemannianDiskEnergy g q)))
    (hmin : riemannianDiskEnergy g q = sInf
      ((fun u : C(closedDisk, M) => riemannianDiskEnergy g u) '' weaklyMonotoneDiskCompetitors g γ))
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : Differentiable ℝ ψ)
    (hψLip : LipschitzWith C ψ) (hper : Function.Periodic ψ 1) :
    radialDiskEnergyFirstVariation g q ψ = 0 := by
  have hEn (n : ℕ) : IntegrableOn (diskMapEnergyDensity g (diskExtension (qn n)))
      (Metric.closedBall (0 : ℂ) 1) := by
    obtain ⟨L, hL⟩ := (hqn n).2
    exact integrable_diskMapEnergyDensity g hL
  have htransfer := tendsto_radialDiskEnergyFirstVariation_of_eqOn_exhausting_closedBall
    g q qn ha halim hcore hE hEn henergy hψLip
  have hseq := tendsto_radialDiskEnergyFirstVariation_of_minimizing_sequence
    g hqn (by rwa [← hmin]) hψ hψLip hper
  exact tendsto_nhds_unique htransfer hseq

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/RecoveryStationarity.lean ======

-- ====== begin DifferentialGeometry/Geometry/HarmonicMap/ChartSource.lean ======
section


noncomputable section
open Set Manifold
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem contDiffOn_chart_harmonic_map_source
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) :
    ContDiffOn ℝ ∞ (fun q : V × H × (V →L[ℝ] H) =>
      (WithLp.toLp 2 (fun k => -(∑ j : Fin 2, ∑ a, ∑ b,
        chartChristoffel g p a b k ((toEuclidean (E := E)).symm q.2.1) *
          (q.2.2 (EuclideanSpace.single j 1)) a *
          (q.2.2 (EuclideanSpace.single j 1)) b)) : H))
      (Set.univ ×ˢ (chartTargetEuclid (I := 𝓘(ℝ, E)) p) ×ˢ Set.univ) := by
  apply contDiffOn_piLp' 2
  intro k
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro j hj
  apply ContDiffOn.sum
  intro a ha
  apply ContDiffOn.sum
  intro b hb
  have hΓ : ContDiffOn ℝ ∞ (chartChristoffel g p a b k) (extChartAt 𝓘(ℝ, E) p).target := by
    simpa only [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p).interior_eq] using
      chartChristoffel_contDiffOn_interior g p a b k
  have hcomp : ContDiffOn ℝ ∞ (fun q : V × H × (V →L[ℝ] H) =>
      chartChristoffel g p a b k ((toEuclidean (E := E)).symm q.2.1))
      (Set.univ ×ˢ (chartTargetEuclid (I := 𝓘(ℝ, E)) p) ×ˢ Set.univ) :=
    hΓ.comp ((toEuclidean (E := E)).symm.contDiff.comp_contDiffOn
      (contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _)))
      (fun q hq => toEuclidean_symm_mem_target hq.2.1)
  have hD (i : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (fun q : V × H × (V →L[ℝ] H) =>
      (q.2.2 (EuclideanSpace.single j 1)) i) :=
    (contDiff_piLp_apply (p := 2) (i := i)).comp
      ((contDiff_snd.comp contDiff_snd).clm_apply contDiff_const)
  exact (hcomp.mul (hD a).contDiffOn).mul (hD b).contDiffOn

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/HarmonicMap/ChartSource.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/SmoothHarmonicMap.lean ======
section


noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ ι
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_contDiffOn_one_chart_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (v : V → F) (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1))
    (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    {x₀ : V} (hx₀ : x₀ ∈ Metric.ball (0 : V) 1)
    : let p := r (v x₀)
    let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
    let z₀ := χ (v x₀)
    let z : V → H := fun x => χ (v x) - z₀
    ∃ ρ η : ℝ, 0 < ρ ∧ 0 < η ∧
      Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 ∧
      ∃ hz : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => z x k) (Metric.ball x₀ ρ),
        (∀ x ∈ Metric.ball x₀ ρ, ∀ j,
          WithLp.toLp 2 (fun k => (hz k).weakGrad x j) =
            fderiv ℝ χ (v x) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) ∧
        Metric.ball x₀ η ⊆ Metric.ball x₀ ρ ∧
        ContDiffOn ℝ 1 z (Metric.ball x₀ η) ∧
        ∃ (G : Fin (Module.finrank ℝ E) → V → V) (C : Fin (Module.finrank ℝ E) → ℝ),
          (∀ k, 0 ≤ C k) ∧
          (∀ k, G k =ᵐ[volume.restrict (Metric.ball x₀ η)] (hz k).weakGrad) ∧
          (∀ k, ∀ x ∈ Metric.ball x₀ η,
            HasFDerivAt (fun y => z y k) (innerSL ℝ (G k x)) x) ∧
          ∀ k, ∀ x ∈ Metric.ball x₀ η, ∀ y ∈ Metric.ball x₀ η,
            ‖G k x - G k y‖ ≤ C k * ‖x - y‖ ^ ((1 : ℝ) / 8) := by
  let z : V → H := fun x =>
    toEuclidean (extChartAt 𝓘(ℝ, E) (r (v x₀)) (r (v x))) -
      toEuclidean (extChartAt 𝓘(ℝ, E) (r (v x₀)) (r (v x₀)))
  obtain ⟨ρ, σ, hρ, hσ, hρB, hz, hzgrad, hσρ, G, C, hC, hG, hGc, hHolder⟩ :=
    exists_chart_holder_weak_gradient_of_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK hx₀
  obtain ⟨ρc, ηc, Kc, hρc, _, _, _, _, hzc, hzcW, _, _⟩ :=
    exists_chart_weak_gradient_power_bound_of_exponent_lt_two
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK hx₀
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
  let η := min (σ / 2) ρc
  have hη : 0 < η := lt_min (half_pos hσ) hρc
  have hησ : Metric.ball x₀ η ⊆ Metric.ball x₀ (σ / 2) :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hηρ : Metric.ball x₀ η ⊆ Metric.ball x₀ ρ := hησ.trans
    ((Metric.ball_subset_ball (by linarith)).trans hσρ)
  have hηρc : Metric.ball x₀ η ⊆ Metric.closedBall x₀ ρc :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (min_le_right _ _))
  let hza (k : Fin (Module.finrank ℝ E)) :=
    DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball hηρ (hz k)
  have hGη (k : Fin (Module.finrank ℝ E)) :
      G k =ᵐ[volume.restrict (Metric.ball x₀ η)] (hza k).weakGrad :=
    ae_restrict_of_ae_restrict_of_subset
      (hησ.trans (Metric.ball_subset_ball (by linarith))) (hG k)
  have hzkc (k : Fin (Module.finrank ℝ E)) :=
    (PiLp.continuous_apply 2 _ k).comp_continuousOn (hzc.mono hηρc)
  have hzk (k : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ 1 (fun x => z x k) (Metric.ball x₀ η) :=
    (hza k).contDiffOn_one_of_continuousOn_weakGrad Metric.isOpen_ball (hzkc k)
      ((hGc k).mono hησ) (hGη k)
  refine ⟨ρ, η, hρ, hη, hρB, hz, hzgrad, hηρ, ?_, G, C, hC, hGη, ?_, ?_⟩
  · exact PiLp.contDiff_toLp.comp_contDiffOn (contDiffOn_pi.mpr hzk)
  · exact fun k x hx => (hza k).hasFDerivAt_of_continuousOn_weakGrad
      Metric.isOpen_ball (hzkc k) ((hGc k).mono hησ) (hGη k) hx
  · exact fun k x hx y hy => hHolder k x (hησ hx) y (hησ hy)

end DifferentialGeometry.Geometry

end

noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ (Fin n)
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_contDiffOn_two_chart_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (v : V → F) (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1))
    (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    {x₀ : V} (hx₀ : x₀ ∈ Metric.ball (0 : V) 1)
    : let p := r (v x₀)
    let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
    let z : V → H := χ ∘ v
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 ∧
      ContDiffOn ℝ 2 z (Metric.ball x₀ ρ) ∧
      ∃ C : Fin (Module.finrank ℝ E) → ℝ≥0, ∀ k,
        HolderOnWith (C k) (1 / 8) (iteratedFDeriv ℝ 2 (fun x => z x k))
          (Metric.ball x₀ ρ) := by
  let p := r (v x₀)
  let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
  let z : V → H := χ ∘ v
  let z₀ : H := χ (v x₀)
  let vm (i : Fin n) : DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1) :=
    (hw i).congr (hvw.symm.mono fun x hx => congrArg (fun a : F => a i) hx)
  obtain ⟨ρp, hρp, hρpB, hzmap, _, _, hz, _, _, hPDE⟩ :=
    exists_weak_chart_harmonic_map_equation_of_disk_energy_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v vm hvc hvw hvK
      (fun _ => rfl) hx₀
  obtain ⟨_, ηc, _, hηc, _, _, _, _, hzC1, G, C, hC, _, hD, hHolder⟩ :=
    exists_contDiffOn_one_chart_of_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK hx₀
  have hz1 : ContDiffOn ℝ 1 z (Metric.ball x₀ ηc) := by
    have heq : z = fun x => (χ (v x) - z₀) + z₀ := by funext x; dsimp only [z]; abel
    rw [heq]
    exact hzC1.add contDiffOn_const
  have hDz (k : Fin (Module.finrank ℝ E)) (x : V) (hx : x ∈ Metric.ball x₀ ηc) :
      HasFDerivAt (fun y => z y k) (innerSL ℝ (G k x)) x := by
    have hh := (hD k x hx).add_const (z₀ k)
    have heq : (fun y => (χ (v y) - z₀) k + z₀ k) = fun y => z y k := by
      funext y
      simp only [PiLp.sub_apply, sub_add_cancel, z, Function.comp_def]
    rwa [heq] at hh
  let ρ := min (ηc / 2) (ρp / 2)
  have hρ : 0 < ρ := lt_min (half_pos hηc) (half_pos hρp)
  have hρc : Metric.closedBall x₀ ρ ⊆ Metric.ball x₀ ηc :=
    Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hηc))
  have hρp' : Metric.closedBall x₀ ρ ⊆ Metric.ball x₀ ρp :=
    Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρp))
  have hballp : Metric.ball x₀ ρ ⊆ Metric.ball x₀ ρp := Metric.ball_subset_closedBall.trans hρp'
  have hballc : Metric.ball x₀ ρ ⊆ Metric.ball x₀ ηc := Metric.ball_subset_closedBall.trans hρc
  let hza (k : Fin (Module.finrank ℝ E)) :=
    DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball hballp (hz k)
  have hZk (k : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ 1 (fun x => z x k) (Metric.ball x₀ ηc) :=
    (contDiff_piLp_apply (p := 2) (i := k)).comp_contDiffOn hz1
  have hGeq (k : Fin (Module.finrank ℝ E)) :
      G k =ᵐ[volume.restrict (Metric.ball x₀ ρ)] (hza k).weakGrad := by
    have hcomp (j : Fin 2) : (fun x => (hza k).weakGrad x j) =ᵐ[
        volume.restrict (Metric.ball x₀ ρ)] (fun x => G k x j) := by
      have hweakC := hasWeakPartialDeriv_of_contDiffOn Metric.isOpen_ball ((hZk k).mono hballc) j
      have hGc : ContinuousOn (fun x => G k x j) (Metric.closedBall x₀ ρ) := by
        have hh : ContinuousOn (fun x => fderiv ℝ (fun y => z y k) x
            (EuclideanSpace.single j 1)) (Metric.ball x₀ ηc) :=
          ((hZk k).continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply
            continuousOn_const
        apply (hh.mono hρc).congr
        intro x hx
        change G k x j = fderiv ℝ (fun y => z y k) x (EuclideanSpace.single j 1)
        rw [(hDz k x (hρc hx)).fderiv]
        simp only [innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
      have hi : IntegrableOn (fun x => G k x j) (Metric.ball x₀ ρ) :=
        (hGc.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
      have hder : (fun x => fderiv ℝ (fun y => z y k) x (EuclideanSpace.single j 1)) =ᵐ[
          volume.restrict (Metric.ball x₀ ρ)] (fun x => G k x j) := by
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
        rw [(hDz k x (hballc hx)).fderiv]
        simp only [innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
      exact DeGiorgi.HasWeakPartialDeriv.ae_eq Metric.isOpen_ball ((hza k).isWeakGrad j)
        (hweakC.congr_ae EventuallyEq.rfl hder)
        ((hza k).weakGrad_component_memLp j |>.locallyIntegrable (by norm_num)) hi.locallyIntegrable
    filter_upwards [ae_all_iff.mpr hcomp] with x hx
    ext j
    exact (hx j).symm
  let α : ℝ≥0 := 1 / 8
  have hα : 0 < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  obtain ⟨Kz, hzH⟩ := exists_holderWith_restrict_of_contDiffOn_isCompact
    (isCompact_closedBall x₀ ρ) (convex_closedBall _ _) (hz1.mono hρc) hα1.le
  have hzH' : HolderOnWith Kz α z (Metric.closedBall x₀ ρ) := HolderWith.restrict_iff.mp hzH
  let CG (k : Fin (Module.finrank ℝ E)) : ℝ≥0 := ⟨C k, hC k⟩
  have hGH (k : Fin (Module.finrank ℝ E)) (j : Fin 2) :
      HolderOnWith (CG k) α (fun x => G k x j) (Metric.closedBall x₀ ρ) := by
    intro x hx y hy
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
    have hcoe : (CG k : ℝ≥0∞) = ENNReal.ofReal (C k) := by
      change (CG k : ℝ≥0∞) = ENNReal.ofReal (CG k : ℝ)
      exact ENNReal.ofReal_coe_nnreal.symm
    rw [hcoe, ← ENNReal.ofReal_mul (hC k)]
    apply ENNReal.ofReal_le_ofReal
    norm_num only [α, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    have hn := PiLp.norm_apply_le (G k x - G k y) j
    simpa only [Real.dist_eq, dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs, α] using
      hn.trans (hHolder k x (hρc hx) y (hρc hy))
  let a (k i j : Fin (Module.finrank ℝ E)) (y : H) :=
    chartChristoffel g p i j k ((toEuclidean (E := E)).symm y)
  let T := chartTargetEuclid (I := 𝓘(ℝ, E)) p
  have hT : IsOpen T := chartTargetEuclid_isOpen p
  have ha (k i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ 1 (a k i j) T := by
    have hh := chartChristoffel_contDiffOn_interior g p i j k
    have ht : ContDiffOn ℝ ∞ (chartChristoffel g p i j k) (extChartAt 𝓘(ℝ, E) p).target := by
      simpa only [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p).interior_eq] using hh
    exact (ht.of_le (by norm_cast)).comp (toEuclidean (E := E)).symm.contDiff.contDiffOn
      (fun y hy => toEuclidean_symm_mem_target hy)
  have hzT : MapsTo z (Metric.closedBall x₀ ρ) T :=
    hzmap.mono (hρp'.trans Metric.ball_subset_closedBall) Subset.rfl
  let Fk (k : Fin (Module.finrank ℝ E)) (x : V) :=
    -(∑ j : Fin 2, ∑ i, ∑ l, a k i l (z x) * G i x j * G l x j)
  have hFH (k : Fin (Module.finrank ℝ E)) :
      ∃ K : ℝ≥0, HolderOnWith K α (Fk k) (Metric.closedBall x₀ ρ) := by
    obtain ⟨K, hK⟩ := exists_holderOnWith_quadratic_sum_of_contDiffOn_coefficients
      (isCompact_closedBall x₀ ρ) hT hα hzH' hzT (ha k) hGH
    refine ⟨K, ?_⟩
    intro x hx y hy
    simpa only [Fk, edist_neg_neg] using hK x hx y hy
  choose KF hKF using hFH
  let : IsFiniteMeasure (volume.restrict (Metric.ball x₀ ρ)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hFLp (k : Fin (Module.finrank ℝ E)) :
      MemLp (Fk k) 2 (volume.restrict (Metric.ball x₀ ρ)) := by
    have hc := (hKF k).continuousOn hα
    obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ ρ).exists_bound_of_continuousOn hc
    apply MemLp.of_bound ((hc.mono Metric.ball_subset_closedBall).aestronglyMeasurable
      Metric.isOpen_ball.measurableSet) B
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hB x (Metric.ball_subset_closedBall hx)
  have hdivp (k : Fin (Module.finrank ℝ E)) :
      DeGiorgi.HasWeakDiv (fun x => -(∑ j : Fin 2, ∑ i, ∑ l,
        a k i l (z x) * (hz i).weakGrad x j * (hz l).weakGrad x j))
        (hz k).weakGrad (Metric.ball x₀ ρp) := by
    intro φ hφ hφc hφs
    have hh := hPDE k φ hφ hφs
    simp only [neg_mul, integral_neg, neg_neg]
    simpa only [DeGiorgi.weakGradientColumn, PiLp.toLp_apply,
      mul_comm, a, z, χ, p, Function.comp_def] using hh
  have hdivF (k : Fin (Module.finrank ℝ E)) : DeGiorgi.HasWeakDiv (Fk k)
      (hza k).weakGrad (Metric.ball x₀ ρ) := by
    apply (hdivp k |>.restrict hballp).congr_ae _ EventuallyEq.rfl
    filter_upwards [ae_all_iff.mpr hGeq] with x hx
    simp only [Fk, hx]
    rfl
  have huHs (k : Fin (Module.finrank ℝ E)) : ∃ K : ℝ≥0,
      HolderOnWith K α (fun x => z x k) (Metric.closedBall x₀ ρ) := by
    obtain ⟨K, hK⟩ := exists_holderWith_restrict_of_contDiffOn_isCompact
      (isCompact_closedBall x₀ ρ) (convex_closedBall _ _) ((hZk k).mono hρc) hα1.le
    exact ⟨K, HolderWith.restrict_iff.mp hK⟩
  choose Ku hKu using huHs
  have hsub : Metric.closedBall x₀ (ρ / 2) ⊆ Metric.ball x₀ ρ :=
    Metric.closedBall_subset_ball (half_lt_self hρ)
  have hsubc : Metric.closedBall x₀ (ρ / 2) ⊆ Metric.closedBall x₀ ρ :=
    hsub.trans Metric.ball_subset_closedBall
  have hresult (k : Fin (Module.finrank ℝ E)) : ∃ K : ℝ≥0,
      ContDiffOn ℝ 2 (fun x => z x k) (Metric.ball x₀ (ρ / 4)) ∧
      HolderOnWith K α (iteratedFDeriv ℝ 2 (fun x => z x k)) (Metric.ball x₀ (ρ / 4)) := by
    have hh := exists_holder_iteratedFDeriv_two_of_holder_weak_laplacian_on_ball
      Metric.isOpen_ball (hza k) (hFLp k) (hdivF k) (hGeq k) (half_pos hρ) hsub
      hα hα1 ((hKu k).mono hsubc) ((hKF k).mono hsubc) (fun j => (hGH k j).mono hsubc)
    simpa only [show ρ / 2 / 2 = ρ / 4 by ring] using hh
  choose K hK2 hKH using hresult
  refine ⟨ρ / 4, by positivity, ?_, contDiffOn_piLp' 2 hK2, K, hKH⟩
  exact (Metric.closedBall_subset_closedBall (by linarith : ρ / 4 ≤ ρ)).trans
    (hρp'.trans (Metric.ball_subset_closedBall.trans hρpB))

end DifferentialGeometry.Geometry

end

noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ (Fin n)
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_contDiffOn_chart_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (v : V → F) (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1))
    (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    {x₀ : V} (hx₀ : x₀ ∈ Metric.ball (0 : V) 1)
    : let p := r (v x₀)
    let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
    let z : V → H := χ ∘ v
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 ∧
      ContDiffOn ℝ ∞ z (Metric.ball x₀ ρ) := by
  let p := r (v x₀)
  let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
  let z : V → H := χ ∘ v
  let vm (i : Fin n) : DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1) :=
    (hw i).congr (hvw.symm.mono fun x hx => congrArg (fun a : F => a i) hx)
  obtain ⟨ρp, hρp, hρpB, hzmap, _, _, hz, _, _, hPDE⟩ :=
    exists_weak_chart_harmonic_map_equation_of_disk_energy_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v vm hvc hvw hvK
      (fun _ => rfl) hx₀
  obtain ⟨ρc, hρc, _, hz2, C, hC⟩ := exists_contDiffOn_two_chart_of_minimizing_sequence
    g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK hx₀
  let R := min (ρp / 2) (ρc / 2)
  have hR : 0 < R := lt_min (half_pos hρp) (half_pos hρc)
  have hBp : Metric.closedBall x₀ R ⊆ Metric.ball x₀ ρp :=
    Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρp))
  have hBc : Metric.closedBall x₀ R ⊆ Metric.ball x₀ ρc :=
    Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρc))
  have hsubp : Metric.ball x₀ R ⊆ Metric.ball x₀ ρp := Metric.ball_subset_closedBall.trans hBp
  have hsubc : Metric.ball x₀ R ⊆ Metric.ball x₀ ρc := Metric.ball_subset_closedBall.trans hBc
  have hzR : ContDiffOn ℝ 2 z (Metric.ball x₀ R) := hz2.mono hsubc
  obtain ⟨K, hK⟩ := exists_holderOnWith_iteratedFDeriv_of_components Metric.isOpen_ball hzR
    (fun k => ⟨C k, (hC k).mono hsubc⟩)
  let A (q : V × H × (V →L[ℝ] H)) : H := WithLp.toLp 2 (fun k => -(∑ j : Fin 2,
    ∑ a, ∑ b, chartChristoffel g p a b k ((toEuclidean (E := E)).symm q.2.1) *
      (q.2.2 (EuclideanSpace.single j 1)) a * (q.2.2 (EuclideanSpace.single j 1)) b))
  let T : Set (V × H × (V →L[ℝ] H)) := Set.univ ×ˢ (chartTargetEuclid (I := 𝓘(ℝ, E)) p) ×ˢ Set.univ
  have hT : IsOpen T := isOpen_univ.prod ((chartTargetEuclid_isOpen p).prod isOpen_univ)
  have hzT : MapsTo (fun x => (x, z x, fderiv ℝ z x)) (Metric.ball x₀ R) T :=
    fun x hx => ⟨mem_univ _, hzmap (Metric.ball_subset_closedBall (hsubp hx)), mem_univ _⟩
  have hpartial (k : Fin (Module.finrank ℝ E)) :
      (fun x => (hz k).weakGrad x) =ᵐ[volume.restrict (Metric.ball x₀ R)]
        DeGiorgi.smoothGradField (fun x => z x k) := by
    let S := Metric.ball x₀ ρp ∩ Metric.ball x₀ ρc
    have hS : IsOpen S := Metric.isOpen_ball.inter Metric.isOpen_ball
    let hwk := DeGiorgi.MemW1pWitness.restrict hS inter_subset_left (hz k)
    have hzk : ContDiffOn ℝ 1 (fun x => z x k) S :=
      (contDiff_piLp_apply (p := 2) (i := k)).comp_contDiffOn
        ((hz2.of_le (by norm_num)).mono inter_subset_right)
    exact hwk.weakGrad_ae_eq_smoothGradField_on_ball (by norm_num) hS hzk
      (fun x hx => ⟨hBp hx, hBc hx⟩)
  have hcolumn (k : Fin (Module.finrank ℝ E)) (x : V) (hx : x ∈ Metric.ball x₀ R) (j : Fin 2) :
      DeGiorgi.smoothGradField (fun y => z y k) x j =
        (fderiv ℝ z x (EuclideanSpace.single j 1)) k := by
    let L : H →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (Module.finrank ℝ E) => ℝ) k
    have hd := L.hasFDerivAt.comp x
      ((hzR.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    change fderiv ℝ (L ∘ z) x (EuclideanSpace.single j 1) = _
    rw [hd.fderiv]
    rfl
  have hdivp (k : Fin (Module.finrank ℝ E)) :
      DeGiorgi.HasWeakDiv (fun x => -(∑ j : Fin 2, ∑ a, ∑ b,
        chartChristoffel g p a b k ((toEuclidean (E := E)).symm (z x)) *
          (hz a).weakGrad x j * (hz b).weakGrad x j))
        (hz k).weakGrad (Metric.ball x₀ ρp) := by
    intro φ hφ hφc hφs
    have hh := hPDE k φ hφ hφs
    simp only [neg_mul, integral_neg, neg_neg]
    simpa only [DeGiorgi.weakGradientColumn, PiLp.toLp_apply, mul_comm,
      z, χ, p, Function.comp_def] using hh
  have hdiv (k : Fin (Module.finrank ℝ E)) :
      DeGiorgi.HasWeakDiv (fun x => A (x, z x, fderiv ℝ z x) k)
        (DeGiorgi.smoothGradField (fun x => z x k)) (Metric.ball x₀ R) := by
    apply ((hdivp k).restrict hsubp).congr_ae _ (hpartial k)
    filter_upwards [ae_all_iff.mpr hpartial, ae_restrict_mem Metric.isOpen_ball.measurableSet]
      with x hx hxB
    change -(∑ j : Fin 2, ∑ a, ∑ b,
      chartChristoffel g p a b k ((toEuclidean (E := E)).symm (z x)) *
        (hz a).weakGrad x j * (hz b).weakGrad x j) = A (x, z x, fderiv ℝ z x) k
    simp only [A, hx, hcolumn _ x hxB]
  refine ⟨R, hR, hBp.trans (Metric.ball_subset_closedBall.trans hρpB), ?_⟩
  exact contDiffOn_of_semilinear_weak_laplacian hzR (by norm_num : (0 : ℝ≥0) < 1 / 8)
    (by norm_num : (1 / 8 : ℝ≥0) < 1) hK hT hzT (contDiffOn_chart_harmonic_map_source g p) hdiv

end DifferentialGeometry.Geometry

end

noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ (Fin n)
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem contMDiffOn_representative_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (v : V → F) (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1))
    (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (r ∘ v) (Metric.ball 0 1) ∧
      ContDiffOn ℝ ∞ v (Metric.ball 0 1) := by
  have hrv : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (r ∘ v) (Metric.ball 0 1) := by
    intro x₀ hx₀
    obtain ⟨ρ, hρ, _, hz⟩ := exists_contDiffOn_chart_of_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK hx₀
    have hcont : ContinuousAt (r ∘ v) x₀ :=
      (hr.continuousOn.continuousAt (hU.mem_nhds (hΦU (hvK hx₀)))).comp
        (hvc.continuousAt (Metric.isOpen_ball.mem_nhds hx₀))
    have hchart : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞
        (extChartAt 𝓘(ℝ, E) (r (v x₀)) ∘ (r ∘ v)) x₀ := by
      have hc := (toEuclidean (E := E)).symm.contDiff.contDiffAt.comp x₀
        (hz.contDiffAt (Metric.ball_mem_nhds x₀ hρ))
      have heq : ((toEuclidean (E := E)).symm ∘
          ((fun y => toEuclidean (extChartAt 𝓘(ℝ, E) (r (v x₀)) (r y))) ∘ v)) =
          extChartAt 𝓘(ℝ, E) (r (v x₀)) ∘ (r ∘ v) := by
        funext x
        simp only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply]
      rw [heq] at hc
      exact hc.contMDiffAt
    exact (contMDiffAt_iff_target.mpr ⟨hcont, hchart⟩).contMDiffWithinAt
  refine ⟨hrv, ?_⟩
  have hvsm : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ (Φ ∘ (r ∘ v)) (Metric.ball 0 1) :=
    hΦ.comp_contMDiffOn hrv
  have heq (x : V) (hx : x ∈ Metric.ball (0 : V) 1) : v x = Φ (r (v x)) := by
    obtain ⟨p, hp⟩ := hvK hx
    rw [← hp, hleft p]
  exact (hvsm.congr heq).contDiffOn

theorem exists_smooth_weak_representative_of_disk_energy_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    : ∃ (v : V → F) (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1)),
      ContDiffOn ℝ ∞ v (Metric.ball (0 : V) 1) ∧
      ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (r ∘ v) (Metric.ball (0 : V) 1) ∧
      (v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w) ∧
      MapsTo v (Metric.ball (0 : V) 1) (range Φ) ∧
      (∀ i, (hv i).weakGrad = (hw i).weakGrad) := by
  obtain ⟨v, hv, hvc, hvw, hvK, hgrad, _⟩ :=
    exists_continuous_weak_representative_of_disk_energy_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak
  have hh := contMDiffOn_representative_of_minimizing_sequence
    g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK
  exact ⟨v, hv, hh.2, hh.1, hvw, hvK, hgrad⟩

end DifferentialGeometry.Geometry

end

noncomputable section
open Set Filter MeasureTheory Manifold InnerProductSpace
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped ContDiff Topology Manifold ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ (Fin n)
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem diskMapTension_representative_eq_zero_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (v : V → F) (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1))
    (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      diskMapTension g (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) ζ = 0 := by
  let e := Complex.orthonormalBasisOneI.repr
  let W : ℂ → M := fun z => r (v (e z))
  have hrv := (contMDiffOn_representative_of_minimizing_sequence
    g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK).1
  have hW : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ W (Metric.ball 0 1) :=
    hrv.comp e.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn (fun z hz => by
      change e z ∈ Metric.ball (0 : V) 1
      simpa only [Metric.mem_ball, dist_zero_right, e.norm_map] using hz)
  intro ζ hζ
  let x₀ := e ζ
  have hx₀ : x₀ ∈ Metric.ball (0 : V) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right, x₀, e.norm_map] using hζ
  let p := r (v x₀)
  let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
  let Z : V → H := χ ∘ v
  let vm (i : Fin n) : DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1) :=
    (hw i).congr (hvw.symm.mono fun x hx => congrArg (fun a : F => a i) hx)
  obtain ⟨ρp, hρp, _, hzmap, _, _, hz, _, _, hPDE⟩ :=
    exists_weak_chart_harmonic_map_equation_of_disk_energy_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v vm hvc hvw hvK
      (fun _ => rfl) hx₀
  obtain ⟨ρc, hρc, _, hZsmooth⟩ := exists_contDiffOn_chart_of_minimizing_sequence
    g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK hx₀
  let R := min (ρp / 2) (ρc / 2)
  have hR : 0 < R := lt_min (half_pos hρp) (half_pos hρc)
  have hBp : Metric.closedBall x₀ R ⊆ Metric.ball x₀ ρp :=
    Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρp))
  have hBc : Metric.closedBall x₀ R ⊆ Metric.ball x₀ ρc :=
    Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρc))
  have hsubp := Metric.ball_subset_closedBall.trans hBp
  have hsubc := Metric.ball_subset_closedBall.trans hBc
  have hZ2 : ContDiffOn ℝ 2 Z (Metric.ball x₀ R) :=
    (hZsmooth.of_le (by norm_cast)).mono hsubc
  let Γ (k a b : Fin (Module.finrank ℝ E)) (y : H) :=
    chartChristoffel g p a b k ((toEuclidean (E := E)).symm y)
  let D (k : Fin (Module.finrank ℝ E)) (x : V) := DeGiorgi.smoothGradField (fun y => Z y k) x
  have hDae (k : Fin (Module.finrank ℝ E)) :
      (hz k).weakGrad =ᵐ[volume.restrict (Metric.ball x₀ R)] D k := by
    let S := Metric.ball x₀ ρp ∩ Metric.ball x₀ ρc
    have hS : IsOpen S := Metric.isOpen_ball.inter Metric.isOpen_ball
    let hwk := DeGiorgi.MemW1pWitness.restrict hS inter_subset_left (hz k)
    have hzk : ContDiffOn ℝ 1 (fun x => Z x k) S :=
      (contDiff_piLp_apply (p := 2) (i := k)).comp_contDiffOn
        ((hZsmooth.of_le (by norm_cast)).mono inter_subset_right)
    exact hwk.weakGrad_ae_eq_smoothGradField_on_ball (by norm_num) hS hzk
      (fun x hx => ⟨hBp hx, hBc hx⟩)
  have hcolumn (k : Fin (Module.finrank ℝ E)) (x : V) (hx : x ∈ Metric.ball x₀ R) (j : Fin 2) :
      D k x j = (fderiv ℝ Z x (EuclideanSpace.single j 1)) k := by
    let L : H →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (Module.finrank ℝ E) => ℝ) k
    have hh := L.hasFDerivAt.comp x
      ((hZ2.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    change fderiv ℝ (L ∘ Z) x (EuclideanSpace.single j 1) = _
    rw [hh.fderiv]
    rfl
  let Fk (k : Fin (Module.finrank ℝ E)) (x : V) :=
    -(∑ j : Fin 2, ∑ a, ∑ b, Γ k a b (Z x) * D a x j * D b x j)
  have hFk (k : Fin (Module.finrank ℝ E)) : ContinuousOn (Fk k) (Metric.ball x₀ R) := by
    have hc : ContDiffOn ℝ 1 (fun x => (Z x, fderiv ℝ Z x)) (Metric.ball x₀ R) :=
      (hZ2.of_le (by norm_num)).prodMk
        (hZ2.fderiv_of_isOpen (m := 1) Metric.isOpen_ball (by norm_num))
    have ha := contDiffOn_chart_harmonic_map_source g p
    have hm : MapsTo (fun x => (x, Z x, fderiv ℝ Z x)) (Metric.ball x₀ R)
        (Set.univ ×ˢ (chartTargetEuclid (I := 𝓘(ℝ, E)) p) ×ˢ Set.univ) :=
      fun x hx => ⟨mem_univ _, hzmap (Metric.ball_subset_closedBall (hsubp hx)), mem_univ _⟩
    have hcomp := (ha.of_le (by norm_cast)).comp (contDiffOn_id.prodMk hc) hm
    have hscalar := (contDiff_piLp_apply (p := 2) (i := k)).comp_contDiffOn hcomp
    apply hscalar.continuousOn.congr
    intro x hx
    dsimp only [Fk, Γ]
    simp only [hcolumn _ x hx, Function.comp_def, id_eq]
  have hdiv0 (k : Fin (Module.finrank ℝ E)) : DeGiorgi.HasWeakDiv
      (fun x => -(∑ j : Fin 2, ∑ a, ∑ b, Γ k a b (Z x) *
        (hz a).weakGrad x j * (hz b).weakGrad x j)) (hz k).weakGrad (Metric.ball x₀ ρp) := by
    intro φ hφ hφc hφs
    have hh := hPDE k φ hφ hφs
    simp only [neg_mul, integral_neg, neg_neg]
    simpa only [DeGiorgi.weakGradientColumn, PiLp.toLp_apply, mul_comm,
      Γ, Z, χ, p, Function.comp_def] using hh
  have hdiv (k : Fin (Module.finrank ℝ E)) :
      DeGiorgi.HasWeakDiv (Fk k) (D k) (Metric.ball x₀ R) := by
    apply ((hdiv0 k).restrict hsubp).congr_ae _ (hDae k)
    filter_upwards [ae_all_iff.mpr hDae] with x hx
    simp only [Fk, hx]
  have hLap (k : Fin (Module.finrank ℝ E)) :
      EqOn (Laplacian.laplacian (fun x => Z x k)) (Fk k) (Metric.ball x₀ R) := by
    have hk : ContDiffOn ℝ 2 (fun x => Z x k) (Metric.ball x₀ R) :=
      (contDiff_piLp_apply (p := 2) (i := k)).comp_contDiffOn hZ2
    exact laplacian_eq_of_contDiffOn_of_hasWeakDiv (G := D k) Metric.isOpen_ball hk (hFk k)
      (fun j => ((hk.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).clm_apply
        continuousOn_const).locallyIntegrableOn Metric.isOpen_ball.measurableSet)
      (fun j => hasWeakPartialDeriv_of_contDiffOn Metric.isOpen_ball (hk.of_le (by norm_num)) j)
      (hdiv k)
  have hU2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 W ζ :=
    (hW.contMDiffAt (Metric.isOpen_ball.mem_nhds hζ)).of_le (by norm_cast)
  apply diskMapTension_eq_zero_of_chart_laplacian g hU2 (p := p)
    (show W ζ ∈ (chartAt E p).source from mem_chart_source E p)
  dsimp only
  intro k
  have hcenter : x₀ ∈ Metric.ball x₀ R := Metric.mem_ball_self hR
  have hds (j : Fin 2) : fderiv ℝ (Z ∘ e) ζ (Complex.orthonormalBasisOneI j) =
      fderiv ℝ Z x₀ (EuclideanSpace.single j 1) := by
    rw [show Z ∘ e = Z ∘ e.toContinuousLinearEquiv from rfl,
      e.toContinuousLinearEquiv.comp_right_fderiv]
    change fderiv ℝ Z x₀ (e (Complex.orthonormalBasisOneI j)) = _
    rw [Complex.orthonormalBasisOneI.repr_self]
  change Laplacian.laplacian ((fun x => Z x k) ∘ e) ζ =
    -(∑ j : Fin 2, ∑ a, ∑ b,
      chartChristoffel g p a b k ((toEuclidean (E := E)).symm (Z (e ζ))) *
        (fderiv ℝ (Z ∘ e) ζ (Complex.orthonormalBasisOneI j)) a *
        (fderiv ℝ (Z ∘ e) ζ (Complex.orthonormalBasisOneI j)) b)
  rw [LinearIsometryEquiv.laplacian_comp]
  have hh := hLap k hcenter
  change Laplacian.laplacian (fun x => Z x k) x₀ = _ at hh
  simpa only [Fk, Γ, hcolumn _ x₀ hcenter, hds, Function.comp_apply] using hh

theorem diskMapTension_diskExtension_eq_zero_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (v : V → F) (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1))
    (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    (q : C(closedDisk, M))
    (hq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      diskExtension q z = r (v (Complex.orthonormalBasisOneI.repr z))) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g (diskExtension q) z = 0 := by
  have hmain := diskMapTension_representative_eq_zero_of_minimizing_sequence
    g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK
  intro z hz
  have hgerm : diskExtension q =ᶠ[𝓝 z]
      (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact hq y hy
  exact (diskMapTension_congr_of_eventuallyEq g hgerm).trans (hmain z hz)

theorem exists_smooth_harmonic_weak_representative_of_disk_energy_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    : ∃ (v : V → F) (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1)),
      ContDiffOn ℝ ∞ v (Metric.ball (0 : V) 1) ∧
      ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (r ∘ v) (Metric.ball (0 : V) 1) ∧
      (v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w) ∧
      MapsTo v (Metric.ball (0 : V) 1) (range Φ) ∧
      (∀ i, (hv i).weakGrad = (hw i).weakGrad) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        diskMapTension g (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) z = 0 := by
  obtain ⟨v, hv, hvs, hrvs, hvw, hvK, hgrad⟩ :=
    exists_smooth_weak_representative_of_disk_energy_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak
  refine ⟨v, hv, hvs, hrvs, hvw, hvK, hgrad, ?_⟩
  exact diskMapTension_representative_eq_zero_of_minimizing_sequence
    g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvs.continuousOn hvw hvK

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/SmoothHarmonicMap.lean ======

-- ====== begin DifferentialGeometry/Geometry/HarmonicMap/HopfDifferential.lean ======
section


noncomputable section

open Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def hopfDifferentialCoefficient (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : ℂ → M) (z : ℂ) : ℂ :=
  ⟨(g.inner (U z) (diskMapPartial U z 1) (diskMapPartial U z 1) -
      g.inner (U z) (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I)) / 4,
    -g.inner (U z) (diskMapPartial U z 1) (diskMapPartial U z Complex.I) / 2⟩

theorem hopfDifferentialCoefficient_eq_zero_iff
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M) (z : ℂ) :
    hopfDifferentialCoefficient g U z = 0 ↔ DiskMapConformalAt g U z := by
  rw [Complex.ext_iff]
  dsimp only [hopfDifferentialCoefficient, Complex.zero_re, Complex.zero_im, DiskMapConformalAt]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by rw [h₂]; ring, by rw [h₁]; ring⟩

private theorem differentiableAt_diskMapMetricPairing
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    {z : ℂ} (hz : z ∈ s) (v w : ℂ) :
    DifferentiableAt ℝ (fun q => g.inner (U q) (diskMapPartial U q v) (diskMapPartial U q w)) z := by
  have h := (contDiffOn_pullback_metric_coefficients g hs hU).contDiffAt (hs.mem_nhds hz)
  exact ((h.clm_apply contDiffAt_const).clm_apply contDiffAt_const).differentiableAt (by simp)

private theorem fderiv_hopfDifferentialCoefficient_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    {z : ℂ} (hz : z ∈ s) (v : ℂ) :
    fderiv ℝ (hopfDifferentialCoefficient g U) z v =
      ⟨(fderiv ℝ (fun q => g.inner (U q) (diskMapPartial U q 1) (diskMapPartial U q 1)) z v -
        fderiv ℝ (fun q => g.inner (U q) (diskMapPartial U q Complex.I)
          (diskMapPartial U q Complex.I)) z v) / 4,
      -fderiv ℝ (fun q => g.inner (U q) (diskMapPartial U q 1)
        (diskMapPartial U q Complex.I)) z v / 2⟩ := by
  have ha := differentiableAt_diskMapMetricPairing g hs hU hz 1 1
  have hb := differentiableAt_diskMapMetricPairing g hs hU hz Complex.I Complex.I
  have hc := differentiableAt_diskMapMetricPairing g hs hU hz 1 Complex.I
  have hprod := ((ha.hasFDerivAt.sub hb.hasFDerivAt).mul_const (4 : ℝ)⁻¹).prodMk
    (hc.hasFDerivAt.neg.mul_const (2 : ℝ)⁻¹)
  have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z hprod
  change HasFDerivAt (hopfDifferentialCoefficient g U) _ z at h
  rw [h.fderiv]
  apply Complex.ext <;>
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_eq_mul,
      div_eq_mul_inv] <;> ring

private theorem differentiableAt_hopfDifferentialCoefficient_real
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    {z : ℂ} (hz : z ∈ s) : DifferentiableAt ℝ (hopfDifferentialCoefficient g U) z := by
  have ha := differentiableAt_diskMapMetricPairing g hs hU hz 1 1
  have hb := differentiableAt_diskMapMetricPairing g hs hU hz Complex.I Complex.I
  have hc := differentiableAt_diskMapMetricPairing g hs hU hz 1 Complex.I
  have h₁ := (ha.sub hb).mul_const (4 : ℝ)⁻¹
  have h₂ := hc.neg.mul_const (2 : ℝ)⁻¹
  have h := Complex.equivRealProdCLM.symm.differentiableAt.comp z (h₁.prodMk h₂)
  exact h

variable [FiniteDimensional ℝ E]

theorem hopfDifferentialCoefficient_cauchy_riemann
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    {z : ℂ} (hz : z ∈ s) (hτ : diskMapTension g U z = 0) :
    fderiv ℝ (hopfDifferentialCoefficient g U) z Complex.I =
      Complex.I * fderiv ℝ (hopfDifferentialCoefficient g U) z 1 := by
  have ht : diskMapCovariantPartial g U z Complex.I Complex.I =
      -diskMapCovariantPartial g U z 1 1 := by
    change diskMapCovariantPartial g U z 1 1 + diskMapCovariantPartial g U z Complex.I Complex.I = 0 at hτ
    exact eq_neg_of_add_eq_zero_right hτ
  have hxy := diskMapCovariantPartial_symm g hs hU hz 1 Complex.I
  rw [fderiv_hopfDifferentialCoefficient_apply g hs hU hz,
    fderiv_hopfDifferentialCoefficient_apply g hs hU hz]
  apply Complex.ext
  · simp only [Complex.mul_re]
    norm_num
    simp only [fderiv_diskMapMetricPairing g hs hU hz, ht, hxy, map_neg, _root_.neg_apply]
    simp only [g.symm (U z) (diskMapPartial U z 1),
      g.symm (U z) (diskMapPartial U z Complex.I)]
    ring
  · simp only [Complex.mul_im]
    norm_num
    simp only [fderiv_diskMapMetricPairing g hs hU hz, ht, hxy, map_neg]
    simp only [g.symm (U z) (diskMapPartial U z 1),
      g.symm (U z) (diskMapPartial U z Complex.I)]
    ring

theorem differentiableAt_hopfDifferentialCoefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    {z : ℂ} (hz : z ∈ s) (hτ : diskMapTension g U z = 0) :
    DifferentiableAt ℂ (hopfDifferentialCoefficient g U) z := by
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  exact ⟨differentiableAt_hopfDifferentialCoefficient_real g hs hU hz,
    hopfDifferentialCoefficient_cauchy_riemann g hs hU hz hτ⟩

theorem differentiableOn_hopfDifferentialCoefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hτ : ∀ z ∈ s, diskMapTension g U z = 0) :
    DifferentiableOn ℂ (hopfDifferentialCoefficient g U) s :=
  fun z hz => (differentiableAt_hopfDifferentialCoefficient g hs hU hz (hτ z hz)).differentiableWithinAt

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/HarmonicMap/HopfDifferential.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Conformality.lean ======
section


section

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ (Fin n)

theorem differentiableOn_hopfDifferentialCoefficient_representative_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (v : V → F)
    (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    : DifferentiableOn ℂ (hopfDifferentialCoefficient g
        (fun z => r (v (Complex.orthonormalBasisOneI.repr z)))) (Metric.ball (0 : ℂ) 1) := by
  let hv (i : Fin n) := (hw i).congr
    (hvw.symm.mono fun x hx => congrArg (fun y : F => y i) hx)
  let e := Complex.orthonormalBasisOneI.repr
  have hrv := (contMDiffOn_representative_of_minimizing_sequence
    g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK).1
  have hW : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞
      (fun z => r (v (e z))) (Metric.ball (0 : ℂ) 1) :=
    hrv.comp e.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn (fun z hz => by
      change e z ∈ Metric.ball (0 : V) 1
      simpa only [Metric.mem_ball, dist_zero_right, e.norm_map] using hz)
  exact differentiableOn_hopfDifferentialCoefficient g Metric.isOpen_ball hW
    (diskMapTension_representative_eq_zero_of_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK)

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem norm_hopfDifferentialCoefficient_le_diskMapEnergyDensity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M) (z : ℂ) :
    ‖hopfDifferentialCoefficient g U z‖ ≤ diskMapEnergyDensity g U z := by
  let Q : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (g.inner (U z)).bilinearComp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)
  have hp : LinearMap.IsPosSemidef Q.toBilinForm :=
    pullbackMetricCoefficients_isPosSemidef g U z
  have hc := hp.abs_apply_le_mul_self_add_inv_mul_self (1 : ℂ) Complex.I
    (show (0 : ℝ) < 1 by norm_num)
  simp only [one_mul, inv_one] at hc
  have ha := metric_inner_self_nonneg g (U z) (diskMapPartial U z 1)
  have hb := metric_inner_self_nonneg g (U z) (diskMapPartial U z Complex.I)
  change 0 ≤ Q 1 1 at ha
  change 0 ≤ Q Complex.I Complex.I at hb
  change |Q 1 Complex.I| ≤ (Q 1 1 + Q Complex.I Complex.I) / 2 at hc
  have hab : |Q 1 1 - Q Complex.I Complex.I| ≤ Q 1 1 + Q Complex.I Complex.I :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hn := Complex.norm_le_abs_re_add_abs_im (hopfDifferentialCoefficient g U z)
  change ‖hopfDifferentialCoefficient g U z‖ ≤ (Q 1 1 + Q Complex.I Complex.I) / 2
  apply hn.trans
  change |(Q 1 1 - Q Complex.I Complex.I) / 4| + |-Q 1 Complex.I / 2| ≤ _
  rw [abs_div, abs_div, abs_neg]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem integrableOn_hopfDifferentialCoefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {Ω : Set ℂ}
    (hm : AEStronglyMeasurable (hopfDifferentialCoefficient g U) (volume.restrict Ω))
    (henergy : IntegrableOn (diskMapEnergyDensity g U) Ω) :
    IntegrableOn (hopfDifferentialCoefficient g U) Ω := by
  exact henergy.mono' hm (Eventually.of_forall fun z =>
    norm_hopfDifferentialCoefficient_le_diskMapEnergyDensity g U z)

theorem integrableOn_hopfDifferentialCoefficient_of_differentiableOn
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {Ω : Set ℂ}
    (hΩ : MeasurableSet Ω)
    (hhol : DifferentiableOn ℂ (hopfDifferentialCoefficient g U) Ω)
    (henergy : IntegrableOn (diskMapEnergyDensity g U) Ω) :
    IntegrableOn (hopfDifferentialCoefficient g U) Ω :=
  integrableOn_hopfDifferentialCoefficient g (hhol.continuousOn.aestronglyMeasurable hΩ) henergy

theorem radial_energy_difference_eq_re_hopf
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M) (z : ℂ) :
    (diskMapDirectionalEnergyDensity g U (fun z => radialDirection z) z -
      diskMapDirectionalEnergyDensity g U (fun z => Complex.I * (radialDirection z : ℂ)) z) / 2 =
      2 * (hopfDifferentialCoefficient g U z * (radialDirection z : ℂ) ^ 2).re := by
  let Q : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (g.inner (U z)).bilinearComp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)
  have hs : Q Complex.I 1 = Q 1 Complex.I := g.symm _ _ _
  change (Q (radialDirection z) (radialDirection z) -
    Q (Complex.I * (radialDirection z : ℂ)) (Complex.I * (radialDirection z : ℂ))) / 2 = _
  rw [bilinear_quadratic_sub_quarter_turn, hs]
  simp only [hopfDifferentialCoefficient, pow_two, Complex.mul_re, Complex.mul_im]
  change _ = 2 * (((Q 1 1 - Q Complex.I Complex.I) / 4) * _ -
    (-Q 1 Complex.I / 2) * _)
  ring

theorem radialDiskEnergyFirstVariation_eq_re_hopf_integral
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : closedDisk → M) (ψ : ℝ → ℝ) :
    radialDiskEnergyFirstVariation g u ψ =
      2 * ∫ z in Metric.ball (0 : ℂ) 1,
        deriv ψ (Complex.arg z / (2 * Real.pi)) *
          (hopfDifferentialCoefficient g (diskExtension u) z *
            (Complex.exp ((Complex.arg z : ℂ) * Complex.I)) ^ 2).re := by
  unfold radialDiskEnergyFirstVariation
  rw [← restrict_ball_eq_restrict_closedBall_complex (1 : ℝ), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : ℂ))] with z hz
  have he : (radialDirection z : ℂ) = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
    have h := radialDirection_reconstruct z
    rw [Complex.real_smul] at h
    have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    exact mul_left_cancel₀ hn (h.trans (Complex.norm_mul_exp_arg_mul_I z).symm)
  have h := radial_energy_difference_eq_re_hopf g (diskExtension u) z
  rw [he] at h
  calc
    _ = deriv ψ (Complex.arg z / (2 * Real.pi)) *
        ((diskMapDirectionalEnergyDensity g (diskExtension u) (fun z => radialDirection z) z -
          diskMapDirectionalEnergyDensity g (diskExtension u)
            (fun z => Complex.I * (radialDirection z : ℂ)) z) / 2) := by ring
    _ = _ := by rw [h]; ring

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem diskMapConformalAt_of_holomorphic_hopf_of_radial_variations
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (q : closedDisk → M)
    (hhol : DifferentiableOn ℂ (hopfDifferentialCoefficient g (diskExtension q))
      (Metric.ball (0 : ℂ) 1))
    (henergy : IntegrableOn (diskMapEnergyDensity g (diskExtension q))
      (Metric.ball (0 : ℂ) 1))
    (hstationary : ∀ ψ : ℝ → ℝ, Differentiable ℝ ψ →
      (∃ C : ℝ≥0, LipschitzWith C ψ) → Function.Periodic ψ 1 →
      radialDiskEnergyFirstVariation g q ψ = 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension q) z := by
  have hi := integrableOn_hopfDifferentialCoefficient_of_differentiableOn g
    Metric.isOpen_ball.measurableSet hhol henergy
  have hzero := eq_zero_on_unit_disk_of_holomorphic_radial_variations hhol hi (fun ψ hψ hLip hper => by
    have h := hstationary ψ hψ hLip hper
    rw [radialDiskEnergyFirstVariation_eq_re_hopf_integral] at h
    linarith)
  intro z hz
  exact (hopfDifferentialCoefficient_eq_zero_iff g (diskExtension q) z).mp (hzero hz)

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ (Fin n)
local notation "μ" => volume.restrict (Metric.ball (0 : V) 1)

theorem diskMapConformalAt_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun p : C(closedDisk, M) => riemannianDiskEnergy g p) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (w : V → F)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[μ]
      (fun x => fderiv ℝ (fun y => Φ (diskExtension (u n)
        (Complex.orthonormalBasisOneI.repr.symm y)) i) x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 μ) atTop (𝓝 0))
    (hweak : ∀ i (z : Lp V 2 μ),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (hae : ∀ᵐ x ∂μ,
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (v : V → F) (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[μ] w) (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    (q : C(closedDisk, M))
    (hq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      diskExtension q z = r (v (Complex.orthonormalBasisOneI.repr z)))
    {KΓ : ℝ≥0} (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (τ : C(loopCircle, loopCircle)) (hτ : IsWeaklyMonotoneOnce τ)
    (hτ0 : τ 0 = 0) (hτ1 : τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (hτ2 : τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : diskTrace q = γ.comp τ)
    : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension q) z := by
  let hv (i : Fin n) := (hw i).congr
    (hvw.symm.mono fun x hx => congrArg (fun y : F => y i) hx)
  have hvs := (contMDiffOn_representative_of_minimizing_sequence
    g hΦ hN hr hΦN hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK).2
  have hhopf := differentiableOn_hopfDifferentialCoefficient_representative_of_minimizing_sequence
    g hΦ hN hr hΦN hleft u hu hmin hs w hw hrep hL2 hae hweak v hvc hvw hvK
  have hsame : EqOn (hopfDifferentialCoefficient g (diskExtension q))
      (hopfDifferentialCoefficient g (fun z => r (v (Complex.orthonormalBasisOneI.repr z))))
      (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have heq : diskExtension q =ᶠ[𝓝 z]
        (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
      exact hq y hy
    unfold hopfDifferentialCoefficient diskMapPartial
    rw [heq.mfderiv_eq, heq.self_of_nhds]
    have hmap :
        ((tangentSpaceCast 𝓘(ℝ, E)
          (r (v (Complex.orthonormalBasisOneI.repr z)))
          (r (v (Complex.orthonormalBasisOneI.repr z))) :
          TangentSpace 𝓘(ℝ, E) (r (v (Complex.orthonormalBasisOneI.repr z))) →L[ℝ]
            TangentSpace 𝓘(ℝ, E) (r (v (Complex.orthonormalBasisOneI.repr z)))) ∘L
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E)
            (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) z)) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E)
          (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) z := by
      ext ξ
      rfl
    rw [hmap]
  have hhol := hhopf.congr hsame
  have henergy := (integrable_diskMapEnergyDensity_and_energy_eq_of_contDiffOn_representative
    g hN (hr.of_le (by simp)) (isCompact_range hΦ.continuous) hΦN
    q w hw v (hvs.of_le (by simp)) hvw hvK hq).1
  apply diskMapConformalAt_of_holomorphic_hopf_of_radial_variations g q hhol
    (henergy.mono_set Metric.ball_subset_closedBall)
  intro ψ hψ hLip hper
  obtain ⟨C, hC⟩ := hLip
  exact radialDiskEnergyFirstVariation_eq_zero_of_minimizing_sequence
    g hΦ hN hr hΦN hleft u hu hmin w hs hw hrep hweak hae
    v (hvs.of_le (by simp)) hvw hvK q hq hΓ τ hτ hτ0 hτ1 hτ2 htrace hψ hC hper

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M] [PreconnectedSpace M]

theorem diskMapConformalAt_of_harmonic_energy_minimizer
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t : ℝ => γ (t : loopCircle)))
    (q : C(closedDisk, M)) (hq : DiskSmoothInterior (E := E) q)
    (hharm : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g (diskExtension q) z = 0)
    (hE : IntegrableOn (diskMapEnergyDensity g (diskExtension q))
      (Metric.closedBall (0 : ℂ) 1))
    (τ : C(loopCircle, loopCircle)) (hτ : IsWeaklyMonotoneOnce τ)
    (hτ0 : τ 0 = 0) (hτ1 : τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (hτ2 : τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : diskTrace q = γ.comp τ)
    (hmin : riemannianDiskEnergy g q = sInf
      ((fun u : C(closedDisk, M) => riemannianDiskEnergy g u) ''
        weaklyMonotoneDiskCompetitors g γ)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension q) z := by
  have hhol := differentiableOn_hopfDifferentialCoefficient g Metric.isOpen_ball hq hharm
  obtain ⟨qn, τn, a, hqn, _, _, ha, halim, hcore, _, henergy, _⟩ :=
    exists_weakly_monotone_disks_tendsto_energy_of_contMDiffOn
      g γ hγ q (hq.of_le (by simp)) hE τ hτ hτ0 hτ1 hτ2 htrace
  apply diskMapConformalAt_of_holomorphic_hopf_of_radial_variations g q hhol
    (hE.mono_set Metric.ball_subset_closedBall)
  intro ψ hψ hLip hper
  obtain ⟨C, hC⟩ := hLip
  exact radialDiskEnergyFirstVariation_eq_zero_of_exhausting_recovery
    g q qn hqn (fun n => (ha n).2.le) halim hcore hE henergy hmin hψ hC hper

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Conformality.lean ======
