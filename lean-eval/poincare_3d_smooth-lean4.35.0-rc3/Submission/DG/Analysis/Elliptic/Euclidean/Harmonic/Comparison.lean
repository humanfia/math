-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/ComplexPlane/HarmonicMeanValue.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/HarmonicDecay.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/LaplaceCoefficient.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/Harmonic.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/Harmonic/Decay.lean, DifferentialGeometry/Analysis/Integration/Integral/QuadraticComparison.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/Harmonic/Comparison.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Submission.DG.Analysis.Calculus.Cutoff.Ball
import Submission.DG.External.DeGiorgi.Poincare
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue
import Submission.DG.External.DeGiorgi.WeakFormulation.SmoothTests
import Submission.DG.Analysis.Elliptic.Euclidean.WeakMaximumPrinciple
import Submission.DG.Analysis.Sobolev.Euclidean.DirichletEnergy.HarmonicMinimizer
import Submission.DG.Analysis.Sobolev.Euclidean.ZeroTrace.Composition
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Submission.DG.Analysis.InnerProductSpace.Laplacian
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Laplacian
import Submission.DG.Analysis.Elliptic.Euclidean.Regularity.Harmonic
import Submission.DG.Analysis.Integration.Integral.Laplacian
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative
import Submission.DG.Analysis.Integration.Lp.QuadraticDomination
import Submission.DG.External.DeGiorgi.WeakFormulation.ExistenceTheory
import Submission.DG.Analysis.Sobolev.Euclidean.WitnessCongruence
import Submission.DG.Analysis.Sobolev.Euclidean.DirichletEnergy.WeakLowerSemicontinuity
import Submission.DG.Analysis.Integration.Integral.MeanSquareDeviation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/HarmonicMeanValue.lean ======
section


noncomputable section
open Set Filter MeasureTheory InnerProductSpace Real
open scoped Topology

namespace InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem HarmonicOnNhd.integral_polar_circle
    {f : ℂ → F} {x : ℂ} {R r : ℝ}
    (hf : HarmonicOnNhd f (Metric.closedBall x R)) (hr : r ∈ Icc 0 R) :
    (∫ θ in Ioo (-Real.pi) Real.pi, f (x - Complex.polarCoord.symm (r, θ))) =
      (2 * Real.pi) • f x := by
  have hdisc : HarmonicOnNhd f (Metric.closedBall x |(-r)|) := by
    simpa only [abs_neg, abs_of_nonneg hr.1] using
      hf.mono (Metric.closedBall_subset_closedBall hr.2)
  have hmean := hdisc.circleAverage_eq
  rw [circleAverage_eq_integral_add (-Real.pi),
    intervalIntegral.integral_comp_add_right (fun θ => f (circleMap x (-r) θ))] at hmean
  have hends : (0 : ℝ) + -Real.pi = -Real.pi := by ring
  have hends' : 2 * Real.pi + -Real.pi = Real.pi := by ring
  rw [hends, hends'] at hmean
  have hpolar (θ : ℝ) : circleMap x (-r) θ = x - Complex.polarCoord.symm (r, θ) := by
    simp only [circleMap, Complex.polarCoord_symm_apply, Complex.ofReal_neg,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  simp_rw [hpolar] at hmean
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo] at hmean
  have h := congrArg (fun v : F => (2 * Real.pi) • v) hmean
  simpa only [smul_smul, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_smul] using h


theorem HarmonicOnNhd.integral_radial_smul
    {f : ℂ → F} {x : ℂ} {R : ℝ}
    (hf : HarmonicOnNhd f (Metric.closedBall x R))
    {κ : ℂ → ℝ} (hκ : Continuous κ)
    (hκsupport : tsupport κ ⊆ Metric.closedBall (0 : ℂ) R)
    (hκradial : ∀ z : ℂ, κ z = κ (‖z‖ : ℂ)) :
    (∫ z : ℂ, κ z • f (x - z)) = (∫ z : ℂ, κ z) • f x := by
  let H : ℝ × ℝ → F := fun p => p.1 • (κ (Complex.polarCoord.symm p) •
    f (x - Complex.polarCoord.symm p))
  let K : ℝ × ℝ → ℝ := fun p => p.1 * κ (Complex.polarCoord.symm p)
  let A : Set (ℝ × ℝ) := Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi
  have hAsub : A ⊆ Complex.polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨hr.1, hθ⟩
  have hzero (p : ℝ × ℝ) (hp : p ∈ Complex.polarCoord.target \ A) :
      κ (Complex.polarCoord.symm p) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hrR : p.1 ≤ R := by
      have hnorm := hκsupport hs
      simpa only [Metric.mem_closedBall, dist_zero_right,
        Complex.norm_polarCoord_symm, abs_of_pos (show 0 < p.1 from hp.1.1)] using hnorm
    exact hp.2 ⟨⟨hp.1.1, hrR⟩, hp.1.2⟩
  have hpolar : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hmap : MapsTo (fun p : ℝ × ℝ => x - Complex.polarCoord.symm p)
      (Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi) (Metric.closedBall x R) := by
    intro p hp
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
      Complex.norm_polarCoord_symm, abs_of_nonneg hp.1.1] using hp.1.2
  have hHcont : ContinuousOn H (Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi) :=
    continuous_fst.continuousOn.smul
      ((hκ.comp hpolar).continuousOn.smul
        (hf.continuousOn.comp (continuous_const.sub hpolar).continuousOn hmap))
  have hKcont : Continuous K := continuous_fst.mul (hκ.comp hpolar)
  have hAbox : A ⊆ Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi :=
    prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self
  have hHint : IntegrableOn H A :=
    (hHcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hAbox
  have hKint : IntegrableOn K A :=
    (hKcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hAbox
  have hHpolar : (∫ z : ℂ, κ z • f (x - z)) = ∫ p in A, H p := by
    rw [← Complex.integral_comp_polarCoord_symm]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      Complex.polarCoord.open_target.measurableSet hAsub (fun p hp => by
        rw [hzero p hp, zero_smul, smul_zero])
  have hKpolar : (∫ z : ℂ, κ z) = ∫ p in A, K p := by
    rw [← Complex.integral_comp_polarCoord_symm]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      Complex.polarCoord.open_target.measurableSet hAsub (fun p hp => by
        change p.1 * κ (Complex.polarCoord.symm p) = 0
        rw [hzero p hp, mul_zero])
  have hradial (r θ : ℝ) (hr : 0 ≤ r) :
      κ (Complex.polarCoord.symm (r, θ)) = κ (r : ℂ) := by
    rw [hκradial, Complex.norm_polarCoord_symm, abs_of_nonneg hr]
  rw [hHpolar, hKpolar]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
  rw [setIntegral_prod H hHint, setIntegral_prod K hKint, ← integral_smul_const]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have hH : (fun θ => H (r, θ)) =
      fun θ => (r * κ (r : ℂ)) • f (x - Complex.polarCoord.symm (r, θ)) := by
    funext θ
    dsimp [H]
    rw [hradial r θ hr.1.le, smul_smul]
  have hK : (fun θ => K (r, θ)) = fun _ => r * κ (r : ℂ) := by
    funext θ
    dsimp [K]
    rw [hradial r θ hr.1.le]
  change (∫ θ in Ioo (-Real.pi) Real.pi, H (r, θ)) =
    (∫ θ in Ioo (-Real.pi) Real.pi, K (r, θ)) • f x
  rw [hH, integral_smul, hf.integral_polar_circle ⟨hr.1.le, hr.2⟩, hK]
  rw [setIntegral_const]
  simp only [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos] :
    0 ≤ Real.pi - -Real.pi), smul_eq_mul, smul_smul]
  congr 1
  ring

end InnerProductSpace

end

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem harmonic_norm_sq_le_integral_norm_sq
    {f : ℂ → F} {x : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : HarmonicOnNhd f (Metric.closedBall x R)) :
    ‖f x‖ ^ 2 ≤ (4 / (Real.pi * R ^ 2)) * ∫ y in Metric.closedBall x R, ‖f y‖ ^ 2 := by
  let B := Metric.closedBall (0 : ℂ) R
  let κ := ballCutoff (0 : ℂ) (R / 2) R
  have hhalf : R / 2 < R := half_lt_self hR
  have hhalf0 : 0 ≤ R / 2 := by positivity
  have hκ : Continuous κ := (ballCutoff_contDiff (0 : ℂ) (R / 2) R).continuous
  have hκs : tsupport κ ⊆ B := ballCutoff_tsupport_subset_closedBall hhalf0 hhalf
  have hκ0 (z : ℂ) : 0 ≤ κ z := (ballCutoff_mem_Icc 0 (R / 2) R z).1
  have hκ1 (z : ℂ) : κ z ≤ 1 := (ballCutoff_mem_Icc 0 (R / 2) R z).2
  have hrad (z : ℂ) : κ z = κ (‖z‖ : ℂ) := by
    simp only [κ, ballCutoff, ballCutoffArgument, sub_zero, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
  have hmaps : MapsTo (fun z : ℂ => x - z) B (Metric.closedBall x R) := by
    intro z hz
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
      sub_zero, B] using hz
  have hfc : ContinuousOn (fun z : ℂ => f (x - z)) B :=
    hf.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hmaps
  have hki : IntegrableOn κ B := hκ.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hqi : IntegrableOn (fun z : ℂ => ‖f (x - z)‖ ^ 2) B :=
    (hfc.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  have hkqi : IntegrableOn (fun z : ℂ => ‖f (x - z)‖ ^ 2 * κ z) B :=
    ((hfc.norm.pow 2).mul hκ.continuousOn).integrableOn_compact (isCompact_closedBall _ _)
  let I := ∫ z in B, κ z
  let J := ∫ z in B, ‖f (x - z)‖ * κ z
  let Q := ∫ z in B, ‖f (x - z)‖ ^ 2
  have hIeq : I = ∫ z, κ z := setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => image_eq_zero_of_notMem_tsupport (fun h => hz (hκs h)))
  have hIlow : Real.pi * (R / 2) ^ 2 ≤ I := by
    have hvol : volume.real (Metric.closedBall (0 : ℂ) (R / 2)) = Real.pi * (R / 2) ^ 2 := by
      rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hhalf0, ENNReal.coe_toReal]
      change (R / 2) ^ 2 * Real.pi = Real.pi * (R / 2) ^ 2
      ring
    calc
      _ = ∫ z in Metric.closedBall (0 : ℂ) (R / 2), (1 : ℝ) := by simp [hvol]
      _ = ∫ z in Metric.closedBall (0 : ℂ) (R / 2), κ z := by
        apply setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
        intro z hz
        exact (ballCutoff_eq_one_of_mem_closedBall hhalf0 hhalf hz).symm
      _ ≤ I := setIntegral_mono_set hki (Eventually.of_forall hκ0)
        (Eventually.of_forall (Metric.closedBall_subset_closedBall hhalf.le))
  have hI : 0 < I := (mul_pos Real.pi_pos (sq_pos_of_pos (half_pos hR))).trans_le hIlow
  have hN : I * ‖f x‖ ≤ J := by
    have hmean := hf.integral_radial_smul hκ hκs hrad
    rw [← hIeq] at hmean
    have heq : (∫ z in B, κ z • f (x - z)) = I • f x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact hmean
      · intro z hz
        rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hκs h)), zero_smul]
    have hh := norm_integral_le_integral_norm
      (f := fun z => κ z • f (x - z)) (μ := volume.restrict B)
    rw [heq, norm_smul, Real.norm_of_nonneg hI.le] at hh
    simpa only [norm_smul, Real.norm_of_nonneg (hκ0 _), mul_comm] using hh
  have hcs : J ^ 2 ≤ I * Q := by
    have hh := DeGiorgi.weighted_power_mean_setIntegral (μ := volume)
      (s := B) Metric.isClosed_closedBall.measurableSet (p := (2 : ℝ)) (by norm_num)
      (f := fun z => ‖f (x - z)‖) (w := κ) (fun z => norm_nonneg _) hκ0
      (hfc.norm.aemeasurable Metric.isClosed_closedBall.measurableSet) hki
      (by simpa only [Real.rpow_two] using hkqi)
    simp only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hI.le
    exact integral_mono_ae hkqi hqi (Eventually.of_forall fun z =>
      mul_le_of_le_one_right (sq_nonneg _) (hκ1 z))
  have hJs : 0 ≤ J := integral_nonneg (fun z => mul_nonneg (norm_nonneg _) (hκ0 z))
  have hN2 := (sq_le_sq₀ (mul_nonneg hI.le (norm_nonneg _)) hJs).mpr hN
  have hIQ : I * ‖f x‖ ^ 2 ≤ Q := by
    apply (mul_le_mul_iff_of_pos_left hI).mp
    nlinarith
  have hfinal : Real.pi * (R / 2) ^ 2 * ‖f x‖ ^ 2 ≤ Q :=
    (mul_le_mul_of_nonneg_right hIlow (sq_nonneg _)).trans hIQ
  have hQ : Q = ∫ y in Metric.closedBall x R, ‖f y‖ ^ 2 := by
    have hp : (fun z : ℂ => x - z) ⁻¹' Metric.closedBall x R = B := by
      ext z
      simp only [mem_preimage, Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left,
        norm_neg, B, sub_zero]
    have hm := (volume : Measure ℂ).measurePreserving_sub_left x
    have hh := hm.setIntegral_preimage_emb
      ((Homeomorph.subLeft x).toMeasurableEquiv.measurableEmbedding) (fun y => ‖f y‖ ^ 2)
      (Metric.closedBall x R)
    rwa [hp] at hh
  rw [hQ] at hfinal
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos Real.pi_pos (sq_pos_of_pos hR))).mpr
  nlinarith

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/HarmonicMeanValue.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/HarmonicDecay.lean ======
section


noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem harmonic_integral_norm_sq_le_radius_ratio_sq
    {f : ℂ → F} {c : ℂ} {r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 2)
    (hf : HarmonicOnNhd f (Metric.ball c R))
    (hi : IntegrableOn (fun z => ‖f z‖ ^ 2) (Metric.ball c R)) :
    (∫ z in Metric.ball c r, ‖f z‖ ^ 2) ≤
      16 * (r / R) ^ 2 * ∫ z in Metric.ball c R, ‖f z‖ ^ 2 := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball c r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hpt (x : ℂ) (hx : x ∈ Metric.ball c r) :
      ‖f x‖ ^ 2 ≤ (16 / (Real.pi * R ^ 2)) * ∫ z in Metric.ball c R, ‖f z‖ ^ 2 := by
    have hxR : dist x c < R / 2 := (Metric.mem_ball.mp hx).trans_le hrR
    have hsub : Metric.closedBall x (R / 2) ⊆ Metric.ball c R := by
      intro y hy
      exact Metric.mem_ball.mpr (by linarith [Metric.mem_closedBall.mp hy, dist_triangle y x c])
    have hm := harmonic_norm_sq_le_integral_norm_sq (half_pos hR) (hf.mono hsub)
    have hmono : (∫ y in Metric.closedBall x (R / 2), ‖f y‖ ^ 2) ≤
        ∫ y in Metric.ball c R, ‖f y‖ ^ 2 :=
      setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall hsub)
    have hc : 0 ≤ 4 / (Real.pi * (R / 2) ^ 2) := by positivity
    have ht := hm.trans (mul_le_mul_of_nonneg_left hmono hc)
    have hratio : 4 / (Real.pi * (R / 2) ^ 2) = 16 / (Real.pi * R ^ 2) := by ring
    rwa [hratio] at ht
  have hsub : Metric.ball c r ⊆ Metric.ball c R := Metric.ball_subset_ball (by linarith)
  have hh : (∫ z in Metric.ball c r, ‖f z‖ ^ 2) ≤
      ∫ _z in Metric.ball c r,
        (16 / (Real.pi * R ^ 2)) * ∫ z in Metric.ball c R, ‖f z‖ ^ 2 := by
    apply integral_mono_ae (hi.mono_set hsub) (integrable_const _)
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hpt x hx
  have hvol : volume.real (Metric.ball c r) = Real.pi * r ^ 2 := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr, ENNReal.coe_toReal]
    change r ^ 2 * Real.pi = Real.pi * r ^ 2
    ring
  rw [integral_const, Measure.real, Measure.restrict_apply_univ,
    ← Measure.real, smul_eq_mul, hvol] at hh
  have heq : (Real.pi * r ^ 2) * ((16 / (Real.pi * R ^ 2)) *
      ∫ z in Metric.ball c R, ‖f z‖ ^ 2) =
      16 * (r / R) ^ 2 * ∫ z in Metric.ball c R, ‖f z‖ ^ 2 := by
    field_simp [Real.pi_ne_zero, hR.ne']
  exact hh.trans_eq heq

theorem harmonic_integral_derivative_sq_le_radius_ratio_sq
    {f : ℂ → ℝ} {c : ℂ} {r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 2)
    (hf : HarmonicOnNhd f (Metric.ball c R))
    (hi : IntegrableOn (fun z => (fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z Complex.I) ^ 2)
      (Metric.ball c R)) :
    (∫ z in Metric.ball c r, (fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z Complex.I) ^ 2) ≤
      16 * (r / R) ^ 2 * ∫ z in Metric.ball c R,
        (fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z Complex.I) ^ 2 := by
  let g : ℂ → ℂ := fun z => fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I
  have hg : HarmonicOnNhd g (Metric.ball c R) :=
    fun z hz => (HarmonicAt.analyticAt_complex_partial (hf z hz)).harmonicAt
  have heq (z : ℂ) : ‖g z‖ ^ 2 = (fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z Complex.I) ^ 2 := by
    rw [Complex.sq_norm]
    simp [g, Complex.normSq_apply]
    ring
  have hgi : IntegrableOn (fun z => ‖g z‖ ^ 2) (Metric.ball c R) := by simpa only [heq] using hi
  simpa only [heq] using harmonic_integral_norm_sq_le_radius_ratio_sq hR hr hrR hg hgi

end DifferentialGeometry.Analysis

end

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem holomorphic_norm_deriv_sq_le_integral_norm_sq
    {f : ℂ → ℂ} {c x : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.ball c R))
    (hi : IntegrableOn (fun z => ‖f z‖ ^ 2) (Metric.ball c R))
    (hx : x ∈ Metric.ball c (R / 4)) :
    ‖deriv f x‖ ^ 2 ≤ (256 / (Real.pi * R ^ 4)) * ∫ z in Metric.ball c R, ‖f z‖ ^ 2 := by
  let E := ∫ z in Metric.ball c R, ‖f z‖ ^ 2
  have hE : 0 ≤ E := integral_nonneg fun z => sq_nonneg _
  let C := Real.sqrt ((16 / (Real.pi * R ^ 2)) * E)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hCeq : C ^ 2 = (16 / (Real.pi * R ^ 2)) * E := Real.sq_sqrt (by positivity)
  have hball : Metric.closedBall x (R / 4) ⊆ Metric.ball c (R / 2) := by
    intro y hy
    exact Metric.mem_ball.mpr (by
      linarith [Metric.mem_closedBall.mp hy, Metric.mem_ball.mp hx, dist_triangle y x c])
  have hballR : Metric.closedBall x (R / 4) ⊆ Metric.ball c R :=
    hball.trans (Metric.ball_subset_ball (by linarith))
  have hnorm (y : ℂ) (hy : y ∈ Metric.closedBall x (R / 4)) : ‖f y‖ ≤ C := by
    have hyR := hball hy
    have hsub : Metric.closedBall y (R / 2) ⊆ Metric.ball c R := by
      intro z hz
      exact Metric.mem_ball.mpr (by
        linarith [Metric.mem_closedBall.mp hz, Metric.mem_ball.mp hyR, dist_triangle z y c])
    have hm := harmonic_norm_sq_le_integral_norm_sq (half_pos hR)
      (fun z hz => (hf z (hsub hz)).harmonicAt)
    have hmono : (∫ z in Metric.closedBall y (R / 2), ‖f z‖ ^ 2) ≤ E :=
      setIntegral_mono_set hi (Eventually.of_forall fun z => sq_nonneg _)
        (Eventually.of_forall hsub)
    have hratio : 4 / (Real.pi * (R / 2) ^ 2) = 16 / (Real.pi * R ^ 2) := by ring
    rw [hratio] at hm
    have hh := hm.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
    exact (sq_le_sq₀ (norm_nonneg _) hC).mp (hh.trans_eq hCeq.symm)
  have hdc : DiffContOnCl ℂ f (Metric.ball x (R / 4)) :=
    ⟨(hf.mono (Metric.ball_subset_closedBall.trans hballR)).differentiableOn,
      (hf.continuousOn.mono hballR).mono Metric.closure_ball_subset_closedBall⟩
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < R / 4)
    hdc (fun y hy => hnorm y (Metric.sphere_subset_closedBall hy))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [div_pow, hCeq] at hsq
  have heq : ((16 / (Real.pi * R ^ 2)) * E) / (R / 4) ^ 2 =
      (256 / (Real.pi * R ^ 4)) * E := by ring
  exact hsq.trans_eq heq

end DifferentialGeometry.Analysis

end

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem holomorphic_integral_sub_center_sq_le_radius_ratio_pow_four
    {f : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 4)
    (hf : AnalyticOnNhd ℂ f (Metric.ball c R))
    (hi : IntegrableOn (fun z => ‖f z‖ ^ 2) (Metric.ball c R)) :
    (∫ z in Metric.ball c r, ‖f z - f c‖ ^ 2) ≤
      256 * (r / R) ^ 4 * ∫ z in Metric.ball c R, ‖f z‖ ^ 2 := by
  let E := ∫ z in Metric.ball c R, ‖f z‖ ^ 2
  have hE : 0 ≤ E := integral_nonneg fun z => sq_nonneg _
  let C := Real.sqrt ((256 / (Real.pi * R ^ 4)) * E)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hCeq : C ^ 2 = (256 / (Real.pi * R ^ 4)) * E := Real.sq_sqrt (by positivity)
  have hder (x : ℂ) (hx : x ∈ Metric.ball c (R / 4)) : ‖deriv f x‖ ≤ C := by
    apply (sq_le_sq₀ (norm_nonneg _) hC).mp
    exact (holomorphic_norm_deriv_sq_le_integral_norm_sq hR hf hi hx).trans_eq hCeq.symm
  have hbd : Metric.closedBall c r ⊆ Metric.ball c R := Metric.closedBall_subset_ball (by linarith)
  have hfi : IntegrableOn (fun z => ‖f z - f c‖ ^ 2) (Metric.ball c r) := by
    exact (((hf.continuousOn.mono hbd).sub continuousOn_const).norm.pow 2).integrableOn_compact
      (isCompact_closedBall c r) |>.mono_set Metric.ball_subset_closedBall
  let : IsFiniteMeasure (volume.restrict (Metric.ball c r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hpt (x : ℂ) (hx : x ∈ Metric.ball c r) : ‖f x - f c‖ ^ 2 ≤ C ^ 2 * r ^ 2 := by
    have hxq : x ∈ Metric.ball c (R / 4) := Metric.ball_subset_ball hrR hx
    have hcq : c ∈ Metric.ball c (R / 4) := Metric.mem_ball_self (by positivity)
    have hlip := (convex_ball c (R / 4)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hf z (Metric.ball_subset_ball (by linarith : R / 4 ≤ R) hz)).differentiableAt)
      hder hcq hxq
    have hd : ‖x - c‖ ≤ r := by
      simpa only [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hx).le
    have hh := hlip.trans (mul_le_mul_of_nonneg_left hd hC)
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hbound : (∫ z in Metric.ball c r, ‖f z - f c‖ ^ 2) ≤
      ∫ _z in Metric.ball c r, C ^ 2 * r ^ 2 := by
    apply integral_mono_ae hfi (integrable_const _)
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hpt x hx
  have hvol : volume.real (Metric.ball c r) = Real.pi * r ^ 2 := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr, ENNReal.coe_toReal]
    change r ^ 2 * Real.pi = Real.pi * r ^ 2
    ring
  rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, hvol, hCeq] at hbound
  have heq : Real.pi * r ^ 2 * ((256 / (Real.pi * R ^ 4)) * E * r ^ 2) =
      256 * (r / R) ^ 4 * E := by
    field_simp [Real.pi_ne_zero, hR.ne']
  exact hbound.trans_eq heq

theorem harmonic_integral_derivative_sub_center_sq_le_radius_ratio_pow_four
    {f : ℂ → ℝ} {c : ℂ} {r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 4)
    (hf : HarmonicOnNhd f (Metric.ball c R)) (a b : ℝ)
    (hi : IntegrableOn (fun z => (fderiv ℝ f z 1 - a) ^ 2 + (fderiv ℝ f z Complex.I - b) ^ 2)
      (Metric.ball c R)) :
    (∫ z in Metric.ball c r,
      (fderiv ℝ f z 1 - fderiv ℝ f c 1) ^ 2 +
        (fderiv ℝ f z Complex.I - fderiv ℝ f c Complex.I) ^ 2) ≤
      256 * (r / R) ^ 4 * ∫ z in Metric.ball c R,
        (fderiv ℝ f z 1 - a) ^ 2 + (fderiv ℝ f z Complex.I - b) ^ 2 := by
  let g : ℂ → ℂ := fun z => (fderiv ℝ f z 1 - a) - Complex.I * (fderiv ℝ f z Complex.I - b)
  have hg : AnalyticOnNhd ℂ g (Metric.ball c R) := by
    have heq : g = (fun z => (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) -
        (a - Complex.I * b)) := by funext z; dsimp only [g]; ring
    rw [heq]
    exact fun z hz => (HarmonicAt.analyticAt_complex_partial (hf z hz)).sub analyticAt_const
  have heq (z : ℂ) : ‖g z‖ ^ 2 = (fderiv ℝ f z 1 - a) ^ 2 +
      (fderiv ℝ f z Complex.I - b) ^ 2 := by
    rw [Complex.sq_norm]
    simp [g, Complex.normSq_apply]
    ring
  have hdiff (z : ℂ) : ‖g z - g c‖ ^ 2 =
      (fderiv ℝ f z 1 - fderiv ℝ f c 1) ^ 2 +
        (fderiv ℝ f z Complex.I - fderiv ℝ f c Complex.I) ^ 2 := by
    rw [Complex.sq_norm]
    simp [g, Complex.normSq_apply]
    ring
  have hgi : IntegrableOn (fun z => ‖g z‖ ^ 2) (Metric.ball c R) := by simpa only [heq] using hi
  simpa only [heq, hdiff] using
    holomorphic_integral_sub_center_sq_le_radius_ratio_pow_four hR hr hrR hg hgi

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/HarmonicDecay.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/LaplaceCoefficient.lean ======
section


noncomputable section
open Set Filter MeasureTheory
open scoped RealInnerProductSpace

namespace DeGiorgi

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem matMulE_one (v : V) : matMulE 1 v = v := by
  ext i
  simp only [matMulE_apply, Matrix.one_mulVec]

def EllipticCoeff.identity (d : ℕ) [NeZero d] (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    EllipticCoeff d Ω where
  a := fun _ => 1
  lam := 1
  Λ := 1
  measurable_comp := fun _ _ => measurable_const
  hlam := zero_lt_one
  hΛ := le_rfl
  coercive := Eventually.of_forall fun _ v => by
    rw [one_mul, matMulE_one, real_inner_self_eq_norm_sq]
  coercive_inv := Eventually.of_forall fun _ v => by
    rw [inv_one, one_mul, inv_one, matMulE_one, real_inner_self_eq_norm_sq]

theorem EllipticCoeff.identity_a [NeZero d] (Ω : Set V) (x : V) :
    (EllipticCoeff.identity d Ω).a x = 1 := rfl

theorem EllipticCoeff.identity_lam [NeZero d] (Ω : Set V) :
    (EllipticCoeff.identity d Ω).lam = 1 := rfl

theorem EllipticCoeff.identity_Λ [NeZero d] (Ω : Set V) :
    (EllipticCoeff.identity d Ω).Λ = 1 := rfl

theorem bilinFormOfCoeff_identity [NeZero d] {Ω : Set V} {u v : V → ℝ}
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω) :
    bilinFormOfCoeff (EllipticCoeff.identity d Ω) hu hv =
      ∫ x in Ω, inner ℝ (hu.weakGrad x) (hv.weakGrad x) := by
  simp only [bilinFormOfCoeff, bilinFormIntegrandOfCoeff, EllipticCoeff.identity, matMulE_one]

end DeGiorgi

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/LaplaceCoefficient.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/Harmonic.lean ======
section


noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_harmonic_replacement_with_coordinate_bounds
    {ι : Type*} [Fintype ι] (hd : 2 ≤ d) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {u : E → EuclideanSpace ℝ ι}
    (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω)
    (C : ι → ℝ) (hC : ∀ᵐ x ∂volume.restrict Ω, ∀ i, |u x i| ≤ C i) :
    ∃ (h : E → EuclideanSpace ℝ ι)
      (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) Ω),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => h x i - u x i) Ω) ∧
      (∀ᵐ x ∂volume.restrict Ω, ∀ i, |h x i| ≤ C i) ∧
      (∀ i (φ : E → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
        (∫ x in Ω, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) ∧
      ∀ (v : E → EuclideanSpace ℝ ι),
        (∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - u x i) Ω) →
        ∀ hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω,
          (∑ i, ∫ x in Ω, ‖(hh i).weakGrad x‖ ^ 2) ≤
            ∑ i, ∫ x in Ω, ‖(hv i).weakGrad x‖ ^ 2 := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨h, htrace, hh, hmin, heuler⟩ :=
    exists_weakly_harmonic_dirichlet_minimizer hd hΩ hΩb (fun i => (hu i).memW1p)
  have hsol (i : ι) : DeGiorgi.IsHomogeneousWeakSolution (DeGiorgi.EllipticCoeff.identity d Ω)
      (fun x => h x i) := by
    refine ⟨(hh i).memW1p, ?_⟩
    apply DeGiorgi.bilinFormOfCoeff_eq_of_isSmoothTestOn hΩ
      (DeGiorgi.EllipticCoeff.identity d Ω) (fun _ => 0)
      (by intros; simp) (by intros; simp) 0 (by intros; simp) (hh i)
    intro φ hφ
    simpa only [DeGiorgi.bilinFormOfCoeff_identity, DeGiorgi.smoothTestWitness] using heuler i φ hφ
  have hbound (i : ι) : ∀ᵐ x ∂volume.restrict Ω, |h x i| ≤ C i :=
    (hsol i).ae_abs_le_of_memH01_sub hd hΩ hΩb (hu i) (htrace i) (hC.mono fun x hx => hx i)
  exact ⟨h, hh, htrace, ae_all_iff.mpr hbound, heuler, hmin⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ ι
local notation "F" => EuclideanSpace ℝ κ

theorem exists_harmonic_replacement_comp_of_coordinate_bounds
    {b : V} {a : ℝ} {z : V → E} {w : V → F}
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (Metric.ball b a))
    (C : ι → ℝ) (hzC : ∀ᵐ x ∂volume.restrict (Metric.ball b a), ∀ i, |z x i| ≤ C i)
    (T : E → F) (hT : ContDiff ℝ 1 T) {L : ℝ} (hL : ∀ y, ‖fderiv ℝ T y‖ ≤ L)
    (hTw : (fun x => T (z x)) =ᵐ[volume.restrict (Metric.ball b a)] w)
    {K : Set F} (hTK : MapsTo T {y | ∀ i, |y i| ≤ C i} K) :
    ∃ (h : V → E)
      (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) (Metric.ball b a))
      (hq : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => T (h x) k) (Metric.ball b a)),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => h x i - z x i) (Metric.ball b a)) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball b a), ∀ i, |h x i| ≤ C i) ∧
      (∀ k, DeGiorgi.MemW01p 2 (fun x => T (h x) k - w x k) (Metric.ball b a)) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball b a), T (h x) ∈ K) ∧
      (∀ k x j, (hq k).weakGrad x j =
        (fderiv ℝ T (h x) (WithLp.toLp 2 (fun i => (hh i).weakGrad x j))) k) ∧
      (∀ i (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (Metric.ball b a) φ →
        (∫ x in Metric.ball b a, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) ∧
      ∀ (v : V → E),
        (∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - z x i) (Metric.ball b a)) →
        ∀ hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball b a),
          (∑ i, ∫ x in Metric.ball b a, ‖(hh i).weakGrad x‖ ^ 2) ≤
            ∑ i, ∫ x in Metric.ball b a, ‖(hv i).weakGrad x‖ ^ 2 := by
  obtain ⟨h, hh, htrace, hbound, hEuler, hmin⟩ :=
    exists_harmonic_replacement_with_coordinate_bounds (by norm_num : 2 ≤ 2)
      Metric.isOpen_ball Metric.isBounded_ball hz C hzC
  obtain ⟨hq, hgrad⟩ := exists_memW1pWitnesses_comp_contDiff_on_ball_of_bounded_fderiv hh T hT hL
  have htraceT := memW01p_comp_sub_of_bounded_fderiv hz htrace T hT hL
  refine ⟨h, hh, hq, htrace, hbound, ?_, hbound.mono (fun x hx => hTK hx), hgrad, hEuler, hmin⟩
  intro k
  apply (htraceT k).congr
  exact hTw.mono fun x hx => by dsimp only at hx ⊢; rw [hx]

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ ι

theorem ae_norm_sub_le_of_weakly_harmonic_of_memW01p_sub
    {Ω : Set V} (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u h : V → F}
    (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω)
    (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) Ω)
    (htrace : ∀ i, DeGiorgi.MemW01p 2 (fun x => h x i - u x i) Ω)
    (hEuler : ∀ i (φ : V → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0)
    (c : F) {K : ℝ} (hK : ∀ᵐ x ∂volume.restrict Ω, ‖u x - c‖ ≤ K) :
    ∀ᵐ x ∂volume.restrict Ω, ‖h x - c‖ ≤ Fintype.card ι * K := by
  classical
  have hsol (i : ι) : DeGiorgi.IsHomogeneousWeakSolution (DeGiorgi.EllipticCoeff.identity d Ω)
      (fun x => h x i) := by
    refine ⟨(hh i).memW1p, ?_⟩
    apply DeGiorgi.bilinFormOfCoeff_eq_of_isSmoothTestOn hΩ
      (DeGiorgi.EllipticCoeff.identity d Ω) (fun _ => 0)
      (by intros; simp) (by intros; simp) 0 (by intros; simp) (hh i)
    intro φ hφ
    simpa only [DeGiorgi.bilinFormOfCoeff_identity, DeGiorgi.smoothTestWitness] using hEuler i φ hφ
  have hcomp (i : ι) : ∀ᵐ x ∂volume.restrict Ω, |h x i - c i| ≤ K :=
    (hsol i).ae_abs_sub_le_of_memH01_sub hd hΩ hΩb (hu i) (htrace i) (c i)
      (hK.mono fun x hx => by
        have hc : |u x i - c i| ≤ ‖u x - c‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u x - c) i
        exact hc.trans hx)
  filter_upwards [ae_all_iff.mpr hcomp] with x hx
  have heq : (∑ i, EuclideanSpace.single i ((h x - c) i)) = h x - c := by ext; simp
  calc
    ‖h x - c‖ = ‖∑ i, EuclideanSpace.single i ((h x - c) i)‖ := by rw [heq]
    _ ≤ ∑ i, ‖EuclideanSpace.single i ((h x - c) i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, K := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [PiLp.norm_single, Real.norm_eq_abs, PiLp.sub_apply] using hx i
    _ = Fintype.card ι * K := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/Harmonic.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/Harmonic/Decay.lean ======
section


noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology

namespace InnerProductSpace

theorem HarmonicOnNhd.comp_linearIsometryEquiv
    {E G F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : G → F} {U : Set G} (hf : HarmonicOnNhd f U) (e : E ≃ₗᵢ[ℝ] G) :
    HarmonicOnNhd (f ∘ e) (e ⁻¹' U) := by
  intro x hx
  refine ⟨(hf (e x) hx).1.comp x e.toContinuousLinearEquiv.contDiff.contDiffAt, ?_⟩
  have hh := e.continuous.continuousAt.preimage_mem_nhds (hf (e x) hx).2
  filter_upwards [hh] with y hy
  rw [LinearIsometryEquiv.laplacian_comp e f y]
  exact hy

end InnerProductSpace

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem harmonic_integral_gradient_sq_le_radius_ratio_sq
    {f : V → ℝ} {c : V} {r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 2)
    (hf : HarmonicOnNhd f (Metric.ball c R))
    (hi : IntegrableOn (fun x => ∑ j : Fin 2,
      (fderiv ℝ f x (EuclideanSpace.single j 1)) ^ 2) (Metric.ball c R)) :
    (∫ x in Metric.ball c r, ∑ j : Fin 2, (fderiv ℝ f x (EuclideanSpace.single j 1)) ^ 2) ≤
      16 * (r / R) ^ 2 * ∫ x in Metric.ball c R,
        ∑ j : Fin 2, (fderiv ℝ f x (EuclideanSpace.single j 1)) ^ 2 := by
  let e := Complex.orthonormalBasisOneI.repr
  let g := f ∘ e
  have hpre (s : ℝ) : e ⁻¹' Metric.ball c s = Metric.ball (e.symm c) s := by
    ext x
    simp only [mem_preimage, Metric.mem_ball]
    rw [← e.dist_map, e.apply_symm_apply]
  have hg : HarmonicOnNhd g (Metric.ball (e.symm c) R) := by
    simpa only [hpre] using hf.comp_linearIsometryEquiv e
  have hrepr (j : Fin 2) : e (Complex.orthonormalBasisOneI j) = EuclideanSpace.single j 1 :=
    Complex.orthonormalBasisOneI.repr_self j
  have hd (j : Fin 2) (z : ℂ) : fderiv ℝ g z (Complex.orthonormalBasisOneI j) =
      fderiv ℝ f (e z) (EuclideanSpace.single j 1) := by
    rw [show g = f ∘ e.toContinuousLinearEquiv by rfl, e.toContinuousLinearEquiv.comp_right_fderiv]
    change fderiv ℝ f (e z) (e (Complex.orthonormalBasisOneI j)) = _
    rw [hrepr]
  let D := fun x => ∑ j : Fin 2, (fderiv ℝ f x (EuclideanSpace.single j 1)) ^ 2
  have hsum (z : ℂ) : (fderiv ℝ g z 1) ^ 2 + (fderiv ℝ g z Complex.I) ^ 2 = D (e z) := by
    have h0 := hd 0 z
    have h1 := hd 1 z
    simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    dsimp only [D]
    rw [Fin.sum_univ_two, h0, h1]
  have hmp (s : ℝ) : MeasurePreserving e (volume.restrict (Metric.ball (e.symm c) s))
      (volume.restrict (Metric.ball c s)) := by
    have hh := e.measurePreserving.restrict_preimage
      (s := Metric.ball c s) Metric.isOpen_ball.measurableSet
    rwa [hpre] at hh
  have hgi : IntegrableOn (fun z => (fderiv ℝ g z 1) ^ 2 + (fderiv ℝ g z Complex.I) ^ 2)
      (Metric.ball (e.symm c) R) := by
    simp_rw [hsum]
    exact (hmp R).integrable_comp_of_integrable hi
  have hint (s : ℝ) : (∫ z in Metric.ball (e.symm c) s,
      (fderiv ℝ g z 1) ^ 2 + (fderiv ℝ g z Complex.I) ^ 2) = ∫ x in Metric.ball c s, D x := by
    simp_rw [hsum]
    exact (hmp s).integral_comp e.toMeasurableEquiv.measurableEmbedding D
  have hh := harmonic_integral_derivative_sq_le_radius_ratio_sq hR hr hrR hg hgi
  rwa [hint r, hint R] at hh

end DifferentialGeometry.Analysis

end

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem harmonic_integral_gradient_sub_center_sq_le_radius_ratio_pow_four
    {f : V → ℝ} {c : V} {r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 4)
    (hf : HarmonicOnNhd f (Metric.ball c R)) (p : V)
    (hi : IntegrableOn (fun x => ∑ j : Fin 2,
      (fderiv ℝ f x (EuclideanSpace.single j 1) - p j) ^ 2) (Metric.ball c R)) :
    (∫ x in Metric.ball c r, ∑ j : Fin 2,
      (fderiv ℝ f x (EuclideanSpace.single j 1) - fderiv ℝ f c (EuclideanSpace.single j 1)) ^ 2) ≤
      256 * (r / R) ^ 4 * ∫ x in Metric.ball c R,
        ∑ j : Fin 2, (fderiv ℝ f x (EuclideanSpace.single j 1) - p j) ^ 2 := by
  let e := Complex.orthonormalBasisOneI.repr
  let g := f ∘ e
  have hpre (s : ℝ) : e ⁻¹' Metric.ball c s = Metric.ball (e.symm c) s := by
    ext x
    simp only [mem_preimage, Metric.mem_ball]
    rw [← e.dist_map, e.apply_symm_apply]
  have hg : HarmonicOnNhd g (Metric.ball (e.symm c) R) := by
    simpa only [hpre] using hf.comp_linearIsometryEquiv e
  have hrepr (j : Fin 2) : e (Complex.orthonormalBasisOneI j) = EuclideanSpace.single j 1 :=
    Complex.orthonormalBasisOneI.repr_self j
  have hd (j : Fin 2) (z : ℂ) : fderiv ℝ g z (Complex.orthonormalBasisOneI j) =
      fderiv ℝ f (e z) (EuclideanSpace.single j 1) := by
    rw [show g = f ∘ e.toContinuousLinearEquiv by rfl, e.toContinuousLinearEquiv.comp_right_fderiv]
    change fderiv ℝ f (e z) (e (Complex.orthonormalBasisOneI j)) = _
    rw [hrepr]
  let D := fun x => ∑ j : Fin 2, (fderiv ℝ f x (EuclideanSpace.single j 1) - p j) ^ 2
  have hsum (z : ℂ) :
      (fderiv ℝ g z 1 - p 0) ^ 2 + (fderiv ℝ g z Complex.I - p 1) ^ 2 = D (e z) := by
    have h0 := hd 0 z
    have h1 := hd 1 z
    simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    dsimp only [D]
    rw [Fin.sum_univ_two, h0, h1]
  have hmp (s : ℝ) : MeasurePreserving e (volume.restrict (Metric.ball (e.symm c) s))
      (volume.restrict (Metric.ball c s)) := by
    have hh := e.measurePreserving.restrict_preimage
      (s := Metric.ball c s) Metric.isOpen_ball.measurableSet
    rwa [hpre] at hh
  have hgi : IntegrableOn (fun z => (fderiv ℝ g z 1 - p 0) ^ 2 + (fderiv ℝ g z Complex.I - p 1) ^ 2)
      (Metric.ball (e.symm c) R) := by
    simp_rw [hsum]
    exact (hmp R).integrable_comp_of_integrable hi
  have hint (s : ℝ) : (∫ z in Metric.ball (e.symm c) s,
      (fderiv ℝ g z 1 - p 0) ^ 2 + (fderiv ℝ g z Complex.I - p 1) ^ 2) =
      ∫ x in Metric.ball c s, D x := by
    simp_rw [hsum]
    exact (hmp s).integral_comp e.toMeasurableEquiv.measurableEmbedding D
  let Dc := fun x => ∑ j : Fin 2,
    (fderiv ℝ f x (EuclideanSpace.single j 1) - fderiv ℝ f c (EuclideanSpace.single j 1)) ^ 2
  have hdiff (z : ℂ) :
      (fderiv ℝ g z 1 - fderiv ℝ g (e.symm c) 1) ^ 2 +
        (fderiv ℝ g z Complex.I - fderiv ℝ g (e.symm c) Complex.I) ^ 2 = Dc (e z) := by
    have h0 := hd 0 z
    have h1 := hd 1 z
    have hc0 := hd 0 (e.symm c)
    have hc1 := hd 1 (e.symm c)
    simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
      e.apply_symm_apply] at h0 h1 hc0 hc1
    dsimp only [Dc]
    rw [Fin.sum_univ_two, h0, h1, hc0, hc1]
  have hintdiff : (∫ z in Metric.ball (e.symm c) r,
      (fderiv ℝ g z 1 - fderiv ℝ g (e.symm c) 1) ^ 2 +
        (fderiv ℝ g z Complex.I - fderiv ℝ g (e.symm c) Complex.I) ^ 2) =
      ∫ x in Metric.ball c r, Dc x := by
    simp_rw [hdiff]
    exact (hmp r).integral_comp e.toMeasurableEquiv.measurableEmbedding Dc
  have hh := harmonic_integral_derivative_sub_center_sq_le_radius_ratio_pow_four
    hR hr hrR hg (p 0) (p 1) hgi
  rwa [hintdiff, hint R] at hh

end DifferentialGeometry.Analysis

end

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)


private theorem integral_mul_laplacian_eq_zero_of_weakly_harmonic
    {Ω : Set E} {u : E → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hEuler : ∀ φ : E → ℝ, DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0)
    {φ : E → ℝ} (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    (∫ x in Ω, u x * Laplacian.laplacian φ x) = 0 := by
  let D (j : Fin d) (x : E) := fderiv ℝ φ x (EuclideanSpace.single j 1)
  have hD (j : Fin d) : ContDiff ℝ ∞ (D j) :=
    (hφ.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hDc (j : Fin d) : HasCompactSupport (D j) := hφ.2.1.fderiv_apply ℝ _
  have hDs (j : Fin d) : tsupport (D j) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ _).trans hφ.2.2
  have hweak (j : Fin d) := hu.isWeakGrad j (D j) (hD j) (hDc j) (hDs j)
  have hleftI (j : Fin d) : IntegrableOn
      (fun x => u x * fderiv ℝ (D j) x (EuclideanSpace.single j 1)) Ω := by
    exact (hu.memLp.locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
      (((hD j).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hDc j).fderiv_apply ℝ _)
  have hrightI (j : Fin d) : IntegrableOn (fun x => hu.weakGrad x j * D j x) Ω := by
    have hi := (hu.weakGrad_component_memLp j).locallyIntegrable (by norm_num)
    exact hi.integrable_smul_right_of_hasCompactSupport (hD j).continuous (hDc j)
  have hEq : (∫ x in Ω, u x * Laplacian.laplacian φ x) =
      -∫ x in Ω, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x) := by
    simp_rw [laplacian_eq_sum_euclidean_fderiv (hφ.1.contDiffAt.of_le (by norm_cast)),
      Finset.mul_sum]
    rw [integral_finsetSum _ (fun j _ => hleftI j)]
    simp_rw [hweak]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun j _ => hrightI j)]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      DeGiorgi.smoothGradField, D, mul_comm]
  rw [hEq, hEuler φ hφ, neg_zero]

theorem harmonicOnNhd_of_contDiffOn_ae_eq_weakly_harmonic
    {Ω U : Set E} (hU : IsOpen U) (hUΩ : U ⊆ Ω) {u f : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Ω) (hf : ContDiffOn ℝ 2 f U)
    (hfu : f =ᵐ[volume.restrict U] u)
    (hEuler : ∀ φ : E → ℝ, DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) :
    HarmonicOnNhd f U := by
  have hΔcont : ContinuousOn (Laplacian.laplacian f) U := by
    intro x hx
    exact ((hf.contDiffAt (hU.mem_nhds hx)).continuousAt_laplacian).continuousWithinAt
  have hΔAE : ∀ᵐ x ∂volume, x ∈ U → Laplacian.laplacian f x = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hΔcont.locallyIntegrableOn hU.measurableSet)
    intro φ hφ hφc hφU
    have hφΩ : DeGiorgi.IsSmoothTestOn Ω φ := ⟨hφ, hφc, hφU.trans hUΩ⟩
    have hzero := integral_mul_laplacian_eq_zero_of_weakly_harmonic hu hEuler hφΩ
    have hΔsupp : tsupport (Laplacian.laplacian φ) ⊆ U := (tsupport_laplacian_subset φ).trans hφU
    rw [DifferentialGeometry.Analysis.integral_smul_laplacian_eq_integral_laplacian_smul
      (hφ.of_le (by norm_cast)) hφc (fun x hx => hf.contDiffAt (hU.mem_nhds (hφU hx)))]
    have hrestrict : (∫ x, Laplacian.laplacian φ x * f x) =
        ∫ x in U, Laplacian.laplacian φ x * f x := by
      apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hΔsupp h)), zero_mul]
    simp only [smul_eq_mul]
    rw [hrestrict]
    have heq := integral_congr_ae
      (hfu.mono fun x hx => congrArg (fun v => Laplacian.laplacian φ x * v) hx)
    rw [heq]
    have hset : (∫ x in U, Laplacian.laplacian φ x * u x) =
        ∫ x in Ω, u x * Laplacian.laplacian φ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      · apply integral_congr_ae
        exact Eventually.of_forall fun x => mul_comm _ _
      · intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hUΩ (hΔsupp h))), mul_zero]
      · intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hΔsupp h)), zero_mul]
    exact hset.trans hzero
  have hΔeq : EqOn (Laplacian.laplacian f) 0 U := volume.eqOn_open_of_ae_eq
    ((ae_restrict_iff' hU.measurableSet).mpr hΔAE) hU hΔcont continuousOn_const
  intro x hx
  refine ⟨hf.contDiffAt (hU.mem_nhds hx), ?_⟩
  filter_upwards [hU.mem_nhds hx] with y hy
  exact hΔeq hy

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem integral_weakGrad_sq_le_radius_ratio_sq_of_harmonic
    {u : E → ℝ} {c : E} {r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 4)
    (hu : DeGiorgi.MemW1pWitness 2 u (Metric.ball c R))
    (hEuler : ∀ φ : E → ℝ, DeGiorgi.IsSmoothTestOn (Metric.ball c R) φ →
      (∫ x in Metric.ball c R, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) :
    (∫ x in Metric.ball c r, ‖hu.weakGrad x‖ ^ 2) ≤
      64 * (r / R) ^ 2 * ∫ x in Metric.ball c R, ‖hu.weakGrad x‖ ^ 2 := by
  let S := Metric.ball c (3 * R / 4)
  have hS : IsOpen S := Metric.isOpen_ball
  have hSpos : 0 < 3 * R / 4 := by positivity
  have hSR : 3 * R / 4 < R := by linarith
  have hSc : IsCompact (closure S) := by
    rw [closure_ball c hSpos.ne']
    exact isCompact_closedBall _ _
  have hSsub : closure S ⊆ Metric.ball c R := by
    rw [closure_ball c hSpos.ne']
    exact Metric.closedBall_subset_ball hSR
  obtain ⟨f, hf, hueq⟩ := exists_contDiffOn_ae_eq_of_integral_inner_weakGrad_smoothGrad_eq_zero
    Metric.isOpen_ball hS hSc hSsub hu hEuler
  have hharm : HarmonicOnNhd f S := harmonicOnNhd_of_contDiffOn_ae_eq_weakly_harmonic
    hS (subset_closure.trans hSsub) hu (hf.of_le (by norm_cast)) hueq.symm hEuler
  have hhalfS : Metric.closedBall c (R / 2) ⊆ S := Metric.closedBall_subset_ball (by linarith)
  have hhalfR : Metric.ball c (R / 2) ⊆ Metric.ball c R := Metric.ball_subset_ball (by linarith)
  have hhalfS' : Metric.ball c (R / 2) ⊆ S := Metric.ball_subset_closedBall.trans hhalfS
  have hderEq (j : Fin 2) : (fun x => hu.weakGrad x j) =ᵐ[volume.restrict
      (Metric.ball c (R / 2))] (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) := by
    have hweakf := hasWeakPartialDeriv_of_contDiffOn Metric.isOpen_ball
      ((hf.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by norm_cast)).mono hhalfS') j
    have hweakU := DeGiorgi.HasWeakPartialDeriv.restrict Metric.isOpen_ball hhalfR (hu.isWeakGrad j)
    have hEq := ae_restrict_of_ae_restrict_of_subset hhalfS' hueq
    have hweakU' := hweakU.congr_ae hEq Filter.EventuallyEq.rfl
    have hc : ContinuousOn (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) S :=
      (hf.continuousOn_fderiv_of_isOpen hS (by norm_cast)).clm_apply continuousOn_const
    have hi : IntegrableOn (fun x => fderiv ℝ f x (EuclideanSpace.single j 1))
        (Metric.closedBall c (R / 2)) :=
      (hc.mono hhalfS).integrableOn_compact (isCompact_closedBall _ _)
    exact DeGiorgi.HasWeakPartialDeriv.ae_eq Metric.isOpen_ball hweakU' hweakf
      (((hu.weakGrad_component_memLp j).mono_measure
        (Measure.restrict_mono_set volume hhalfR)).locallyIntegrable (by norm_num))
      (hi.mono_set Metric.ball_subset_closedBall).locallyIntegrable
  let D := fun x => ∑ j : Fin 2, (fderiv ℝ f x (EuclideanSpace.single j 1)) ^ 2
  have hnormEq : (fun x => ‖hu.weakGrad x‖ ^ 2) =ᵐ[volume.restrict
      (Metric.ball c (R / 2))] D := by
    filter_upwards [ae_all_iff.mpr hderEq] with x hx
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun t : ℝ => t ^ 2) (hx j)
  have huInt : IntegrableOn (fun x => ‖hu.weakGrad x‖ ^ 2) (Metric.ball c R) :=
    hu.weakGrad_memLp.norm.integrable_sq
  have hDi : IntegrableOn D (Metric.ball c (R / 2)) :=
    (huInt.mono_set hhalfR).congr hnormEq
  have hdecay := DifferentialGeometry.Analysis.harmonic_integral_gradient_sq_le_radius_ratio_sq
    (half_pos hR) hr (by linarith : r ≤ R / 2 / 2) (hharm.mono hhalfS') hDi
  have hrhalf : Metric.ball c r ⊆ Metric.ball c (R / 2) := Metric.ball_subset_ball (by linarith)
  have heqr := integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hrhalf hnormEq)
  have heqhalf := integral_congr_ae hnormEq
  rw [← heqr, ← heqhalf] at hdecay
  have hmono : (∫ x in Metric.ball c (R / 2), ‖hu.weakGrad x‖ ^ 2) ≤
      ∫ x in Metric.ball c R, ‖hu.weakGrad x‖ ^ 2 :=
    setIntegral_mono_set huInt (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hhalfR)
  have ht := hdecay.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  have hc : 16 * (r / (R / 2)) ^ 2 = 64 * (r / R) ^ 2 := by ring
  rwa [hc] at ht

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem exists_integral_weakGrad_sub_sq_le_radius_ratio_pow_four_of_harmonic
    {u : E → ℝ} {c : E} {r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 8)
    (hu : DeGiorgi.MemW1pWitness 2 u (Metric.ball c R)) (p : E)
    (hEuler : ∀ φ : E → ℝ, DeGiorgi.IsSmoothTestOn (Metric.ball c R) φ →
      (∫ x in Metric.ball c R, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) :
    ∃ v : E, (∫ x in Metric.ball c r, ‖hu.weakGrad x - v‖ ^ 2) ≤
      4096 * (r / R) ^ 4 * ∫ x in Metric.ball c R, ‖hu.weakGrad x - p‖ ^ 2 := by
  let S := Metric.ball c (3 * R / 4)
  have hS : IsOpen S := Metric.isOpen_ball
  have hSpos : 0 < 3 * R / 4 := by positivity
  have hSR : 3 * R / 4 < R := by linarith
  have hSc : IsCompact (closure S) := by
    rw [closure_ball c hSpos.ne']
    exact isCompact_closedBall _ _
  have hSsub : closure S ⊆ Metric.ball c R := by
    rw [closure_ball c hSpos.ne']
    exact Metric.closedBall_subset_ball hSR
  obtain ⟨f, hf, hueq⟩ := exists_contDiffOn_ae_eq_of_integral_inner_weakGrad_smoothGrad_eq_zero
    Metric.isOpen_ball hS hSc hSsub hu hEuler
  have hharm : HarmonicOnNhd f S := harmonicOnNhd_of_contDiffOn_ae_eq_weakly_harmonic
    hS (subset_closure.trans hSsub) hu (hf.of_le (by norm_cast)) hueq.symm hEuler
  have hhalfS : Metric.closedBall c (R / 2) ⊆ S := Metric.closedBall_subset_ball (by linarith)
  have hhalfR : Metric.ball c (R / 2) ⊆ Metric.ball c R := Metric.ball_subset_ball (by linarith)
  have hhalfS' : Metric.ball c (R / 2) ⊆ S := Metric.ball_subset_closedBall.trans hhalfS
  have hderEq (j : Fin 2) : (fun x => hu.weakGrad x j) =ᵐ[volume.restrict
      (Metric.ball c (R / 2))] (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) := by
    have hweakf := hasWeakPartialDeriv_of_contDiffOn Metric.isOpen_ball
      ((hf.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by norm_cast)).mono hhalfS') j
    have hweakU := DeGiorgi.HasWeakPartialDeriv.restrict Metric.isOpen_ball hhalfR (hu.isWeakGrad j)
    have hEq := ae_restrict_of_ae_restrict_of_subset hhalfS' hueq
    have hweakU' := hweakU.congr_ae hEq Filter.EventuallyEq.rfl
    have hc : ContinuousOn (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) S :=
      (hf.continuousOn_fderiv_of_isOpen hS (by norm_cast)).clm_apply continuousOn_const
    have hi : IntegrableOn (fun x => fderiv ℝ f x (EuclideanSpace.single j 1))
        (Metric.closedBall c (R / 2)) :=
      (hc.mono hhalfS).integrableOn_compact (isCompact_closedBall _ _)
    exact DeGiorgi.HasWeakPartialDeriv.ae_eq Metric.isOpen_ball hweakU' hweakf
      (((hu.weakGrad_component_memLp j).mono_measure
        (Measure.restrict_mono_set volume hhalfR)).locallyIntegrable (by norm_num))
      (hi.mono_set Metric.ball_subset_closedBall).locallyIntegrable
  let D := fun x => ∑ j : Fin 2, (fderiv ℝ f x (EuclideanSpace.single j 1) - p j) ^ 2
  have hnormEq : (fun x => ‖hu.weakGrad x - p‖ ^ 2) =ᵐ[volume.restrict
      (Metric.ball c (R / 2))] D := by
    filter_upwards [ae_all_iff.mpr hderEq] with x hx
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j hj
    change (hu.weakGrad x j - p j) ^ 2 = _
    rw [hx j]
  let : IsFiniteMeasure (volume.restrict (Metric.ball c R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have huInt : IntegrableOn (fun x => ‖hu.weakGrad x - p‖ ^ 2) (Metric.ball c R) :=
    (hu.weakGrad_memLp.sub (memLp_const p)).norm.integrable_sq
  have hDi : IntegrableOn D (Metric.ball c (R / 2)) :=
    (huInt.mono_set hhalfR).congr hnormEq
  have hdecay :=
    DifferentialGeometry.Analysis.harmonic_integral_gradient_sub_center_sq_le_radius_ratio_pow_four
      (half_pos hR) hr (by linarith : r ≤ R / 2 / 4) (hharm.mono hhalfS') p hDi
  let v : E := WithLp.toLp 2 (fun j => fderiv ℝ f c (EuclideanSpace.single j 1))
  have hrhalf : Metric.ball c r ⊆ Metric.ball c (R / 2) := Metric.ball_subset_ball (by linarith)
  have hdiffEq : (fun x => ‖hu.weakGrad x - v‖ ^ 2) =ᵐ[volume.restrict (Metric.ball c r)]
      (fun x => ∑ j : Fin 2,
        (fderiv ℝ f x (EuclideanSpace.single j 1) -
          fderiv ℝ f c (EuclideanSpace.single j 1)) ^ 2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hrhalf (ae_all_iff.mpr hderEq)]
      with x hx
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j hj
    change (hu.weakGrad x j - fderiv ℝ f c (EuclideanSpace.single j 1)) ^ 2 = _
    rw [hx j]
  have heqr := integral_congr_ae hdiffEq
  have heqhalf := integral_congr_ae hnormEq
  rw [← heqr, ← heqhalf] at hdecay
  have hmono : (∫ x in Metric.ball c (R / 2), ‖hu.weakGrad x - p‖ ^ 2) ≤
      ∫ x in Metric.ball c R, ‖hu.weakGrad x - p‖ ^ 2 :=
    setIntegral_mono_set huInt (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hhalfR)
  have ht := hdecay.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  have hc : 256 * (r / (R / 2)) ^ 4 = 4096 * (r / R) ^ 4 := by ring
  rw [hc] at ht
  exact ⟨v, ht⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/Harmonic/Decay.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/QuadraticComparison.lean ======
section


noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure X}

theorem integral_quadratic_difference_le_of_coefficient_comparison
    {J : Type*} [Fintype J]
    (A₀ : F →L[ℝ] F →L[ℝ] ℝ) (hsym : ∀ v w, A₀ v w = A₀ w v)
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hcoerce : ∀ v, lam * ‖v‖ ^ 2 ≤ A₀ v v)
    (A B : X → F →L[ℝ] F →L[ℝ] ℝ)
    (hA : ∀ v w, AEStronglyMeasurable (fun x => A x v w) μ)
    (hB : ∀ v w, AEStronglyMeasurable (fun x => B x v w) μ)
    (hAdiff : ∀ᵐ x ∂μ, ‖A x - A₀‖ ≤ ε)
    (hBdiff : ∀ᵐ x ∂μ, ‖B x - A₀‖ ≤ ε)
    (G H : J → X → F) (hG : ∀ j, MemLp (G j) 2 μ) (hH : ∀ j, MemLp (H j) 2 μ)
    (horth : (∫ x, ∑ j : J, A₀ (H j x) (G j x - H j x) ∂μ) = 0)
    (hmin : (∑ j : J, ∫ x, A x (G j x) (G j x) ∂μ) ≤
      ∑ j : J, ∫ x, B x (H j x) (H j x) ∂μ)
    (henergy : (∑ j : J, ∫ x, ‖H j x‖ ^ 2 ∂μ) ≤ ∑ j : J, ∫ x, ‖G j x‖ ^ 2 ∂μ) :
    (∑ j : J, ∫ x, ‖G j x - H j x‖ ^ 2 ∂μ) ≤
      (2 * ε / lam) * ∑ j : J, ∫ x, ‖G j x‖ ^ 2 ∂μ := by
  let N (P : J → X → F) := ∑ j : J, ∫ x, ‖P j x‖ ^ 2 ∂μ
  let Q (C : X → F →L[ℝ] F →L[ℝ] ℝ) (P : J → X → F) :=
    ∑ j : J, ∫ x, C x (P j x) (P j x) ∂μ
  have hA₀ (P R : X → F) (hP : MemLp P 2 μ) (hR : MemLp R 2 μ) :
      Integrable (fun x => A₀ (P x) (R x)) μ :=
    integrable_bilinear_of_apply_aestronglyMeasurable (fun _ => A₀)
      (fun _ _ => aestronglyMeasurable_const) (Eventually.of_forall fun _ => le_rfl) hP hR
  have hD (C : X → F →L[ℝ] F →L[ℝ] ℝ)
      (hCm : ∀ v w, AEStronglyMeasurable (fun x => C x v w) μ)
      (hCd : ∀ᵐ x ∂μ, ‖C x - A₀‖ ≤ ε)
      (P : J → X → F) (hP : ∀ j, MemLp (P j) 2 μ) :
      |Q C P - Q (fun _ => A₀) P| ≤ ε * N P := by
    have hCi (j : J) : Integrable (fun x => (C x - A₀) (P j x) (P j x)) μ :=
      integrable_bilinear_of_apply_aestronglyMeasurable (fun x => C x - A₀)
        (fun v w => by simpa only [sub_apply, Pi.sub_def] using
          (hCm v w).sub aestronglyMeasurable_const) hCd (hP j) (hP j)
    have hCbound : ∀ᵐ x ∂μ, ‖C x‖ ≤ ε + ‖A₀‖ := by
      filter_upwards [hCd] with x hx
      calc
        ‖C x‖ = ‖C x - A₀ + A₀‖ := by congr 1; abel
        _ ≤ ‖C x - A₀‖ + ‖A₀‖ := norm_add_le (C x - A₀) A₀
        _ ≤ ε + ‖A₀‖ := add_le_add_left hx _
    have hCPi (j : J) : Integrable (fun x => C x (P j x) (P j x)) μ :=
      integrable_bilinear_of_apply_aestronglyMeasurable C hCm hCbound (hP j) (hP j)
    have hEq : Q C P - Q (fun _ => A₀) P =
        ∑ j : J, ∫ x, (C x - A₀) (P j x) (P j x) ∂μ := by
      dsimp only [Q]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← integral_sub (hCPi j) (hA₀ (P j) (P j) (hP j) (hP j))]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp only [sub_apply]
    rw [hEq]
    calc
      |∑ j : J, ∫ x, (C x - A₀) (P j x) (P j x) ∂μ| ≤
          ∑ j : J, |∫ x, (C x - A₀) (P j x) (P j x) ∂μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : J, ε * ∫ x, ‖P j x‖ ^ 2 ∂μ := by
        apply Finset.sum_le_sum
        intro j hj
        simpa only [Real.norm_eq_abs] using norm_integral_quadratic_le_integral_norm_sq
          (fun x => C x - A₀)
          (fun v w => by simpa only [sub_apply, Pi.sub_def] using
            (hCm v w).sub aestronglyMeasurable_const) hCd (hP j)
      _ = ε * N P := (Finset.mul_sum ..).symm
  have hDG := hD A hA hAdiff G hG
  have hDH := hD B hB hBdiff H hH
  let D := fun j x => G j x - H j x
  have hDi (j : J) : MemLp (D j) 2 μ := (hG j).sub (hH j)
  have hpair (v w : F) : A₀ (v - w) (v - w) = A₀ v v - A₀ w w - 2 * A₀ w (v - w) := by
    simp only [map_sub, sub_apply]
    rw [hsym v w]
    ring
  have horthSum : (∑ j : J, ∫ x, A₀ (H j x) (D j x) ∂μ) = 0 := by
    rw [← integral_finsetSum _ (fun j _ => hA₀ (H j) (D j) (hH j) (hDi j))]
    exact horth
  have hgap : Q (fun _ => A₀) D = Q (fun _ => A₀) G - Q (fun _ => A₀) H := by
    have heq (j : J) : (∫ x, A₀ (D j x) (D j x) ∂μ) =
        (∫ x, A₀ (G j x) (G j x) ∂μ) - (∫ x, A₀ (H j x) (H j x) ∂μ) -
          2 * ∫ x, A₀ (H j x) (D j x) ∂μ := by
      have hp : (fun x => A₀ (D j x) (D j x)) =
          fun x => (A₀ (G j x) (G j x) - A₀ (H j x) (H j x)) -
            2 * A₀ (H j x) (D j x) := funext fun x => hpair (G j x) (H j x)
      rw [hp]
      have hiDiff : Integrable (fun x => A₀ (G j x) (G j x) - A₀ (H j x) (H j x)) μ :=
        (hA₀ (G j) (G j) (hG j) (hG j)).sub (hA₀ (H j) (H j) (hH j) (hH j))
      have hiCross : Integrable (fun x => 2 * A₀ (H j x) (D j x)) μ :=
        (hA₀ (H j) (D j) (hH j) (hDi j)).const_mul 2
      rw [integral_sub hiDiff hiCross,
        integral_sub (hA₀ (G j) (G j) (hG j) (hG j))
          (hA₀ (H j) (H j) (hH j) (hH j)), integral_const_mul]
    dsimp only [Q]
    simp_rw [heq]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      horthSum, mul_zero, sub_zero]
  have hcoerceI : lam * N D ≤ Q (fun _ => A₀) D := by
    dsimp only [N, Q]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [← integral_const_mul]
    exact integral_mono_ae ((hDi j).norm.integrable_sq.const_mul lam)
      (hA₀ (D j) (D j) (hDi j) (hDi j)) (Eventually.of_forall fun x => hcoerce (D j x))
  have hbound : lam * N D ≤ 2 * ε * N G := by
    rw [hgap] at hcoerceI
    have hleft := (abs_le.mp hDG).1
    have hright := (abs_le.mp hDH).2
    have hEn : ε * N H ≤ ε * N G := mul_le_mul_of_nonneg_left henergy hε
    change Q A G ≤ Q B H at hmin
    linarith
  have hres := (le_div_iff₀ hlam).mpr (show N D * lam ≤ 2 * ε * N G by nlinarith)
  simpa only [div_mul_eq_mul_div] using hres

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/QuadraticComparison.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/Harmonic/Comparison.lean ======
section


noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ ι

omit [NeZero d] in
private theorem bilinear_apply_eq_sum [DecidableEq ι]
    (A : F →L[ℝ] F →L[ℝ] ℝ) (v w : F) :
    A v w = ∑ i : ι, ∑ k : ι,
      A (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) * v i * w k := by
  classical
  have hv : (∑ i : ι, v i • EuclideanSpace.single i 1) = v := by
    ext i
    simp [EuclideanSpace.single, Pi.single_apply]
  have hw : (∑ i : ι, w i • EuclideanSpace.single i 1) = w := by
    ext i
    simp [EuclideanSpace.single, Pi.single_apply]
  have hleft : A v w = ∑ i : ι, v i * A (EuclideanSpace.single i 1) w := by
    conv_lhs => rw [← hv]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  rw [hleft]
  apply Finset.sum_congr rfl
  intro i hi
  have hright : A (EuclideanSpace.single i 1) w =
      ∑ k : ι, w k * A (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) := by
    conv_lhs => rw [← hw]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hright, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

omit [NeZero d] in
private theorem sum_bilinear_columns_eq_sum_inner [DecidableEq ι]
    (A : F →L[ℝ] F →L[ℝ] ℝ) (G H : ι → E) :
    (∑ j : Fin d, A (WithLp.toLp 2 (fun i => G i j)) (WithLp.toLp 2 (fun i => H i j))) =
      ∑ i : ι, ∑ k : ι, A (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) *
        inner ℝ (G i) (H k) := by
  have hexp (j : Fin d) := bilinear_apply_eq_sum A
    (WithLp.toLp 2 (fun i => G i j)) (WithLp.toLp 2 (fun i => H i j))
  simp only [hexp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [RCLike.inner_apply, conj_trivial]
  ring

omit [Fintype ι] in
theorem integral_bilinear_weakGrad_eq_zero_of_harmonic [Finite ι]
    {Ω : Set E} (hΩ : IsOpen Ω) {h v : E → F}
    (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) Ω)
    (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω)
    (hv0 : ∀ i, DeGiorgi.MemW01p 2 (fun x => v x i) Ω)
    (heuler : ∀ i (φ : E → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0)
    (A : F →L[ℝ] F →L[ℝ] ℝ) :
    (∫ x in Ω, ∑ j : Fin d,
      A (WithLp.toLp 2 (fun i => (hh i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  have hsol (i : ι) : DeGiorgi.IsHomogeneousWeakSolution (DeGiorgi.EllipticCoeff.identity d Ω)
      (fun x => h x i) := by
    refine ⟨(hh i).memW1p, ?_⟩
    apply DeGiorgi.bilinFormOfCoeff_eq_of_isSmoothTestOn hΩ
      (DeGiorgi.EllipticCoeff.identity d Ω) (fun _ => 0)
      (by intros; simp) (by intros; simp) 0 (by intros; simp) (hh i)
    intro φ hφ
    simpa only [DeGiorgi.bilinFormOfCoeff_identity, DeGiorgi.smoothTestWitness] using heuler i φ hφ
  have horth (i k : ι) : (∫ x in Ω, inner ℝ ((hh i).weakGrad x) ((hv k).weakGrad x)) = 0 := by
    simpa only [DeGiorgi.bilinFormOfCoeff_identity] using
      (hsol i).2 (hh i) (fun x => v x k) (hv0 k) (hv k)
  have hi (i k : ι) : IntegrableOn
      (fun x => A (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) *
        inner ℝ ((hh i).weakGrad x) ((hv k).weakGrad x)) Ω :=
    by
      have hinner : Integrable
          (fun x => inner ℝ ((hh i).weakGrad x) ((hv k).weakGrad x)) (volume.restrict Ω) := by
        have hi := DeGiorgi.integrable_bilinFormIntegrandOfCoeff
          (DeGiorgi.EllipticCoeff.identity d Ω) (hh i) (hv k)
        change Integrable (fun x => inner ℝ
          (DeGiorgi.matMulE 1 ((hh i).weakGrad x)) ((hv k).weakGrad x))
          (volume.restrict Ω) at hi
        simpa only [DeGiorgi.matMulE_one] using hi
      exact hinner.const_mul _
  simp_rw [sum_bilinear_columns_eq_sum_inner]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hi i k))]
  have heq (i : ι) : (∫ x in Ω, ∑ k : ι,
      A (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) *
        inner ℝ ((hh i).weakGrad x) ((hv k).weakGrad x)) = 0 := by
    rw [integral_finsetSum _ (fun k _ => hi i k)]
    simp_rw [integral_const_mul, horth, mul_zero]
    exact Finset.sum_const_zero
  simp only [heq, Finset.sum_const_zero]

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ ι

theorem sum_integral_weakGrad_norm_sq_eq_sum_columns
    {Ω : Set E} {u : E → F} (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω) :
    (∑ i : ι, ∫ x in Ω, ‖(hu i).weakGrad x‖ ^ 2) =
      ∑ j : Fin d, ∫ x in Ω,
        ‖(WithLp.toLp 2 (fun i => (hu i).weakGrad x j) : F)‖ ^ 2 := by
  have hrow (i : ι) : IntegrableOn (fun x => ‖(hu i).weakGrad x‖ ^ 2) Ω :=
    (hu i).weakGrad_memLp.norm.integrable_sq
  have hcol (j : Fin d) : MemLp (fun x => (WithLp.toLp 2
      (fun i => (hu i).weakGrad x j) : F)) 2 (volume.restrict Ω) :=
    MemLp.of_eval_piLp fun i => (hu i).weakGrad_component_memLp j
  rw [← integral_finsetSum _ (fun i _ => hrow i),
    ← integral_finsetSum _ (fun j _ => (hcol j).norm.integrable_sq)]
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_comm

theorem integral_weakGrad_difference_sq_le_of_harmonic_comparison
    [NeZero d] {Ω : Set E} (hΩ : IsOpen Ω) {z h : E → F}
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) Ω)
    (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) Ω)
    (htrace : ∀ i, DeGiorgi.MemW01p 2 (fun x => h x i - z x i) Ω)
    (heuler : ∀ i (φ : E → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0)
    (A₀ : F →L[ℝ] F →L[ℝ] ℝ) (hsym : ∀ v w, A₀ v w = A₀ w v)
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hcoerce : ∀ v, lam * ‖v‖ ^ 2 ≤ A₀ v v)
    (B : F → F →L[ℝ] F →L[ℝ] ℝ)
    (hBz : ∀ v w, AEStronglyMeasurable (fun x => B (z x) v w) (volume.restrict Ω))
    (hBh : ∀ v w, AEStronglyMeasurable (fun x => B (h x) v w) (volume.restrict Ω))
    (hzclose : ∀ᵐ x ∂volume.restrict Ω, ‖B (z x) - A₀‖ ≤ ε)
    (hhclose : ∀ᵐ x ∂volume.restrict Ω, ‖B (h x) - A₀‖ ≤ ε)
    (hmin : (∑ j : Fin d, ∫ x in Ω, B (z x)
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤
      ∑ j : Fin d, ∫ x in Ω, B (h x)
        (WithLp.toLp 2 (fun i => (hh i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hh i).weakGrad x j)))
:
    (∑ i : ι, ∫ x in Ω, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤
      (2 * ε / lam) * ∑ i : ι, ∫ x in Ω, ‖(hz i).weakGrad x‖ ^ 2 := by
  let diff := fun x => z x - h x
  let hd (i : ι) : DeGiorgi.MemW1pWitness 2 (fun x => diff x i) Ω :=
    ((hz i).add ((hh i).smul (-1))).congr (Eventually.of_forall fun x => by
      change z x i + -1 * h x i = z x i - h x i
      ring)
  have hd0 (i : ι) : DeGiorgi.MemW01p 2 (fun x => diff x i) Ω := by
    have ht := (htrace i).smul (-1)
    have heq : (fun x => -1 * (h x i - z x i)) = (fun x => diff x i) := by
      funext x
      change -1 * (h x i - z x i) = z x i - h x i
      ring
    rwa [← heq]
  have henergy : (∑ i : ι, ∫ x in Ω, ‖(hh i).weakGrad x‖ ^ 2) ≤
      ∑ i : ι, ∫ x in Ω, ‖(hz i).weakGrad x‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    have hsol : DeGiorgi.IsHomogeneousWeakSolution (DeGiorgi.EllipticCoeff.identity d Ω)
        (fun x => h x i) := by
      refine ⟨(hh i).memW1p, ?_⟩
      apply DeGiorgi.bilinFormOfCoeff_eq_of_isSmoothTestOn hΩ
        (DeGiorgi.EllipticCoeff.identity d Ω) (fun _ => 0)
        (by intros; simp) (by intros; simp) 0 (by intros; simp) (hh i)
      intro φ hφ
      simpa only [DeGiorgi.bilinFormOfCoeff_identity, DeGiorgi.smoothTestWitness] using
        heuler i φ hφ
    have horthi : (∫ x in Ω, inner ℝ ((hh i).weakGrad x) ((hd i).weakGrad x)) = 0 := by
      simpa only [DeGiorgi.bilinFormOfCoeff_identity] using
        hsol.2 (hh i) (fun x => diff x i) (hd0 i) (hd i)
    have hLp : inner ℝ (DeGiorgi.gradLpOfWitness (hh i)) (DeGiorgi.gradLpOfWitness (hd i)) = 0 := by
      change (∫ x in Ω, inner ℝ (DeGiorgi.gradLpOfWitness (hh i) x)
        (DeGiorgi.gradLpOfWitness (hd i) x)) = 0
      apply (integral_congr_ae ?_).trans horthi
      filter_upwards [(hh i).weakGrad_memLp.coeFn_toLp, (hd i).weakGrad_memLp.coeFn_toLp]
        with x hx hy
      change inner ℝ ((hh i).weakGrad_memLp.toLp _ x) ((hd i).weakGrad_memLp.toLp _ x) = _
      rw [hx, hy]
    have hLp' :
        inner ℝ (DeGiorgi.gradLpOfWitness (hd i)) (DeGiorgi.gradLpOfWitness (hh i)) = 0 := by
      rw [real_inner_comm]
      exact hLp
    have hEq : DeGiorgi.gradLpOfWitness (hz i) =
        DeGiorgi.gradLpOfWitness (hd i) + DeGiorgi.gradLpOfWitness (hh i) :=
      gradLpOfWitness_eq_add_of_sub hΩ (hz i) (hh i) (hd i)
    rw [← norm_gradLpOfWitness_sq_eq_integral (hh i),
      ← norm_gradLpOfWitness_sq_eq_integral (hz i),
      hEq, norm_add_sq_real, hLp']
    nlinarith [sq_nonneg ‖DeGiorgi.gradLpOfWitness (hd i)‖]
  let G (j : Fin d) (x : E) : F := WithLp.toLp 2 (fun i => (hz i).weakGrad x j)
  let H (j : Fin d) (x : E) : F := WithLp.toLp 2 (fun i => (hh i).weakGrad x j)
  have hG (j : Fin d) : MemLp (G j) 2 (volume.restrict Ω) :=
    MemLp.of_eval_piLp fun i => (hz i).weakGrad_component_memLp j
  have hH (j : Fin d) : MemLp (H j) 2 (volume.restrict Ω) :=
    MemLp.of_eval_piLp fun i => (hh i).weakGrad_component_memLp j
  have hD (x : E) (j : Fin d) : (WithLp.toLp 2 (fun i => (hd i).weakGrad x j) : F) =
      G j x - H j x := by
    ext i
    change (hz i).weakGrad x j + -1 * (hh i).weakGrad x j =
      (hz i).weakGrad x j - (hh i).weakGrad x j
    ring
  have horth : (∫ x in Ω, ∑ j : Fin d, A₀ (H j x) (G j x - H j x)) = 0 := by
    have ho := integral_bilinear_weakGrad_eq_zero_of_harmonic hΩ hh hd hd0 heuler A₀
    simpa only [hD] using ho
  have henergy' : (∑ j : Fin d, ∫ x in Ω, ‖H j x‖ ^ 2) ≤
      ∑ j : Fin d, ∫ x in Ω, ‖G j x‖ ^ 2 := by
    rw [← sum_integral_weakGrad_norm_sq_eq_sum_columns hh,
      ← sum_integral_weakGrad_norm_sq_eq_sum_columns hz]
    exact henergy
  have hc :=
    DifferentialGeometry.Analysis.integral_quadratic_difference_le_of_coefficient_comparison
    A₀ hsym hlam hε hcoerce (fun x => B (z x)) (fun x => B (h x))
    hBz hBh hzclose hhclose G H hG hH horth hmin henergy'
  have hdiff : (∑ i : ι, ∫ x in Ω, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) =
      ∑ j : Fin d, ∫ x in Ω, ‖G j x - H j x‖ ^ 2 := by
    have heq (i : ι) (x : E) : (hd i).weakGrad x = (hz i).weakGrad x - (hh i).weakGrad x := by
      change (hz i).weakGrad x + -1 • (hh i).weakGrad x = _
      simp only [neg_one_smul, sub_eq_add_neg]
    have hs := sum_integral_weakGrad_norm_sq_eq_sum_columns hd
    simp_rw [hD] at hs
    simpa only [heq] using hs
  rw [hdiff, sum_integral_weakGrad_norm_sq_eq_sum_columns hz]
  exact hc

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem integral_weakGrad_sq_le_of_harmonic_comparison_error
    {z h : V → F} {b : V} {r R δ : ℝ}
    (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 4)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (Metric.ball b R))
    (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) (Metric.ball b R))
    (hEuler : ∀ i (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (Metric.ball b R) φ →
      (∫ x in Metric.ball b R, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0)
    (herror : (∑ i : ι, ∫ x in Metric.ball b R, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤
      δ * ∑ i : ι, ∫ x in Metric.ball b R, ‖(hz i).weakGrad x‖ ^ 2)
:
    (∑ i : ι, ∫ x in Metric.ball b r, ‖(hz i).weakGrad x‖ ^ 2) ≤
      (256 * (1 + δ) * (r / R) ^ 2 + 2 * δ) *
        ∑ i : ι, ∫ x in Metric.ball b R, ‖(hz i).weakGrad x‖ ^ 2 := by
  let Ei (i : ι) (a : ℝ) := ∫ x in Metric.ball b a, ‖(hz i).weakGrad x‖ ^ 2
  let Hi (i : ι) (a : ℝ) := ∫ x in Metric.ball b a, ‖(hh i).weakGrad x‖ ^ 2
  let Di (i : ι) (a : ℝ) := ∫ x in Metric.ball b a, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2
  have hsub : Metric.ball b r ⊆ Metric.ball b R := Metric.ball_subset_ball (by linarith)
  have hzi (i : ι) : IntegrableOn (fun x => ‖(hz i).weakGrad x‖ ^ 2) (Metric.ball b R) :=
    (hz i).weakGrad_memLp.norm.integrable_sq
  have hhi (i : ι) : IntegrableOn (fun x => ‖(hh i).weakGrad x‖ ^ 2) (Metric.ball b R) :=
    (hh i).weakGrad_memLp.norm.integrable_sq
  have hdi (i : ι) : IntegrableOn (fun x => ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2)
      (Metric.ball b R) := ((hz i).weakGrad_memLp.sub (hh i).weakGrad_memLp).norm.integrable_sq
  have hpoint (v w : V) : ‖v‖ ^ 2 ≤ 2 * ‖v - w‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    have hnorm : ‖v‖ ≤ ‖v - w‖ + ‖w‖ := by simpa only [sub_add_cancel] using norm_add_le (v - w) w
    nlinarith [sq_nonneg (‖v - w‖ - ‖w‖), norm_nonneg v, norm_nonneg (v - w), norm_nonneg w]
  have hsplit (i : ι) : Ei i r ≤ 2 * Di i r + 2 * Hi i r := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hdi i).mono_set hsub |>.const_mul 2) ((hhi i).mono_set hsub |>.const_mul 2)]
    exact integral_mono_ae ((hzi i).mono_set hsub)
      (((hdi i).mono_set hsub |>.const_mul 2).add ((hhi i).mono_set hsub |>.const_mul 2))
      (Eventually.of_forall fun x => hpoint _ _)
  have hreverse (i : ι) : Hi i R ≤ 2 * Di i R + 2 * Ei i R := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hdi i).const_mul 2) ((hzi i).const_mul 2)]
    apply integral_mono_ae (hhi i) (((hdi i).const_mul 2).add ((hzi i).const_mul 2))
    filter_upwards with x
    have hp := hpoint ((hh i).weakGrad x) ((hz i).weakGrad x)
    rwa [norm_sub_rev ((hh i).weakGrad x)] at hp
  have hD (i : ι) : Di i r ≤ Di i R := setIntegral_mono_set (hdi i)
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hsub)
  have hH (i : ι) : Hi i r ≤ 64 * (r / R) ^ 2 * Hi i R :=
    integral_weakGrad_sq_le_radius_ratio_sq_of_harmonic hR hr hrR (hh i) (hEuler i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    (hsplit i).trans (add_le_add (mul_le_mul_of_nonneg_left (hD i) (by norm_num))
      (mul_le_mul_of_nonneg_left (hH i) (by norm_num))))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hreverseSum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hreverse i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hreverseSum
  change (∑ i, Di i R) ≤ δ * ∑ i, Ei i R at herror
  have henergy : (∑ i, Hi i R) ≤ 2 * (1 + δ) * ∑ i, Ei i R := by linarith
  have h1 := mul_le_mul_of_nonneg_left herror (by norm_num : (0 : ℝ) ≤ 2)
  have h2 := mul_le_mul_of_nonneg_left henergy (by positivity : 0 ≤ 128 * (r / R) ^ 2)
  change (∑ i, Ei i r) ≤ _
  nlinarith

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem integral_weakGrad_difference_sq_le_of_holder_harmonic_comparison
    {z h : V → F} {b : V} {R α Lz lam : ℝ} (hR : 0 < R) (hα : 0 ≤ α) (hLz : 0 ≤ Lz)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (Metric.ball b R))
    (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) (Metric.ball b R))
    (htrace : ∀ i, DeGiorgi.MemW01p 2 (fun x => h x i - z x i) (Metric.ball b R))
    (hEuler : ∀ i (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (Metric.ball b R) φ →
      (∫ x in Metric.ball b R, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0)
    (B : F → F →L[ℝ] F →L[ℝ] ℝ) {K : Set F} (hK : IsCompact K)
    (hzK : ∀ᵐ x ∂volume.restrict (Metric.ball b R), z x ∈ K)
    (hhK : ∀ᵐ x ∂volume.restrict (Metric.ball b R), h x ∈ K) (hzb : z b ∈ K)
    {L : ℝ≥0} (hBLip : LipschitzOnWith L B K)
    (hsym : ∀ v w, B (z b) v w = B (z b) w v) (hlam : 0 < lam)
    (hcoerce : ∀ v, lam * ‖v‖ ^ 2 ≤ B (z b) v v)
    (hzHolder : ∀ x ∈ Metric.ball b R, ‖z x - z b‖ ≤ Lz * ‖x - b‖ ^ α)
    (hmin : (∑ j : Fin 2, ∫ x in Metric.ball b R, B (z x)
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤
      ∑ j : Fin 2, ∫ x in Metric.ball b R, B (h x)
        (WithLp.toLp 2 (fun i => (hh i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hh i).weakGrad x j))) :
    (∑ i : ι, ∫ x in Metric.ball b R, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤
      (2 * (L : ℝ) * (Fintype.card ι + 1) * Lz / lam) * R ^ α *
        ∑ i : ι, ∫ x in Metric.ball b R, ‖(hz i).weakGrad x‖ ^ 2 := by
  have hzBound : ∀ᵐ x ∂volume.restrict (Metric.ball b R), ‖z x - z b‖ ≤ Lz * R ^ α := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    apply (hzHolder x hx).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      (by simpa only [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hx).le) hα) hLz
  have hhBound := ae_norm_sub_le_of_weakly_harmonic_of_memW01p_sub
    (by norm_num : 2 ≤ 2) Metric.isOpen_ball Metric.isBounded_ball hz hh htrace hEuler (z b) hzBound
  let ε := (L : ℝ) * (Fintype.card ι + 1) * Lz * R ^ α
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hzClose : ∀ᵐ x ∂volume.restrict (Metric.ball b R), ‖B (z x) - B (z b)‖ ≤ ε := by
    filter_upwards [hzK, hzBound] with x hxK hxB
    have hh := (hBLip.norm_sub_le hxK hzb).trans (mul_le_mul_of_nonneg_left hxB L.coe_nonneg)
    have he : (L : ℝ) * (Lz * R ^ α) ≤ ε := by
      dsimp only [ε]
      have hN := Nat.cast_nonneg (α := ℝ) (Fintype.card ι)
      have ht : 0 ≤ (L : ℝ) * Lz * R ^ α := by positivity
      nlinarith
    exact hh.trans he
  have hhClose : ∀ᵐ x ∂volume.restrict (Metric.ball b R), ‖B (h x) - B (z b)‖ ≤ ε := by
    filter_upwards [hhK, hhBound] with x hxK hxB
    have hh := (hBLip.norm_sub_le hxK hzb).trans (mul_le_mul_of_nonneg_left hxB L.coe_nonneg)
    have he : (L : ℝ) * (Fintype.card ι * (Lz * R ^ α)) ≤ ε := by
      dsimp only [ε]
      have ht : 0 ≤ (L : ℝ) * Lz * R ^ α := by positivity
      nlinarith
    exact hh.trans he
  classical
  have hBm : Measurable (K.piecewise B 0) :=
    hBLip.continuousOn.measurable_piecewise continuous_zero.continuousOn hK.measurableSet
  have hm (f : V → F) (hf : MemLp f 2 (volume.restrict (Metric.ball b R)))
      (hfK : ∀ᵐ x ∂volume.restrict (Metric.ball b R), f x ∈ K) :
      AEStronglyMeasurable (fun x => B (f x)) (volume.restrict (Metric.ball b R)) :=
    (hBm.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable.congr
      (hfK.mono fun x hx => Set.piecewise_eq_of_mem K B 0 hx)
  have hBz := hm z (MemLp.of_eval_piLp fun i => (hz i).memLp) hzK
  have hBh := hm h (MemLp.of_eval_piLp fun i => (hh i).memLp) hhK
  have herr := integral_weakGrad_difference_sq_le_of_harmonic_comparison Metric.isOpen_ball hz hh
    htrace hEuler (B (z b)) hsym hlam hε hcoerce B
    (fun v w => (hBz.apply_continuousLinearMap v).apply_continuousLinearMap w)
    (fun v w => (hBh.apply_continuousLinearMap v).apply_continuousLinearMap w) hzClose hhClose hmin
  have heq : 2 * ε / lam = (2 * (L : ℝ) * (Fintype.card ι + 1) * Lz / lam) * R ^ α := by
    dsimp only [ε]
    ring
  rw [heq] at herr
  exact herr

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem integral_weakGrad_sub_average_sq_le_of_harmonic_comparison
    {z h : V → F} {b : V} {r R : ℝ}
    (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 8)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (Metric.ball b R))
    (hh : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => h x i) (Metric.ball b R))
    (hEuler : ∀ i (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (Metric.ball b R) φ →
      (∫ x in Metric.ball b R, inner ℝ ((hh i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) :
    (∑ i : ι, ∫ x in Metric.ball b r,
      ‖(hz i).weakGrad x - ⨍ y in Metric.ball b r, (hz i).weakGrad y‖ ^ 2) ≤
      16384 * (r / R) ^ 4 *
        (∑ i : ι, ∫ x in Metric.ball b R,
          ‖(hz i).weakGrad x - ⨍ y in Metric.ball b R, (hz i).weakGrad y‖ ^ 2) +
      (2 + 16384 * (r / R) ^ 4) *
        ∑ i : ι, ∫ x in Metric.ball b R, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2 := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball b R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Metric.ball b r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hsub : Metric.ball b r ⊆ Metric.ball b R := Metric.ball_subset_ball (by linarith)
  let c := fun i => ⨍ y in Metric.ball b R, (hz i).weakGrad y
  let Z := fun i => ∫ x in Metric.ball b R, ‖(hz i).weakGrad x - c i‖ ^ 2
  let D := fun i => ∫ x in Metric.ball b R, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2
  have hcomponent (i : ι) :
      (∫ x in Metric.ball b r,
        ‖(hz i).weakGrad x - ⨍ y in Metric.ball b r, (hz i).weakGrad y‖ ^ 2) ≤
        16384 * (r / R) ^ 4 * Z i + (2 + 16384 * (r / R) ^ 4) * D i := by
    obtain ⟨a, ha⟩ := exists_integral_weakGrad_sub_sq_le_radius_ratio_pow_four_of_harmonic
      hR hr hrR (hh i) (c i) (hEuler i)
    have hzi := (hz i).weakGrad_memLp.mono_measure (Measure.restrict_mono_set volume hsub)
    have hhi := (hh i).weakGrad_memLp.mono_measure (Measure.restrict_mono_set volume hsub)
    have hmin :=
      DifferentialGeometry.Analysis.integral_norm_sub_average_sq_le_integral_norm_sub_sq hzi a
    have hsplit :=
      DifferentialGeometry.Analysis.integral_norm_sub_const_sq_le_two_difference_add hzi hhi a
    have hreverse := DifferentialGeometry.Analysis.integral_norm_sub_const_sq_le_two_difference_add
      (hh i).weakGrad_memLp (hz i).weakGrad_memLp (c i)
    have hdiff : (∫ x in Metric.ball b r, ‖(hz i).weakGrad x - (hh i).weakGrad x‖ ^ 2) ≤ D i :=
      setIntegral_mono_set ((hz i).weakGrad_memLp.sub (hh i).weakGrad_memLp).norm.integrable_sq
        (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall hsub)
    have hrevereq :
        (∫ x in Metric.ball b R, ‖(hh i).weakGrad x - (hz i).weakGrad x‖ ^ 2) = D i := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by dsimp only [D]; rw [norm_sub_rev]
    rw [hrevereq] at hreverse
    have hmult := mul_le_mul_of_nonneg_left hreverse (by positivity : 0 ≤ 4096 * (r / R) ^ 4)
    have hresult := hmin.trans hsplit
    nlinarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hcomponent i)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hs

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/Harmonic/Comparison.lean ======
