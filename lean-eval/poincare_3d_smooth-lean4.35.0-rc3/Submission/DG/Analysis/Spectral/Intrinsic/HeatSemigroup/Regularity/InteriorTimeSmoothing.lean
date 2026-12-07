-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Spectral/MassUniformBound.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Regularity/InteriorTimeSmoothing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Intrinsic.HeatSemigroup.Regularity.ParabolicInteriorSmoothing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Spectral/MassUniformBound.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a : ℝ} {T : ℝ}

omit [NeZero (Module.finrank ℝ E)] in
private theorem forcingMass_summable_of_couple (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) {b : ℝ}
    (hcouple : ∀ d : ℝ,
      Summable (solutionFieldMass (I := I) (M := M) hT f (d + 1)) →
        Summable (forcingMass (I := I) (M := M) f d))
    (hbase : Summable (solutionFieldMass (I := I) (M := M) hT f b)) (σ : ℝ) :
    Summable (forcingMass (I := I) (M := M) f σ) :=
  hcouple σ
    (solutionFieldMass_summable_all (I := I) (M := M) hT f hcouple hbase (σ + 1))

omit [NeZero (Module.finrank ℝ E)] in
private theorem weighted_perModeConvolution_sq_le (hT : 0 ≤ T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) (σ : ℝ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    tensorSobolevWeight (I := I) (M := M) i σ *
        (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
          (fun u => (timeModeCoeff (I := I) (M := M) f i) u) t) ^ 2 ≤
      T * forcingMass (I := I) (M := M) f σ i := by
  set lam := TensorEigenIdx.lambda (I := I) (M := M) i with hlam_def
  have hlam_nn : 0 ≤ lam := tensor_lambda_nonneg (I := I) (M := M) i
  have hwt_nn : 0 ≤ tensorSobolevWeight (I := I) (M := M) i σ :=
    tensorSobolevWeight_nonneg (I := I) (M := M) i σ
  have habs := abs_perModeConvolution_timeL2_le lam hlam_nn
    (timeModeCoeff (I := I) (M := M) f i) ht
  have hconv_sq :
      (perModeConvolution lam
          (fun u => (timeModeCoeff (I := I) (M := M) f i) u) t) ^ 2 ≤
        T * ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2 := by
    have hsq : (perModeConvolution lam
          (fun u => (timeModeCoeff (I := I) (M := M) f i) u) t) ^ 2 ≤
        (Real.sqrt T * ‖timeModeCoeff (I := I) (M := M) f i‖) ^ 2 := by
      have habs_nn : 0 ≤ |perModeConvolution lam
          (fun u => (timeModeCoeff (I := I) (M := M) f i) u) t| := abs_nonneg _
      have hrhs_nn : 0 ≤ Real.sqrt T * ‖timeModeCoeff (I := I) (M := M) f i‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      have hbase :
          (perModeConvolution lam
            (fun u => (timeModeCoeff (I := I) (M := M) f i) u) t) ^ 2 =
            |perModeConvolution lam
              (fun u => (timeModeCoeff (I := I) (M := M) f i) u) t| ^ 2 := by
        rw [sq_abs]
      rw [hbase]
      exact pow_le_pow_left₀ habs_nn habs 2
    calc (perModeConvolution lam
            (fun u => (timeModeCoeff (I := I) (M := M) f i) u) t) ^ 2
        ≤ (Real.sqrt T * ‖timeModeCoeff (I := I) (M := M) f i‖) ^ 2 := hsq
      _ = T * ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hT]
  calc tensorSobolevWeight (I := I) (M := M) i σ *
          (perModeConvolution lam
            (fun u => (timeModeCoeff (I := I) (M := M) f i) u) t) ^ 2
      ≤ tensorSobolevWeight (I := I) (M := M) i σ *
          (T * ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hconv_sq hwt_nn
    _ = T * (tensorSobolevWeight (I := I) (M := M) i σ *
          ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2) := by ring
    _ = T * forcingMass (I := I) (M := M) f σ i := by rw [forcingMass]

omit [NeZero (Module.finrank ℝ E)] in
theorem spectralMass_sup_le_of_timeL2_allHs (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) {b : ℝ}
    (hcouple : ∀ d : ℝ,
      Summable (solutionFieldMass (I := I) (M := M) hT.le f (d + 1)) →
        Summable (forcingMass (I := I) (M := M) f d))
    (hbase : Summable (solutionFieldMass (I := I) (M := M) hT.le f b)) :
    ∀ σ : ℝ, ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
          (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) f i) u) t) ^ 2) ∧
        ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
            (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
              (fun u => (timeModeCoeff (I := I) (M := M) f i) u) t) ^ 2 ≤ C := by
  intro σ
  have hforce : Summable (forcingMass (I := I) (M := M) f σ) :=
    forcingMass_summable_of_couple (I := I) (M := M) hT.le f hcouple hbase σ
  have hmaj : Summable (fun i => T * forcingMass (I := I) (M := M) f σ i) :=
    hforce.mul_left T
  refine ⟨T * ∑' i, forcingMass (I := I) (M := M) f σ i, fun t ht => ?_⟩
  have hle : ∀ i, tensorSobolevWeight (I := I) (M := M) i σ *
        (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
          (fun u => (timeModeCoeff (I := I) (M := M) f i) u) t) ^ 2 ≤
      T * forcingMass (I := I) (M := M) f σ i :=
    fun i => weighted_perModeConvolution_sq_le (I := I) (M := M) hT.le f σ i ht
  have hnn : ∀ i, 0 ≤ tensorSobolevWeight (I := I) (M := M) i σ *
        (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
          (fun u => (timeModeCoeff (I := I) (M := M) f i) u) t) ^ 2 :=
    fun i => mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i σ) (sq_nonneg _)
  have hsum : Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
        (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
          (fun u => (timeModeCoeff (I := I) (M := M) f i) u) t) ^ 2) :=
    Summable.of_nonneg_of_le hnn hle hmaj
  refine ⟨hsum, ?_⟩
  calc ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
        (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
          (fun u => (timeModeCoeff (I := I) (M := M) f i) u) t) ^ 2
      ≤ ∑' i, T * forcingMass (I := I) (M := M) f σ i :=
        hsum.tsum_le_tsum hle hmaj
    _ = T * ∑' i, forcingMass (I := I) (M := M) f σ i := by
        rw [tsum_mul_left]

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Spectral/MassUniformBound.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Regularity/InteriorTimeSmoothing.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {T : ℝ}

private theorem perModeConvolution_iteratedDeriv_succ (lam : ℝ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    iteratedDeriv (k + 1) (perModeConvolution lam f)
      = fun t => iteratedDeriv k f t - lam * iteratedDeriv k (perModeConvolution lam f) t := by
  have hfcont : Continuous f := hf.continuous
  have hphi_smooth : ContDiff ℝ ∞ (perModeConvolution lam f) :=
    perModeConvolution_contDiff_of_contDiff ⊤ lam f hf
  have hderiv_eq : deriv (perModeConvolution lam f)
      = fun t => f t - lam * perModeConvolution lam f t :=
    deriv_eq (fun t => perModeConvolution_hasDerivAt lam hfcont t)
  rw [iteratedDeriv_succ', hderiv_eq]
  funext t
  have hcd_f : ContDiffAt ℝ (k : WithTop ℕ∞) f t :=
    (hf.of_le (by exact_mod_cast le_top)).contDiffAt
  have hcd_phi : ContDiffAt ℝ (k : WithTop ℕ∞) (perModeConvolution lam f) t :=
    (hphi_smooth.of_le (by exact_mod_cast le_top)).contDiffAt
  have hcd_lp : ContDiffAt ℝ (k : WithTop ℕ∞)
      (fun t => lam * perModeConvolution lam f t) t :=
    hcd_phi.const_smul lam
  have hsub :
      iteratedDeriv k (fun t => f t - lam * perModeConvolution lam f t) t
        = iteratedDeriv k f t
          - iteratedDeriv k (fun t => lam * perModeConvolution lam f t) t := by
    have hshow :
        (fun t => f t - lam * perModeConvolution lam f t)
          = f - fun t => lam * perModeConvolution lam f t := by
      funext u; simp
    rw [hshow, iteratedDeriv_sub hcd_f hcd_lp]
  rw [hsub]
  have hconst :
      iteratedDeriv k (fun t => lam * perModeConvolution lam f t) t
        = lam * iteratedDeriv k (perModeConvolution lam f) t := by
    have hsmul := iteratedDeriv_const_smul (𝕜 := ℝ) (F := ℝ) (R := ℝ)
      (n := k) (f := perModeConvolution lam f) hcd_phi lam
    simp only [smul_eq_mul] at hsmul
    exact hsmul
  rw [hconst]

private theorem perModeConvolution_sq_le_T_mul_integral (lam : ℝ) (hlam : 0 ≤ lam)
    (f : ℝ → ℝ) (hf : Continuous f) (hT : 0 ≤ T) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (perModeConvolution lam f t) ^ 2 ≤ T * ∫ s in (0 : ℝ)..T, f s ^ 2 := by
  obtain ⟨ht0, htT⟩ := ht
  have hkernel : (perModeConvolution lam f t) ^ 2
      ≤ duhamelKernelSqIntegral lam t * ∫ s in (0 : ℝ)..t, f s ^ 2 :=
    perModeConvolution_endpoint_sq_le lam hf ht0
  have hmass_le : duhamelKernelSqIntegral lam t ≤ T :=
    le_trans (duhamelKernelSqIntegral_le_t hlam ht0) htT
  have hmass_nn : 0 ≤ duhamelKernelSqIntegral lam t :=
    duhamelKernelSqIntegral_nonneg ht0
  have hintegral_t_nn : 0 ≤ ∫ s in (0 : ℝ)..t, f s ^ 2 :=
    intervalIntegral.integral_nonneg ht0 (fun s _ => sq_nonneg _)
  have hintegral_le : (∫ s in (0 : ℝ)..t, f s ^ 2) ≤ ∫ s in (0 : ℝ)..T, f s ^ 2 := by
    have hpow : Continuous (fun s : ℝ => f s ^ 2) := hf.pow 2
    have hzeroT : IntervalIntegrable (fun s : ℝ => f s ^ 2) volume 0 t :=
      hpow.intervalIntegrable 0 t
    have hInttT : IntervalIntegrable (fun s : ℝ => f s ^ 2) volume t T :=
      hpow.intervalIntegrable t T
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (b := t) (c := T)
      hzeroT hInttT
    have heq : (∫ s in (0 : ℝ)..T, f s ^ 2) =
        (∫ s in (0 : ℝ)..t, f s ^ 2) + ∫ s in t..T, f s ^ 2 := by
      simpa only [Pi.pow_apply] using hadd.symm
    rw [heq]
    have htail : 0 ≤ ∫ s in t..T, f s ^ 2 :=
      intervalIntegral.integral_nonneg htT (fun s _ => sq_nonneg _)
    linarith
  calc (perModeConvolution lam f t) ^ 2
      ≤ duhamelKernelSqIntegral lam t * ∫ s in (0 : ℝ)..t, f s ^ 2 := hkernel
    _ ≤ T * ∫ s in (0 : ℝ)..T, f s ^ 2 := by
        apply mul_le_mul hmass_le hintegral_le hintegral_t_nn hT

omit [NeZero (Module.finrank ℝ E)] in
theorem perModeConvolution_allOrder_timeDeriv_spectralMass_le (hT : 0 ≤ T)
    (f : TensorEigenIdx (I := I) (M := M) g r s → ℝ → ℝ)
    (hf_smooth : ∀ i, ContDiff ℝ ∞ (f i))
    (hforcing_mass : ∀ (j : ℕ) (τ : ℝ), 0 ≤ τ →
      ∃ B : TensorEigenIdx (I := I) (M := M) g r s → ℝ, Summable B ∧
        ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
          tensorSobolevWeight (I := I) (M := M) i τ *
              (iteratedDeriv j (f i) t) ^ 2 ≤ B i) :
    ∀ (k : ℕ) (σ : ℝ), 0 ≤ σ →
      ∃ Cmaj : TensorEigenIdx (I := I) (M := M) g r s → ℝ, Summable Cmaj ∧
        ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
          tensorSobolevWeight (I := I) (M := M) i σ *
              (iteratedDeriv k
                (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i) (f i)) t) ^ 2
            ≤ Cmaj i := by
  intro k
  induction k with
  | zero =>
      intro σ hσ
      obtain ⟨B, hB_sum, hB_le⟩ := hforcing_mass 0 σ hσ
      refine ⟨fun i => T * (T * B i), (hB_sum.mul_left T).mul_left T, ?_⟩
      intro i t ht
      set lam := TensorEigenIdx.lambda (I := I) (M := M) i with hlam_def
      have hlam_nn : 0 ≤ lam := tensor_lambda_nonneg (I := I) (M := M) i
      have hwt_nn : 0 ≤ tensorSobolevWeight (I := I) (M := M) i σ :=
        tensorSobolevWeight_nonneg (I := I) (M := M) i σ
      have hcont : Continuous (f i) := (hf_smooth i).continuous
      have hbound : (perModeConvolution lam (f i) t) ^ 2 ≤ T * ∫ s in (0 : ℝ)..T, f i s ^ 2 :=
        perModeConvolution_sq_le_T_mul_integral lam hlam_nn (f i) hcont hT ht
      have hintegral_le :
          tensorSobolevWeight (I := I) (M := M) i σ * ∫ s in (0 : ℝ)..T, f i s ^ 2
            ≤ T * B i := by
        have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) T,
            tensorSobolevWeight (I := I) (M := M) i σ * f i s ^ 2 ≤ B i := by
          intro s hs
          have := hB_le i s hs
          rwa [iteratedDeriv_zero] at this
        have hpoint_uIcc : ∀ s ∈ Set.uIcc (0 : ℝ) T,
            tensorSobolevWeight (I := I) (M := M) i σ * f i s ^ 2 ≤ B i := by
          intro s hs
          rw [Set.uIcc_of_le hT] at hs
          exact hpoint s hs
        have hi_lhs : IntervalIntegrable
            (fun s => tensorSobolevWeight (I := I) (M := M) i σ * f i s ^ 2)
            volume 0 T :=
          ((hcont.pow 2).const_mul _).intervalIntegrable 0 T
        have hi_const : IntervalIntegrable (fun _ : ℝ => B i) volume 0 T :=
          intervalIntegrable_const
        have hmono : ∫ s in (0 : ℝ)..T,
              tensorSobolevWeight (I := I) (M := M) i σ * f i s ^ 2
            ≤ ∫ _s in (0 : ℝ)..T, B i := by
          refine intervalIntegral.integral_mono_on hT hi_lhs hi_const ?_
          intro s hs
          exact hpoint s hs
        rw [intervalIntegral.integral_const_mul] at hmono
        simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
        calc tensorSobolevWeight (I := I) (M := M) i σ * ∫ s in (0 : ℝ)..T, f i s ^ 2
            ≤ (T - 0) * B i := hmono
          _ = T * B i := by ring
      calc tensorSobolevWeight (I := I) (M := M) i σ *
            (iteratedDeriv 0 (perModeConvolution lam (f i)) t) ^ 2
          = tensorSobolevWeight (I := I) (M := M) i σ * (perModeConvolution lam (f i) t) ^ 2 := by
            rw [iteratedDeriv_zero]
        _ ≤ tensorSobolevWeight (I := I) (M := M) i σ * (T * ∫ s in (0 : ℝ)..T, f i s ^ 2) :=
            mul_le_mul_of_nonneg_left hbound hwt_nn
        _ = T * (tensorSobolevWeight (I := I) (M := M) i σ * ∫ s in (0 : ℝ)..T, f i s ^ 2) := by
            ring
        _ ≤ T * (T * B i) := by
            apply mul_le_mul_of_nonneg_left hintegral_le hT
  | succ k ih =>
      intro σ hσ
      obtain ⟨Bf, hBf_sum, hBf_le⟩ := hforcing_mass k σ hσ
      obtain ⟨Cprev, hCprev_sum, hCprev_le⟩ := ih (σ + 2) (by linarith)
      refine ⟨fun i => 2 * Bf i + 2 * Cprev i,
        (hBf_sum.mul_left 2).add (hCprev_sum.mul_left 2), ?_⟩
      intro i t ht
      set lam := TensorEigenIdx.lambda (I := I) (M := M) i with hlam_def
      have hlam_nn : 0 ≤ lam := tensor_lambda_nonneg (I := I) (M := M) i
      have hwtσ_nn : 0 ≤ tensorSobolevWeight (I := I) (M := M) i σ :=
        tensorSobolevWeight_nonneg (I := I) (M := M) i σ
      have hrec := perModeConvolution_iteratedDeriv_succ lam (f i) (hf_smooth i) k
      have hval : iteratedDeriv (k + 1) (perModeConvolution lam (f i)) t
          = iteratedDeriv k (f i) t - lam * iteratedDeriv k (perModeConvolution lam (f i)) t := by
        rw [hrec]
      have hexpand_sq :
          (iteratedDeriv (k + 1) (perModeConvolution lam (f i)) t) ^ 2
            ≤ 2 * (iteratedDeriv k (f i) t) ^ 2
              + 2 * (lam * iteratedDeriv k (perModeConvolution lam (f i)) t) ^ 2 := by
        rw [hval]
        nlinarith [sq_nonneg (iteratedDeriv k (f i) t
            + lam * iteratedDeriv k (perModeConvolution lam (f i)) t),
          sq_nonneg (iteratedDeriv k (f i) t
            - lam * iteratedDeriv k (perModeConvolution lam (f i)) t)]
      have hforce_term :
          tensorSobolevWeight (I := I) (M := M) i σ *
              (iteratedDeriv k (f i) t) ^ 2 ≤ Bf i :=
        hBf_le i t ht
      have hphi_term :
          tensorSobolevWeight (I := I) (M := M) i (σ + 2) *
              (iteratedDeriv k (perModeConvolution lam (f i)) t) ^ 2 ≤ Cprev i :=
        hCprev_le i t ht
      have hweight_step :
          tensorSobolevWeight (I := I) (M := M) i σ * lam ^ 2
            ≤ tensorSobolevWeight (I := I) (M := M) i (σ + 2) := by
        have h1le : (1 : ℝ) ≤ 1 + lam := by linarith
        have hlamsq_le : lam ^ 2 ≤ (1 + lam) ^ 2 := by nlinarith [hlam_nn]
        have hwtσ_pos : 0 < tensorSobolevWeight (I := I) (M := M) i σ :=
          tensorSobolevWeight_pos (I := I) (M := M) i σ
        have hsplit : tensorSobolevWeight (I := I) (M := M) i (σ + 2)
            = tensorSobolevWeight (I := I) (M := M) i σ * (1 + lam) ^ 2 := by
          unfold tensorSobolevWeight
          rw [hlam_def] at *
          rw [Real.rpow_add (by linarith)]
          congr 1
          rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left hlamsq_le hwtσ_nn
      have hlam_sq_term :
          tensorSobolevWeight (I := I) (M := M) i σ *
              (lam * iteratedDeriv k (perModeConvolution lam (f i)) t) ^ 2
            ≤ Cprev i := by
        have heq : (lam * iteratedDeriv k (perModeConvolution lam (f i)) t) ^ 2
            = lam ^ 2 * (iteratedDeriv k (perModeConvolution lam (f i)) t) ^ 2 := by ring
        calc tensorSobolevWeight (I := I) (M := M) i σ *
              (lam * iteratedDeriv k (perModeConvolution lam (f i)) t) ^ 2
            = (tensorSobolevWeight (I := I) (M := M) i σ * lam ^ 2) *
                (iteratedDeriv k (perModeConvolution lam (f i)) t) ^ 2 := by
              rw [heq]; ring
          _ ≤ tensorSobolevWeight (I := I) (M := M) i (σ + 2) *
                (iteratedDeriv k (perModeConvolution lam (f i)) t) ^ 2 := by
              apply mul_le_mul_of_nonneg_right hweight_step (sq_nonneg _)
          _ ≤ Cprev i := hphi_term
      calc tensorSobolevWeight (I := I) (M := M) i σ *
            (iteratedDeriv (k + 1) (perModeConvolution lam (f i)) t) ^ 2
          ≤ tensorSobolevWeight (I := I) (M := M) i σ *
              (2 * (iteratedDeriv k (f i) t) ^ 2
                + 2 * (lam * iteratedDeriv k (perModeConvolution lam (f i)) t) ^ 2) :=
            mul_le_mul_of_nonneg_left hexpand_sq hwtσ_nn
        _ = 2 * (tensorSobolevWeight (I := I) (M := M) i σ *
                (iteratedDeriv k (f i) t) ^ 2)
              + 2 * (tensorSobolevWeight (I := I) (M := M) i σ *
                (lam * iteratedDeriv k (perModeConvolution lam (f i)) t) ^ 2) := by ring
        _ ≤ 2 * Bf i + 2 * Cprev i := by
            have h1 := mul_le_mul_of_nonneg_left hforce_term (by norm_num : (0 : ℝ) ≤ 2)
            have h2 := mul_le_mul_of_nonneg_left hlam_sq_term (by norm_num : (0 : ℝ) ≤ 2)
            linarith

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Regularity/InteriorTimeSmoothing.lean ======
