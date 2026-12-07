-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/MaximalRegularity/Operator/Equation.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Solution/Space.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.MaximalRegularity.Operator.Basic
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximalRegularity/Operator/Equation.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace MaximalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

variable {τ : ℝ}

omit [NeZero (Module.finrank ℝ E)] in
private theorem lambda_sq_le (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (TensorEigenIdx.lambda (I := I) (M := M) i) ^ 2 ≤
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ 2 := by
  have hlam := tensor_lambda_nonneg (I := I) (M := M) i
  nlinarith

omit [NeZero (Module.finrank ℝ E)] in
private theorem scaleLaplacianWeightMulTwo
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorSobolevWeight (I := I) (M := M) i τ *
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ 2 =
      tensorSobolevWeight (I := I) (M := M) i (τ + 2) := by
  have hbase_pos : (0 : ℝ) < 1 + TensorEigenIdx.lambda (I := I) (M := M) i :=
    lt_of_lt_of_le one_pos (one_le_one_add_lambda (I := I) (M := M) i)
  rw [tensorSobolevWeight, tensorSobolevWeight,
    ← Real.rpow_natCast (1 + TensorEigenIdx.lambda (I := I) (M := M) i) 2,
    ← Real.rpow_add hbase_pos]
  norm_num

omit [NeZero (Module.finrank ℝ E)] in
private theorem weightLambdaMulSqLe
    (v : TensorHs (I := I) (M := M) g r s (τ + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorSobolevWeight (I := I) (M := M) i τ *
        (-(TensorEigenIdx.lambda (I := I) (M := M) i) * v.coeff i) ^ 2 ≤
      tensorSobolevWeight (I := I) (M := M) i (τ + 2) * (v.coeff i) ^ 2 := by
  have hw_nonneg : 0 ≤ tensorSobolevWeight (I := I) (M := M) i τ :=
    tensorSobolevWeight_nonneg (I := I) (M := M) i τ
  have hsq : (-(TensorEigenIdx.lambda (I := I) (M := M) i) * v.coeff i) ^ 2 ≤
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ 2 * (v.coeff i) ^ 2 := by
    have h := lambda_sq_le (I := I) (M := M) i
    nlinarith [sq_nonneg (v.coeff i), h]
  calc tensorSobolevWeight (I := I) (M := M) i τ *
          (-(TensorEigenIdx.lambda (I := I) (M := M) i) * v.coeff i) ^ 2
      ≤ tensorSobolevWeight (I := I) (M := M) i τ *
          ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ 2 *
            (v.coeff i) ^ 2) := mul_le_mul_of_nonneg_left hsq hw_nonneg
    _ = tensorSobolevWeight (I := I) (M := M) i (τ + 2) * (v.coeff i) ^ 2 := by
        rw [← mul_assoc, scaleLaplacianWeightMulTwo (I := I) (M := M) i]

omit [NeZero (Module.finrank ℝ E)] in
private theorem scaleLaplacianWeightedSummable
    (v : TensorHs (I := I) (M := M) g r s (τ + 2)) :
    Summable (fun i => tensorSobolevWeight (I := I) (M := M) i τ *
      (-(TensorEigenIdx.lambda (I := I) (M := M) i) * v.coeff i) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) v.weighted_summable
  · exact mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i τ)
      (sq_nonneg _)
  · exact weightLambdaMulSqLe (I := I) (M := M) v i

def scaleLaplacianFun (v : TensorHs (I := I) (M := M) g r s (τ + 2)) :
    TensorHs (I := I) (M := M) g r s τ where
  coeff i := -(TensorEigenIdx.lambda (I := I) (M := M) i) * v.coeff i
  weighted_summable := scaleLaplacianWeightedSummable (I := I) (M := M) v

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem scaleLaplacianFun_coeff
    (v : TensorHs (I := I) (M := M) g r s (τ + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (scaleLaplacianFun (I := I) (M := M) v).coeff i =
      -(TensorEigenIdx.lambda (I := I) (M := M) i) * v.coeff i := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem scaleLaplacianFun_add
    (v w : TensorHs (I := I) (M := M) g r s (τ + 2)) :
    scaleLaplacianFun (I := I) (M := M) (v + w) =
      scaleLaplacianFun (I := I) (M := M) v + scaleLaplacianFun (I := I) (M := M) w := by
  refine TensorHs.ext (funext (fun i => ?_))
  simp only [scaleLaplacianFun_coeff, TensorHs.add_coeff]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem scaleLaplacianFun_smul (c : ℝ)
    (v : TensorHs (I := I) (M := M) g r s (τ + 2)) :
    scaleLaplacianFun (I := I) (M := M) (c • v) =
      c • scaleLaplacianFun (I := I) (M := M) v := by
  refine TensorHs.ext (funext (fun i => ?_))
  simp only [scaleLaplacianFun_coeff, TensorHs.smul_coeff]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_scaleLaplacianFun_le
    (v : TensorHs (I := I) (M := M) g r s (τ + 2)) :
    ‖scaleLaplacianFun (I := I) (M := M) v‖ ≤ ‖v‖ := by
  have hsq : ‖scaleLaplacianFun (I := I) (M := M) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [TensorHs.norm_sq_eq_tsum (I := I) (M := M),
      TensorHs.norm_sq_eq_tsum (I := I) (M := M)]
    refine Summable.tsum_le_tsum (fun i => ?_)
      ((scaleLaplacianFun (I := I) (M := M) v).weighted_summable)
      v.weighted_summable
    rw [scaleLaplacianFun_coeff]
    exact weightLambdaMulSqLe (I := I) (M := M) v i
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

def tensorScaleLaplacian (τ : ℝ) :
    TensorHs (I := I) (M := M) g r s (τ + 2) →L[ℝ]
      TensorHs (I := I) (M := M) g r s τ :=
  LinearMap.mkContinuous
    { toFun := scaleLaplacianFun (I := I) (M := M)
      map_add' := scaleLaplacianFun_add (I := I) (M := M)
      map_smul' := fun c v => scaleLaplacianFun_smul (I := I) (M := M) c v }
    1
    (fun v => by
      change ‖scaleLaplacianFun (I := I) (M := M) v‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact norm_scaleLaplacianFun_le (I := I) (M := M) v)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorScaleLaplacian_apply (τ : ℝ)
    (v : TensorHs (I := I) (M := M) g r s (τ + 2)) :
    tensorScaleLaplacian (I := I) (M := M) τ v =
      scaleLaplacianFun (I := I) (M := M) v := rfl

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorScaleLaplacian_coeff (τ : ℝ)
    (v : TensorHs (I := I) (M := M) g r s (τ + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (tensorScaleLaplacian (I := I) (M := M) τ v).coeff i =
      -(TensorEigenIdx.lambda (I := I) (M := M) i) * v.coeff i := rfl

variable {τ : ℝ} {T : ℝ}

def timeScaleLaplacian (τ : ℝ) {T : ℝ} :
    timeL2 (TensorHs (I := I) (M := M) g r s (τ + 2)) T →L[ℝ]
      timeL2 (TensorHs (I := I) (M := M) g r s τ) T :=
  (tensorScaleLaplacian (I := I) (M := M) τ).compLpL 2 (timeMeasure T)

omit [NeZero (Module.finrank ℝ E)] in
theorem timeScaleLaplacian_coeFn
    (v : timeL2 (TensorHs (I := I) (M := M) g r s (τ + 2)) T) :
    timeScaleLaplacian (I := I) (M := M) τ v =ᵐ[timeMeasure T]
      fun t => tensorScaleLaplacian (I := I) (M := M) τ (v t) :=
  (tensorScaleLaplacian (I := I) (M := M) τ).coeFn_compLpL
    (p := 2) (μ := timeMeasure T) v

omit [NeZero (Module.finrank ℝ E)] in
theorem timeModeCoeff_timeScaleLaplacian
    (v : timeL2 (TensorHs (I := I) (M := M) g r s (τ + 2)) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (timeScaleLaplacian (I := I) (M := M) τ v) i =
      (-(TensorEigenIdx.lambda (I := I) (M := M) i)) •
        timeModeCoeff (I := I) (M := M) v i := by
  refine Lp.ext ?_
  have hlhs := timeModeCoeff_coeFn (I := I) (M := M)
    (timeScaleLaplacian (I := I) (M := M) τ v) i
  have hΔ := timeScaleLaplacian_coeFn (I := I) (M := M)
    (τ := τ) v
  have hsmul := Lp.coeFn_smul (-(TensorEigenIdx.lambda (I := I) (M := M) i))
    (timeModeCoeff (I := I) (M := M) v i)
  have hvcoe := timeModeCoeff_coeFn (I := I) (M := M) v i
  filter_upwards [hlhs, hΔ, hsmul, hvcoe] with t ht hΔt hsmt hvt
  rw [ht, hΔt, tensorScaleLaplacian_coeff, hsmt, Pi.smul_apply, hvt, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_solves_perMode {a : ℝ} (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (maximalRegularityDerivField (I := I) (M := M) a hT f) i =
      (-(TensorEigenIdx.lambda (I := I) (M := M) i)) •
          timeModeCoeff (I := I) (M := M)
            (maximalRegularitySolutionField (I := I) (M := M) a hT f) i +
        timeModeCoeff (I := I) (M := M) f i := by
  rw [maximalRegularityDerivField_timeModeCoeff (I := I) (M := M)
      (h_compact := h_compact) (a := a) hT f i,
    maximalRegularitySolutionField_timeModeCoeff (I := I) (M := M)
      (h_compact := h_compact) (a := a) hT f i]
  rw [derivModeCoeff, perModeConvolutionDerivL2_apply, solutionModeCoeff, neg_smul,
    ← sub_eq_neg_add]

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_solves {a : ℝ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    TimeSobolev.timeH1.timeDeriv _ T
        (maximalRegularityOp (I := I) (M := M) a hT f) =
      timeScaleLaplacian (I := I) (M := M) a
          (maximalRegularitySolutionField (I := I) (M := M) a hT.le f) +
        f := by
  rw [maximalRegularityOp_timeDeriv (I := I) (M := M)
    (a := a) hT f]
  refine timeModeCoeff_injective (I := I) (M := M) h_compact (fun i => ?_)
  rw [timeModeCoeff_add (I := I) (M := M),
    timeModeCoeff_timeScaleLaplacian (I := I) (M := M) (τ := a)
      (maximalRegularitySolutionField (I := I) (M := M) a hT.le f) i]
  exact maximalRegularityOp_solves_perMode (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT.le f i

end MaximalRegularity
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximalRegularity/Operator/Equation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Solution/Space.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}
variable {a : ℝ} {T : ℝ}

abbrev MaximalRegularitySolutionSpace (a : ℝ) (T : ℝ) : Type _ :=
  timeH1 (TensorHs (I := I) (M := M) g r s a) T

def homModeCoeff {a : ℝ}
    {T : ℝ}
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) : timeL2 ℝ T :=
  TimeSobolev.ofContinuousOn (X := ℝ) (T := T)
    (f := fun t => Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
      u₀.coeff i)
    (Continuous.continuousOn (by fun_prop))

def homDerivModeCoeff {a : ℝ}
    {T : ℝ}
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) : timeL2 ℝ T :=
  TimeSobolev.ofContinuousOn (X := ℝ) (T := T)
    (f := fun t => -(TensorEigenIdx.lambda (I := I) (M := M) i) *
      (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) * u₀.coeff i))
    (Continuous.continuousOn (by fun_prop))

omit [NeZero (Module.finrank ℝ E)] in
theorem homDerivModeCoeff_eq_smul
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    homDerivModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i =
      (-(TensorEigenIdx.lambda (I := I) (M := M) i)) •
        homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i := by
  refine Lp.ext ?_
  have hderiv : ⇑(homDerivModeCoeff (I := I) (M := M) (a := a) (T := T)
        u₀ i) =ᵐ[timeMeasure T]
      fun t => -(TensorEigenIdx.lambda (I := I) (M := M) i) *
        (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) * u₀.coeff i) :=
    TimeSobolev.coeFn_ofContinuousOn _
  have hmode : ⇑(homModeCoeff (I := I) (M := M) (a := a) (T := T)
        u₀ i) =ᵐ[timeMeasure T]
      fun t => Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
        u₀.coeff i :=
    TimeSobolev.coeFn_ofContinuousOn _
  have hsmul := Lp.coeFn_smul (-(TensorEigenIdx.lambda (I := I) (M := M) i))
    (homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i)
  filter_upwards [hderiv, hmode, hsmul] with t htderiv htmode htsmul
  rw [htderiv, htsmul, Pi.smul_apply, htmode, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_homModeCoeff_sq_le (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2 ≤
      T * (u₀.coeff i) ^ 2 := by
  rw [show homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i =
        TimeSobolev.ofContinuousOn (X := ℝ) (T := T)
          (f := fun t => Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
            u₀.coeff i)
          (Continuous.continuousOn (by fun_prop)) from rfl]
  have hbound : ‖TimeSobolev.ofContinuousOn (X := ℝ) (T := T)
        (f := fun t => Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
          u₀.coeff i)
        (Continuous.continuousOn (by fun_prop))‖ ≤
      Real.sqrt T * |u₀.coeff i| := by
    refine TimeSobolev.norm_ofContinuousOn_le_of_bound _ (fun t ht => ?_)
    have hlam : 0 ≤ TensorEigenIdx.lambda (I := I) (M := M) i :=
      tensor_lambda_nonneg (I := I) (M := M) i
    have hexp_le : Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hexp_pos : 0 < Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) :=
      Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_of_lt hexp_pos)]
    nlinarith [abs_nonneg (u₀.coeff i), hexp_le, hexp_pos]
  have hsq : ‖TimeSobolev.ofContinuousOn (X := ℝ) (T := T)
        (f := fun t => Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
          u₀.coeff i)
        (Continuous.continuousOn (by fun_prop))‖ ^ 2 ≤
      (Real.sqrt T * |u₀.coeff i|) ^ 2 := by
    have hrhs_nonneg : 0 ≤ Real.sqrt T * |u₀.coeff i| :=
      mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    nlinarith [hbound, norm_nonneg (TimeSobolev.ofContinuousOn (X := ℝ) (T := T)
      (f := fun t => Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
        u₀.coeff i)
      (Continuous.continuousOn (by fun_prop))), hrhs_nonneg]
  calc ‖TimeSobolev.ofContinuousOn (X := ℝ) (T := T)
          (f := fun t => Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
            u₀.coeff i)
          (Continuous.continuousOn (by fun_prop))‖ ^ 2
      ≤ (Real.sqrt T * |u₀.coeff i|) ^ 2 := hsq
    _ = T * (u₀.coeff i) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hT, sq_abs]

omit [NeZero (Module.finrank ℝ E)] in
theorem weighted_homModeCoeff_le (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorSobolevWeight (I := I) (M := M) i (a + 2) *
        ‖homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2 ≤
      T * (tensorSobolevWeight (I := I) (M := M) i (a + 2) * (u₀.coeff i) ^ 2) := by
  have hbase :=
    norm_homModeCoeff_sq_le (I := I) (M := M) (a := a) (T := T) hT u₀ i
  have hw_nonneg : 0 ≤ tensorSobolevWeight (I := I) (M := M) i (a + 2) :=
    tensorSobolevWeight_nonneg (I := I) (M := M) i (a + 2)
  calc tensorSobolevWeight (I := I) (M := M) i (a + 2) *
          ‖homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2
      ≤ tensorSobolevWeight (I := I) (M := M) i (a + 2) * (T * (u₀.coeff i) ^ 2) :=
        mul_le_mul_of_nonneg_left hbase hw_nonneg
    _ = T * (tensorSobolevWeight (I := I) (M := M) i (a + 2) * (u₀.coeff i) ^ 2) := by
        ring

omit [NeZero (Module.finrank ℝ E)] in
theorem summable_homModeCoeff (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    Summable (fun i => tensorSobolevWeight (I := I) (M := M) i (a + 2) *
      ‖homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2) := by
  have hdom : Summable (fun i => T *
      (tensorSobolevWeight (I := I) (M := M) i (a + 2) * (u₀.coeff i) ^ 2)) :=
    u₀.weighted_summable.mul_left T
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hdom
  · exact mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i (a + 2))
      (sq_nonneg _)
  · exact weighted_homModeCoeff_le (I := I) (M := M) (a := a) (T := T) hT u₀ i

omit [NeZero (Module.finrank ℝ E)] in
theorem weighted_homDerivModeCoeff_le (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorSobolevWeight (I := I) (M := M) i a *
        ‖homDerivModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2 ≤
      T * (tensorSobolevWeight (I := I) (M := M) i (a + 2) * (u₀.coeff i) ^ 2) := by
  set lam := TensorEigenIdx.lambda (I := I) (M := M) i with hlam_def
  have hlam_nn : 0 ≤ lam := tensor_lambda_nonneg (I := I) (M := M) i
  have hbase_pos : (0 : ℝ) < 1 + lam := by linarith
  have hw_nonneg : 0 ≤ tensorSobolevWeight (I := I) (M := M) i a :=
    tensorSobolevWeight_nonneg (I := I) (M := M) i a
  have hderiv_eq :=
    homDerivModeCoeff_eq_smul (I := I) (M := M) (a := a) (T := T) u₀ i
  have hnorm : ‖homDerivModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2 =
      lam ^ 2 *
        ‖homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2 := by
    rw [hderiv_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_pow,
      neg_one_sq, one_mul]
  have hmode :=
    norm_homModeCoeff_sq_le (I := I) (M := M) (a := a) (T := T) hT u₀ i
  have hweight : tensorSobolevWeight (I := I) (M := M) i a * (1 + lam) ^ 2 =
      tensorSobolevWeight (I := I) (M := M) i (a + 2) := by
    have hexpand : tensorSobolevWeight (I := I) (M := M) i (a + 2) =
        (1 + lam) ^ (a + 2 : ℝ) := by rw [tensorSobolevWeight, hlam_def]
    have hbase : tensorSobolevWeight (I := I) (M := M) i a =
        (1 + lam) ^ (a : ℝ) := by rw [tensorSobolevWeight, hlam_def]
    rw [hexpand, hbase, ← Real.rpow_natCast (1 + lam) 2,
      ← Real.rpow_add hbase_pos]
    norm_num
  have hlam_sq_le : lam ^ 2 ≤ (1 + lam) ^ 2 := by nlinarith
  calc tensorSobolevWeight (I := I) (M := M) i a *
          ‖homDerivModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2
      = tensorSobolevWeight (I := I) (M := M) i a *
          (lam ^ 2 *
            ‖homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2) := by
        rw [hnorm]
    _ ≤ tensorSobolevWeight (I := I) (M := M) i a *
          ((1 + lam) ^ 2 * (T * (u₀.coeff i) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hw_nonneg
        have hmode_nn : 0 ≤ ‖homModeCoeff (I := I) (M := M)
            (a := a) (T := T) u₀ i‖ ^ 2 := sq_nonneg _
        have hT_c_nn : 0 ≤ T * (u₀.coeff i) ^ 2 :=
          mul_nonneg hT (sq_nonneg _)
        calc lam ^ 2 *
                ‖homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2
            ≤ (1 + lam) ^ 2 *
                ‖homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hlam_sq_le hmode_nn
          _ ≤ (1 + lam) ^ 2 * (T * (u₀.coeff i) ^ 2) :=
              mul_le_mul_of_nonneg_left hmode (sq_nonneg _)
    _ = T * (tensorSobolevWeight (I := I) (M := M) i (a + 2) * (u₀.coeff i) ^ 2) := by
        rw [← hweight]; ring

omit [NeZero (Module.finrank ℝ E)] in
theorem summable_homDerivModeCoeff (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    Summable (fun i => tensorSobolevWeight (I := I) (M := M) i a *
      ‖homDerivModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2) := by
  have hdom : Summable (fun i => T *
      (tensorSobolevWeight (I := I) (M := M) i (a + 2) * (u₀.coeff i) ^ 2)) :=
    u₀.weighted_summable.mul_left T
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hdom
  · exact mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i a)
      (sq_nonneg _)
  · exact weighted_homDerivModeCoeff_le (I := I) (M := M) (a := a) (T := T) hT u₀ i

def maximalRegularityHomogeneousSolutionField (a : ℝ) (T : ℝ)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    timeL2 (TensorHs (I := I) (M := M) g r s (a + 2)) T :=
  timeL2OfModes (I := I) (M := M) (σ := a + 2)
    (fun i => homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i)

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityHomogeneousSolutionField_timeModeCoeff (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀) i =
      homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i :=
  timeL2OfModes_timeModeCoeff (I := I) (M := M) (σ := a + 2) _
    (summable_homModeCoeff (I := I) (M := M) (a := a) (T := T) hT u₀) i

omit [NeZero (Module.finrank ℝ E)] in
theorem summable_homModeCoeff_Ha1 (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    Summable (fun i => tensorSobolevWeight (I := I) (M := M) i (a + 1) *
      ‖homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
    (summable_homModeCoeff (I := I) (M := M) (a := a) (T := T) hT u₀)
  · exact mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i (a + 1))
      (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (tensorSobolevWeight_mono (I := I) (M := M) i (by linarith)) (sq_nonneg _)

def maximalRegularityHomogeneousSolutionFieldTraceScale (a : ℝ) (T : ℝ)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    timeL2 (TensorHs (I := I) (M := M) g r s (a + 1)) T :=
  timeL2OfModes (I := I) (M := M) (σ := a + 1)
    (fun i => homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i)

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityHomogeneousSolutionFieldHa1_timeModeCoeff (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (maximalRegularityHomogeneousSolutionFieldTraceScale (I := I) (M := M) a T u₀) i =
      homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i :=
  timeL2OfModes_timeModeCoeff (I := I) (M := M) (σ := a + 1) _
    (summable_homModeCoeff_Ha1 (I := I) (M := M) (a := a) (T := T) hT u₀) i

def maximalRegularityHomogeneousDerivField (a : ℝ) (T : ℝ)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    timeL2 (TensorHs (I := I) (M := M) g r s a) T :=
  timeL2OfModes (I := I) (M := M) (σ := a)
    (fun i => homDerivModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i)

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityHomogeneousDerivField_timeModeCoeff (hT : 0 ≤ T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (maximalRegularityHomogeneousDerivField (I := I) (M := M) a T u₀) i =
      homDerivModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i :=
  timeL2OfModes_timeModeCoeff (I := I) (M := M) (σ := a) _
    (summable_homDerivModeCoeff (I := I) (M := M) (a := a) (T := T) hT u₀) i

def maximalRegularityHomogeneous (a : ℝ) (T : ℝ)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    MaximalRegularitySolutionSpace (I := I) (M := M) (g := g) (r := r) (s := s) a T :=
  TimeSobolev.timeH1.mk
    (tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) u₀)
    (maximalRegularityHomogeneousDerivField (I := I) (M := M) a T u₀)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem maximalRegularityHomogeneous_initial
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    (maximalRegularityHomogeneous (I := I) (M := M) a T u₀).initial =
      tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith) u₀ :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityHomogeneous_trace0
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    TimeSobolev.timeH1.trace0 _ T
        (maximalRegularityHomogeneous (I := I) (M := M) a T u₀) =
      tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith) u₀ :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem maximalRegularityHomogeneous_deriv
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    (maximalRegularityHomogeneous (I := I) (M := M) a T u₀).deriv =
      maximalRegularityHomogeneousDerivField (I := I) (M := M) a T u₀ :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityHomogeneousDerivField_eq_scaleLaplacian (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    maximalRegularityHomogeneousDerivField (I := I) (M := M) a T u₀ =
      timeScaleLaplacian (I := I) (M := M) a
        (maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀) := by
  refine timeModeCoeff_injective (I := I) (M := M) h_compact
    (fun i => ?_)
  rw [maximalRegularityHomogeneousDerivField_timeModeCoeff (I := I) (M := M) (a := a)
      (T := T) hT u₀ i,
    timeModeCoeff_timeScaleLaplacian (I := I) (M := M) (τ := a)
      (maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀) i,
    maximalRegularityHomogeneousSolutionField_timeModeCoeff (I := I) (M := M) (a := a)
      (T := T) hT u₀ i]
  exact homDerivModeCoeff_eq_smul (I := I) (M := M) (a := a) (T := T) u₀ i

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityHomogeneous_timeDeriv_eq (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    TimeSobolev.timeH1.timeDeriv _ T
        (maximalRegularityHomogeneous (I := I) (M := M) a T u₀) =
      timeScaleLaplacian (I := I) (M := M) a
        (maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀) := by
  rw [TimeSobolev.timeH1.timeDeriv_apply, maximalRegularityHomogeneous_deriv (I := I) (M := M)
    (a := a) (T := T) u₀]
  exact maximalRegularityHomogeneousDerivField_eq_scaleLaplacian (I := I) (M := M)
    (h_compact := h_compact) (a := a) (T := T) hT u₀

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDerivField_add (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f f' : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    maximalRegularityDerivField (I := I) (M := M) a hT (f + f') =
      maximalRegularityDerivField (I := I) (M := M) a hT f +
        maximalRegularityDerivField (I := I) (M := M) a hT f' := by
  refine timeModeCoeff_injective (I := I) (M := M) h_compact
    (fun i => ?_)
  rw [maximalRegularityDerivField_timeModeCoeff (I := I) (M := M)
      (h_compact := h_compact) (a := a) hT (f + f') i,
    timeModeCoeff_add (I := I) (M := M),
    maximalRegularityDerivField_timeModeCoeff (I := I) (M := M)
      (h_compact := h_compact) (a := a) hT f i,
    maximalRegularityDerivField_timeModeCoeff (I := I) (M := M)
      (h_compact := h_compact) (a := a) hT f' i]
  rw [derivModeCoeff, derivModeCoeff, derivModeCoeff,
    timeModeCoeff_add (I := I) (M := M), map_add]

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDerivField_smul (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (c : ℝ) (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    maximalRegularityDerivField (I := I) (M := M) a hT (c • f) =
      c • maximalRegularityDerivField (I := I) (M := M) a hT f := by
  refine timeModeCoeff_injective (I := I) (M := M) h_compact
    (fun i => ?_)
  rw [maximalRegularityDerivField_timeModeCoeff (I := I) (M := M)
      (h_compact := h_compact) (a := a) hT (c • f) i,
    timeModeCoeff_smul (I := I) (M := M),
    maximalRegularityDerivField_timeModeCoeff (I := I) (M := M)
      (h_compact := h_compact) (a := a) hT f i]
  rw [derivModeCoeff, derivModeCoeff, timeModeCoeff_smul (I := I) (M := M),
    map_smul]

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_add (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f f' : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    maximalRegularityOp (I := I) (M := M) a hT (f + f') =
      maximalRegularityOp (I := I) (M := M) a hT f +
        maximalRegularityOp (I := I) (M := M) a hT f' := by
  refine TimeSobolev.timeH1.ext ?_ ?_
  · rw [TimeSobolev.timeH1.initial_add]
    change (0 : TensorHs (I := I) (M := M) g r s a) =
      (0 : TensorHs (I := I) (M := M) g r s a) +
        (0 : TensorHs (I := I) (M := M) g r s a)
    rw [add_zero]
  · rw [TimeSobolev.timeH1.deriv_add]
    exact maximalRegularityDerivField_add (I := I) (M := M)
      (h_compact := h_compact) (a := a) hT.le f f'

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_smul (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (c : ℝ) (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    maximalRegularityOp (I := I) (M := M) a hT (c • f) =
      c • maximalRegularityOp (I := I) (M := M) a hT f := by
  refine TimeSobolev.timeH1.ext ?_ ?_
  · rw [TimeSobolev.timeH1.initial_smul]
    change (0 : TensorHs (I := I) (M := M) g r s a) =
      c • (0 : TensorHs (I := I) (M := M) g r s a)
    rw [smul_zero]
  · rw [TimeSobolev.timeH1.deriv_smul]
    exact maximalRegularityDerivField_smul (I := I) (M := M)
      (h_compact := h_compact) (a := a) hT.le c f

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_sub (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (f f' : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    maximalRegularityOp (I := I) (M := M) a hT (f - f') =
      maximalRegularityOp (I := I) (M := M) a hT f -
        maximalRegularityOp (I := I) (M := M) a hT f' := by
  have hadd := maximalRegularityOp_add (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT (f - f') f'
  rw [sub_add_cancel] at hadd
  rw [hadd, add_sub_cancel_right]

def maximalRegularityDuhamelSolutionField (a : ℝ) {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    timeL2 (TensorHs (I := I) (M := M) g r s (a + 2)) T :=
  maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀ +
    maximalRegularitySolutionField (I := I) (M := M) a hT.le gforce

def maximalRegularityDuhamelSolutionFieldHa1 (a : ℝ) {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    timeL2 (TensorHs (I := I) (M := M) g r s (a + 1)) T :=
  maximalRegularityHomogeneousSolutionFieldTraceScale (I := I) (M := M) a T u₀ +
    maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT gforce

def maximalRegularityDuhamelMap (a : ℝ) {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    MaximalRegularitySolutionSpace (I := I) (M := M) (g := g) (r := r) (s := s) a T :=
  maximalRegularityHomogeneous (I := I) (M := M) a T u₀ +
    maximalRegularityOp (I := I) (M := M) a hT gforce

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem maximalRegularityDuhamelMap_initial (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    (maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce).initial =
      tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith) u₀ := by
  rw [maximalRegularityDuhamelMap, TimeSobolev.timeH1.initial_add,
    maximalRegularityHomogeneous_initial (I := I) (M := M) (a := a) (T := T) u₀]
  rw [show (maximalRegularityOp (I := I) (M := M) a hT gforce).initial =
        (0 : TensorHs (I := I) (M := M) g r s a) from rfl, add_zero]

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDuhamelMap_trace0 (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    TimeSobolev.timeH1.trace0 _ T
        (maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce) =
      tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith) u₀ := by
  rw [TimeSobolev.timeH1.trace0_apply]
  exact maximalRegularityDuhamelMap_initial (I := I) (M := M) (a := a) (T := T) hT u₀ gforce

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem maximalRegularityDuhamelMap_deriv (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    (maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce).deriv =
      maximalRegularityHomogeneousDerivField (I := I) (M := M) a T u₀ +
        maximalRegularityDerivField (I := I) (M := M) a hT.le gforce := by
  rw [maximalRegularityDuhamelMap, TimeSobolev.timeH1.deriv_add]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDuhamelMap_timeDeriv_eq (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    TimeSobolev.timeH1.timeDeriv _ T
        (maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce) =
      timeScaleLaplacian (I := I) (M := M) a
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ gforce) +
        gforce := by
  rw [TimeSobolev.timeH1.timeDeriv_apply,
    maximalRegularityDuhamelMap_deriv (I := I) (M := M) (a := a) (T := T) hT u₀ gforce]
  rw [maximalRegularityHomogeneousDerivField_eq_scaleLaplacian (I := I) (M := M)
    (h_compact := h_compact) (a := a) (T := T) hT.le u₀]
  have hsolve := maximalRegularityOp_solves (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT gforce
  rw [maximalRegularityOp_timeDeriv (I := I) (M := M)
    (a := a) hT gforce] at hsolve
  rw [hsolve]
  rw [maximalRegularityDuhamelSolutionField, map_add]
  abel

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDuhamelMap_dist_le (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce gforce' : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce -
        maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce'‖ ≤
      2 * ‖gforce - gforce'‖ := by
  have hdiff : maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce -
        maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce' =
      maximalRegularityOp (I := I) (M := M) a hT
        (gforce - gforce') := by
    rw [maximalRegularityOp_sub (I := I) (M := M)
      (h_compact := h_compact) (a := a) hT gforce gforce']
    change (maximalRegularityHomogeneous (I := I) (M := M) a T u₀ +
          maximalRegularityOp (I := I) (M := M) a hT gforce) -
        (maximalRegularityHomogeneous (I := I) (M := M) a T u₀ +
          maximalRegularityOp (I := I) (M := M) a hT gforce') =
      maximalRegularityOp (I := I) (M := M) a hT gforce -
        maximalRegularityOp (I := I) (M := M) a hT gforce'
    abel
  rw [hdiff]
  exact maximalRegularityOp_norm_le (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT (gforce - gforce')

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDuhamelMap_lipschitzWith (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) :
    LipschitzWith 2 (fun gforce :
        timeL2 (TensorHs (I := I) (M := M) g r s a) T =>
      maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce) := by
  refine LipschitzWith.of_dist_le_mul (fun gforce gforce' => ?_)
  rw [dist_eq_norm, dist_eq_norm]
  have h := maximalRegularityDuhamelMap_dist_le (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT u₀ gforce gforce'
  rw [show ((2 : ℝ≥0) : ℝ) = (2 : ℝ) from by norm_num]
  exact h

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Solution/Space.lean ======
