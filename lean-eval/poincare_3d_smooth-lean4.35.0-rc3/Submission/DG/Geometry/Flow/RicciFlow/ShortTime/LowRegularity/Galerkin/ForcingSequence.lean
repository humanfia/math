-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Galerkin/EigenProjectionDuhamel.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Galerkin/PartialSolutionProjection.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Galerkin/TameSolutionProjection.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Galerkin/ForcingSequence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Intrinsic.HeatSemigroup.Projection.TimeL2EigenProjection
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.Space
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.FixedPoint.TameForcing
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Bounds.Class
import Submission.DG.Analysis.Spectral.Intrinsic.HeatSemigroup.Regularity.Solution

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Galerkin/EigenProjectionDuhamel.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators NNReal
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral hiding TensorEigenIdx
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : SmoothRiemannianMetric I M)

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem spatialProj_coeff (σ : ℝ) (N : ℕ)
    (W : TensorHs (I := I) (M := M) g 0 2 σ)
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) :
    (spatialEigenProj (I := I) (M := M) g σ N W).coeff i =
      if i ∈ eigenIdxFinset (I := I) (M := M) g N then W.coeff i else 0 := by
  rw [spatialEigenProj_apply, finiteEigenComboHs_coeff]

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem spatialProj_idem (σ : ℝ) (N : ℕ)
    (W : TensorHs (I := I) (M := M) g 0 2 σ) :
    spatialEigenProj (I := I) (M := M) g σ N
        (spatialEigenProj (I := I) (M := M) g σ N W) =
      spatialEigenProj (I := I) (M := M) g σ N W := by
  classical
  refine TensorHs.ext (funext fun i => ?_)
  simp only [spatialProj_coeff]
  by_cases hi : i ∈ eigenIdxFinset (I := I) (M := M) g N <;> simp [hi]

omit [BoundarylessManifold I M] in
theorem spatialProj_lip (σ : ℝ) (N : ℕ) :
    LipschitzWith 1 (spatialEigenProj (I := I) (M := M) g σ N) := by
  refine LipschitzWith.of_dist_le_mul (fun W W' => ?_)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_spatialEigenProj_apply_le (I := I) (M := M) g σ N (W - W')

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem timeProj_modeCoeff (σ T : ℝ) (N : ℕ)
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 σ) T)
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) :
    timeModeCoeff (I := I) (M := M)
        (timeL2EigenProj (I := I) (M := M) g σ T N f) i =
      if i ∈ eigenIdxFinset (I := I) (M := M) g N then
        timeModeCoeff (I := I) (M := M) f i else 0 := by
  classical
  have hL := timeModeCoeff_coeFn (I := I) (M := M)
    (timeL2EigenProj (I := I) (M := M) g σ T N f) i
  have hP : ⇑(timeL2EigenProj (I := I) (M := M) g σ T N f) =ᵐ[timeMeasure T]
      fun t => spatialEigenProj (I := I) (M := M) g σ N (f t) :=
    ContinuousLinearMap.coeFn_compLpL _ f
  by_cases hi : i ∈ eigenIdxFinset (I := I) (M := M) g N
  · rw [ite_eq_left hi]
    refine MeasureTheory.Lp.ext ?_
    filter_upwards [hL, hP, timeModeCoeff_coeFn (I := I) (M := M) f i]
      with t h1 h2 h3
    rw [h1, h2, spatialProj_coeff, ite_eq_left hi, h3]
  · rw [ite_eq_right hi]
    refine MeasureTheory.Lp.ext ?_
    filter_upwards [hL, hP, MeasureTheory.Lp.coeFn_zero ℝ 2 (timeMeasure T)]
      with t h1 h2 h3
    rw [h1, h2, spatialProj_coeff, ite_eq_right hi, h3, Pi.zero_apply]

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem proj_solutionModeCoeff {a T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T)
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) :
    solutionModeCoeff (I := I) (M := M) (a := a) hT
        (timeL2EigenProj (I := I) (M := M) g a T N f) i =
      if i ∈ eigenIdxFinset (I := I) (M := M) g N then
        solutionModeCoeff (I := I) (M := M) (a := a) hT f i else 0 := by
  classical
  rw [solutionModeCoeff, timeProj_modeCoeff]
  by_cases hi : i ∈ eigenIdxFinset (I := I) (M := M) g N
  · rw [ite_eq_left hi, ite_eq_left hi, solutionModeCoeff]
  · rw [ite_eq_right hi, ite_eq_right hi, map_zero]

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem proj_derivModeCoeff {a T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T)
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) :
    derivModeCoeff (I := I) (M := M) (a := a) hT
        (timeL2EigenProj (I := I) (M := M) g a T N f) i =
      if i ∈ eigenIdxFinset (I := I) (M := M) g N then
        derivModeCoeff (I := I) (M := M) (a := a) hT f i else 0 := by
  classical
  rw [derivModeCoeff, timeProj_modeCoeff]
  by_cases hi : i ∈ eigenIdxFinset (I := I) (M := M) g N
  · rw [ite_eq_left hi, ite_eq_left hi, derivModeCoeff]
  · rw [ite_eq_right hi, ite_eq_right hi, map_zero]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma homModeCoeFn {a T : ℝ}
    (u₀ : TensorHs (I := I) (M := M) g 0 2 (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) :
    ⇑(homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i) =ᵐ[timeMeasure T]
      fun t => Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
        u₀.coeff i :=
  coeFn_ofContinuousOn _

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem proj_homModeCoeff {a T : ℝ} (N : ℕ)
    (u₀ : TensorHs (I := I) (M := M) g 0 2 (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) :
    homModeCoeff (I := I) (M := M) (a := a) (T := T)
        (spatialEigenProj (I := I) (M := M) g (a + 2) N u₀) i =
      if i ∈ eigenIdxFinset (I := I) (M := M) g N then
        homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i else 0 := by
  classical
  have hL := homModeCoeFn (I := I) (M := M) (a := a) (T := T) g
    (spatialEigenProj (I := I) (M := M) g (a + 2) N u₀) i
  by_cases hi : i ∈ eigenIdxFinset (I := I) (M := M) g N
  · rw [ite_eq_left hi]
    refine MeasureTheory.Lp.ext ?_
    filter_upwards [hL, homModeCoeFn (I := I) (M := M) (a := a) (T := T) g u₀ i]
      with t h1 h2
    rw [h1, h2, spatialProj_coeff, ite_eq_left hi]
  · rw [ite_eq_right hi]
    refine MeasureTheory.Lp.ext ?_
    filter_upwards [hL, MeasureTheory.Lp.coeFn_zero ℝ 2 (timeMeasure T)]
      with t h1 h2
    rw [h1, h2, spatialProj_coeff, ite_eq_right hi, mul_zero, Pi.zero_apply]

omit [BoundarylessManifold I M] in
theorem proj_solutionField_comm {a T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T) :
    maximalRegularitySolutionField (I := I) (M := M) a hT
        (timeL2EigenProj (I := I) (M := M) g a T N f) =
      timeL2EigenProj (I := I) (M := M) g (a + 2) T N
        (maximalRegularitySolutionField (I := I) (M := M) a hT f) := by
  classical
  refine timeModeCoeff_injective (I := I) (M := M) h_compact (fun i => ?_)
  rw [maximalRegularitySolutionField_timeModeCoeff (I := I) (M := M) (a := a) hT
      h_compact (timeL2EigenProj (I := I) (M := M) g a T N f) i,
    proj_solutionModeCoeff (I := I) (M := M) g hT N f i,
    timeProj_modeCoeff (I := I) (M := M) g (a + 2) T N
      (maximalRegularitySolutionField (I := I) (M := M) a hT f) i,
    maximalRegularitySolutionField_timeModeCoeff (I := I) (M := M) (a := a) hT
      h_compact f i]

omit [BoundarylessManifold I M] in
theorem proj_derivField_comm {a T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T) :
    maximalRegularityDerivField (I := I) (M := M) a hT
        (timeL2EigenProj (I := I) (M := M) g a T N f) =
      timeL2EigenProj (I := I) (M := M) g a T N
        (maximalRegularityDerivField (I := I) (M := M) a hT f) := by
  classical
  refine timeModeCoeff_injective (I := I) (M := M) h_compact (fun i => ?_)
  rw [maximalRegularityDerivField_timeModeCoeff (I := I) (M := M) (a := a) hT
      h_compact (timeL2EigenProj (I := I) (M := M) g a T N f) i,
    proj_derivModeCoeff (I := I) (M := M) g hT N f i,
    timeProj_modeCoeff (I := I) (M := M) g a T N
      (maximalRegularityDerivField (I := I) (M := M) a hT f) i,
    maximalRegularityDerivField_timeModeCoeff (I := I) (M := M) (a := a) hT
      h_compact f i]

omit [BoundarylessManifold I M] in
theorem proj_homField_comm {a T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 2))
    (u₀ : TensorHs (I := I) (M := M) g 0 2 (a + 2)) :
    maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T
        (spatialEigenProj (I := I) (M := M) g (a + 2) N u₀) =
      timeL2EigenProj (I := I) (M := M) g (a + 2) T N
        (maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀) := by
  classical
  refine timeModeCoeff_injective (I := I) (M := M) h_compact (fun i => ?_)
  rw [maximalRegularityHomogeneousSolutionField_timeModeCoeff (I := I) (M := M) (a := a) (T := T)
      hT (spatialEigenProj (I := I) (M := M) g (a + 2) N u₀) i,
    proj_homModeCoeff (I := I) (M := M) g N u₀ i,
    timeProj_modeCoeff (I := I) (M := M) g (a + 2) T N
      (maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀) i,
    maximalRegularityHomogeneousSolutionField_timeModeCoeff (I := I) (M := M) (a := a) (T := T)
      hT u₀ i]

omit [BoundarylessManifold I M] in
theorem proj_duhamel_comm {a T : ℝ} (hT : 0 < T) (N : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 2))
    (u₀ : TensorHs (I := I) (M := M) g 0 2 (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T) :
    maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
        (spatialEigenProj (I := I) (M := M) g (a + 2) N u₀)
        (timeL2EigenProj (I := I) (M := M) g a T N f) =
      timeL2EigenProj (I := I) (M := M) g (a + 2) T N
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ f) := by
  rw [maximalRegularityDuhamelSolutionField, maximalRegularityDuhamelSolutionField, map_add,
    proj_homField_comm (I := I) (M := M) g hT.le N h_compact u₀,
    proj_solutionField_comm (I := I) (M := M) g hT.le N h_compact f]

omit [BoundarylessManifold I M] in
theorem projDuhamel_zero {a T : ℝ} (hT : 0 < T) (N : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T) :
    maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
        (0 : TensorHs (I := I) (M := M) g 0 2 (a + 2))
        (timeL2EigenProj (I := I) (M := M) g a T N f) =
      timeL2EigenProj (I := I) (M := M) g (a + 2) T N
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
          (0 : TensorHs (I := I) (M := M) g 0 2 (a + 2)) f) := by
  have h := proj_duhamel_comm (I := I) (M := M) g hT N h_compact
    (0 : TensorHs (I := I) (M := M) g 0 2 (a + 2)) f
  rwa [map_zero] at h

omit [BoundarylessManifold I M] in
theorem proj_maximalRegularityOp_deriv {a T : ℝ} (hT : 0 < T) (N : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T) :
    timeH1.timeDeriv _ T
        (maximalRegularityOp (I := I) (M := M) a hT
          (timeL2EigenProj (I := I) (M := M) g a T N f)) =
      timeL2EigenProj (I := I) (M := M) g a T N
        (timeH1.timeDeriv _ T
          (maximalRegularityOp (I := I) (M := M) a hT f)) := by
  rw [maximalRegularityOp_timeDeriv, maximalRegularityOp_timeDeriv,
    proj_derivField_comm (I := I) (M := M) g hT.le N h_compact f]

omit [BoundarylessManifold I M] in
theorem projSolution_mode_zero {a T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T)
    {i : TensorEigenIdx (I := I) (M := M) g 0 2}
    (hi : i ∉ eigenIdxFinset (I := I) (M := M) g N) :
    timeModeCoeff (I := I) (M := M)
      (maximalRegularitySolutionField (I := I) (M := M) a hT
        (timeL2EigenProj (I := I) (M := M) g a T N f)) i = 0 := by
  rw [maximalRegularitySolutionField_timeModeCoeff (I := I) (M := M) (a := a) hT
      h_compact (timeL2EigenProj (I := I) (M := M) g a T N f) i,
    proj_solutionModeCoeff (I := I) (M := M) g hT N f i, ite_eq_right hi]

omit [BoundarylessManifold I M] in
theorem projSolution_fixed {a T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T) :
    timeL2EigenProj (I := I) (M := M) g (a + 2) T N
        (maximalRegularitySolutionField (I := I) (M := M) a hT
          (timeL2EigenProj (I := I) (M := M) g a T N f)) =
      maximalRegularitySolutionField (I := I) (M := M) a hT
        (timeL2EigenProj (I := I) (M := M) g a T N f) := by
  classical
  refine timeModeCoeff_injective (I := I) (M := M) h_compact (fun i => ?_)
  rw [timeProj_modeCoeff (I := I) (M := M) g (a + 2) T N
      (maximalRegularitySolutionField (I := I) (M := M) a hT
        (timeL2EigenProj (I := I) (M := M) g a T N f)) i]
  by_cases hi : i ∈ eigenIdxFinset (I := I) (M := M) g N
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi,
      projSolution_mode_zero (I := I) (M := M) g hT N h_compact f hi]

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Galerkin/EigenProjectionDuhamel.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Galerkin/PartialSolutionProjection.lean ======
section


noncomputable section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral hiding TensorEigenIdx
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

def projNfun (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (N : ℕ)
    (Nfun : lowerState (I := I) (M := M) g₀ a R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) :
    lowerState (I := I) (M := M) g₀ a R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ) :=
  fun u => spatialEigenProj (I := I) (M := M) g₀ (a : ℝ) N (Nfun u)

omit [BoundarylessManifold I M] in
theorem projN_lip (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (N : ℕ)
    {L : ℝ≥0}
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hLip : LipschitzWith L Nfun) :
    LipschitzWith L (projNfun (I := I) (M := M) g₀ a N Nfun) := by
  change LipschitzWith L
    ((spatialEigenProj (I := I) (M := M) g₀ (a : ℝ) N) ∘ Nfun)
  simpa only [one_mul] using
    (spatialProj_lip (I := I) (M := M) g₀ (a : ℝ) N).comp hLip

omit [BoundarylessManifold I M] in
theorem projN_zero (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R D : ℝ}
    (hR : 0 ≤ R) (N : ℕ)
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hzero : ‖Nfun ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ a hR⟩‖ ≤ D) :
    ‖projNfun (I := I) (M := M) g₀ a N Nfun
        ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ a hR⟩‖ ≤ D :=
  le_trans (norm_spatialEigenProj_apply_le (I := I) (M := M) g₀ (a : ℝ) N _)
    hzero

omit [BoundarylessManifold I M] in
theorem projN_single (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (N : ℕ)
    {C₁ C₂ : ℝ≥0}
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hsingle : ∀ u u' : lowerState (I := I) (M := M) g₀ a R,
      ‖Nfun u - Nfun u'‖ ≤
        (C₁ : ℝ) *
            max ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u : _)‖
                ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u' : _)‖ *
              ‖(u : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) - (u' : _)‖ +
          (C₂ : ℝ) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖) :
    ∀ u u' : lowerState (I := I) (M := M) g₀ a R,
      ‖projNfun (I := I) (M := M) g₀ a N Nfun u -
          projNfun (I := I) (M := M) g₀ a N Nfun u'‖ ≤
        (C₁ : ℝ) *
            max ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u : _)‖
                ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u' : _)‖ *
              ‖(u : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) - (u' : _)‖ +
          (C₂ : ℝ) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖ := by
  intro u u'
  calc ‖projNfun (I := I) (M := M) g₀ a N Nfun u -
        projNfun (I := I) (M := M) g₀ a N Nfun u'‖
      = ‖spatialEigenProj (I := I) (M := M) g₀ (a : ℝ) N (Nfun u - Nfun u')‖ := by
        simp only [projNfun, map_sub]
    _ ≤ ‖Nfun u - Nfun u'‖ :=
        norm_spatialEigenProj_apply_le (I := I) (M := M) g₀ (a : ℝ) N _
    _ ≤ _ := hsingle u u'

omit [BoundarylessManifold I M] in
theorem exists_projected_partial_solution
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (hR : 0 < R) (N : ℕ)
    {L : ℝ≥0}
    (Nfun : lowerState (I := I) (M := M) g₀ a R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ))
    (hLip : LipschitzWith L Nfun)
    (C₁ C₂ : ℝ≥0) (D : ℝ) (hD : 0 ≤ D)
    (hzero : ‖Nfun ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ a hR.le⟩‖ ≤ D)
    (hsmall : (C₁ : ℝ) * R ≤ 1 / 8)
    (hsingle : ∀ u u' : lowerState (I := I) (M := M) g₀ a R,
      ‖Nfun u - Nfun u'‖ ≤
        (C₁ : ℝ) *
            max ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u : _)‖
                ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u' : _)‖ *
              ‖(u : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) - (u' : _)‖ +
          (C₂ : ℝ) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖) :
    ∃ T₀ : ℝ,
      T₀ = min 1 (min (1 / (64 * ((C₂ : ℝ) + 1) ^ 2))
        (((R / 4) / (2 * (D + 1))) ^ 2)) ∧
      0 < T₀ ∧ ∀ {T : ℝ} (hT : 0 < T) (_hTT₀ : T ≤ T₀),
      ∃ (u : MaximalRegularitySolutionSpace (I := I) (M := M) (a : ℝ) T)
        (gforce : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T),
        let field := maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) gforce
        u = maximalRegularityDuhamelMap (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) gforce ∧
          (∀ᵐ t ∂(timeMeasure T),
            field t ∈ lowerState (I := I) (M := M) g₀ a R) ∧
          gforce =ᵐ[timeMeasure T]
            (fun t => projNfun (I := I) (M := M) g₀ a N Nfun (aeSetLift
              (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le) field t)) ∧
          timeH1.trace0 _ T u = 0 ∧
          timeH1.timeDeriv _ T u =
            timeScaleLaplacian (I := I) (M := M) (a : ℝ) field + gforce ∧
          ‖gforce‖ ≤ R / 4 :=
  partial_solution_const (I := I) (M := M) g₀ a hR
    (projNfun (I := I) (M := M) g₀ a N Nfun)
    (projN_lip (I := I) (M := M) g₀ a N hLip) C₁ C₂ D hD
    (projN_zero (I := I) (M := M) g₀ a hR.le N hzero) hsmall
    (projN_single (I := I) (M := M) g₀ a N hsingle)

omit [BoundarylessManifold I M] in
theorem projN_nemytskii (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (N : ℕ) {L : ℝ≥0} {T : ℝ}
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hLip : LipschitzWith L Nfun)
    (f : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) T)
    (hf : ∀ᵐ t ∂(timeMeasure T), f t ∈ lowerState (I := I) (M := M) g₀ a R) :
    nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR)
        (projN_lip (I := I) (M := M) g₀ a N hLip) f hf =
      timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N
        (nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR) hLip f hf) := by
  refine MeasureTheory.Lp.ext ?_
  have hL := nemytskiiOn_coeFn (zero_mem_lowerState (I := I) (M := M) g₀ a hR)
    (projN_lip (I := I) (M := M) g₀ a N hLip) f hf
  have hN := nemytskiiOn_coeFn (zero_mem_lowerState (I := I) (M := M) g₀ a hR)
    hLip f hf
  have hP : ⇑(timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N
        (nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR) hLip f hf))
      =ᵐ[timeMeasure T] fun t => spatialEigenProj (I := I) (M := M) g₀ (a : ℝ) N
        ((nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR)
          hLip f hf) t) :=
    ContinuousLinearMap.coeFn_compLpL _ _
  filter_upwards [hL, hP, hN] with t h1 h2 h3
  rw [h1, h2, h3, projNfun]

private lemma lamHalf {C₁ C₂ : ℝ≥0} {R T : ℝ} (hR : 0 ≤ R)
    (hsmall : (C₁ : ℝ) * R ≤ 1 / 8) (hT1 : T ≤ 1)
    (hTlo : T ≤ 1 / (64 * ((C₂ : ℝ) + 1) ^ 2)) :
    (C₁ : ℝ) * R * (1 + T) + (C₂ : ℝ) * (2 * Real.sqrt T) ≤ 1 / 2 := by
  have harm1 : (C₁ : ℝ) * R * (1 + T) ≤ 1 / 4 := by
    have hCRnn : 0 ≤ (C₁ : ℝ) * R := mul_nonneg C₁.coe_nonneg hR
    calc
      (C₁ : ℝ) * R * (1 + T) ≤ (C₁ : ℝ) * R * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hCRnn
      _ ≤ (1 / 8 : ℝ) * 2 := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = 1 / 4 := by norm_num
  have hsqrtT : Real.sqrt T ≤ 1 / (8 * ((C₂ : ℝ) + 1)) := by
    rw [show (1 : ℝ) / (8 * ((C₂ : ℝ) + 1)) =
      Real.sqrt ((1 / (8 * ((C₂ : ℝ) + 1))) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt (le_trans hTlo ?_)
    rw [div_pow, one_pow, mul_pow]
    norm_num
  have harm2 : (C₂ : ℝ) * (2 * Real.sqrt T) ≤ 1 / 4 := by
    calc
      (C₂ : ℝ) * (2 * Real.sqrt T) = 2 * (C₂ : ℝ) * Real.sqrt T := by ring
      _ ≤ 2 * (C₂ : ℝ) * (1 / (8 * ((C₂ : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hsqrtT (by positivity)
      _ = (C₂ : ℝ) / ((C₂ : ℝ) + 1) * (1 / 4) := by field_simp; ring
      _ ≤ 1 / 4 := by
        have hfrac : (C₂ : ℝ) / ((C₂ : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [C₂.coe_nonneg]
        nlinarith only [hfrac,
          div_nonneg C₂.coe_nonneg (by positivity : (0 : ℝ) ≤ (C₂ : ℝ) + 1)]
  linarith

omit [BoundarylessManifold I M] in
theorem forceMap_dist_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {L C₁ C₂ : ℝ≥0}
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hLip : LipschitzWith L Nfun)
    (hsingle : ∀ u u' : lowerState (I := I) (M := M) g₀ a R,
      ‖Nfun u - Nfun u'‖ ≤
        (C₁ : ℝ) *
            max ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u : _)‖
                ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u' : _)‖ *
              ‖(u : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) - (u' : _)‖ +
          (C₂ : ℝ) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (F F' : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (hF : ∀ᵐ t ∂(timeMeasure T),
      maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F t ∈
        lowerState (I := I) (M := M) g₀ a R)
    (hF' : ∀ᵐ t ∂(timeMeasure T),
      maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F' t ∈
        lowerState (I := I) (M := M) g₀ a R) :
    ‖nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR) hLip
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F) hF -
        nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR) hLip
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F') hF'‖ ≤
      ((C₁ : ℝ) * R * (1 + T) + (C₂ : ℝ) * (2 * Real.sqrt T)) * ‖F - F'‖ := by
  have h_compact := tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2
  have hfield_dist :
      ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F -
          maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F'‖ ≤
        (1 + T) * ‖F - F'‖ :=
    maximalRegularityDuhamelSolutionField_dist_le (I := I) (M := M) (h_compact := h_compact)
      (a := (a : ℝ)) hT
      (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F F'
  have hincl_dist :
      ‖timeL2Inclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
              (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F -
            maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
              (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F')‖ ≤
        2 * Real.sqrt T * ‖F - F'‖ := by
    rw [map_sub,
      timeL2Inclusion_maximalRegularityDuhamelSolutionField (I := I) (M := M) hT
        hT1
        (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F,
      timeL2Inclusion_maximalRegularityDuhamelSolutionField (I := I) (M := M) hT hT1
        (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F']
    exact maximalRegularityDuhamelSolutionFieldHa1_dist_le (I := I) (M := M)
      (h_compact := h_compact) (a := (a : ℝ)) hT hT1
      (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F F'
  calc
    ‖nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR) hLip
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F) hF -
        nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR) hLip
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F') hF'‖ ≤
        (C₁ : ℝ) * R *
            ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
                (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F -
              maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
                (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F'‖ +
          (C₂ : ℝ) *
            ‖timeL2Inclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith)
              (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
                  (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F -
                maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
                  (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F')‖ :=
      nemytskiiOn_mixed (I := I) (M := M) g₀ a hR hLip hsingle _ _ hF hF'
    _ ≤ (C₁ : ℝ) * R * ((1 + T) * ‖F - F'‖) +
          (C₂ : ℝ) * (2 * Real.sqrt T * ‖F - F'‖) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hfield_dist
            (mul_nonneg C₁.coe_nonneg hR))
          (mul_le_mul_of_nonneg_left hincl_dist C₂.coe_nonneg)
    _ = ((C₁ : ℝ) * R * (1 + T) + (C₂ : ℝ) * (2 * Real.sqrt T)) * ‖F - F'‖ := by
        ring

omit [BoundarylessManifold I M] in
theorem projFix_dist_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (hR : 0 < R) (N : ℕ)
    {L C₁ C₂ : ℝ≥0}
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hLip : LipschitzWith L Nfun)
    (hsingle : ∀ u u' : lowerState (I := I) (M := M) g₀ a R,
      ‖Nfun u - Nfun u'‖ ≤
        (C₁ : ℝ) *
            max ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u : _)‖
                ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u' : _)‖ *
              ‖(u : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) - (u' : _)‖ +
          (C₂ : ℝ) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖)
    (hsmall : (C₁ : ℝ) * R ≤ 1 / 8)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hTlo : T ≤ 1 / (64 * ((C₂ : ℝ) + 1) ^ 2))
    (fstar fN : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (hsB : ‖fstar‖ ≤ R / 4) (hNB : ‖fN‖ ≤ R / 4)
    (hsE : ⇑fstar =ᵐ[timeMeasure T] fun t =>
      Nfun (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fstar) t))
    (hNE : ⇑fN =ᵐ[timeMeasure T] fun t =>
      projNfun (I := I) (M := M) g₀ a N Nfun
        (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fN) t)) :
    ‖fN - fstar‖ ≤
      (1 - ((C₁ : ℝ) * R * (1 + T) + (C₂ : ℝ) * (2 * Real.sqrt T)))⁻¹ *
        ‖timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N fstar - fstar‖ := by
  have h2R : 2 * (R / 4) ≤ R := by linarith
  have hSs := field_mem_lower (I := I) (M := M) g₀ a hT hT1 h2R fstar hsB
  have hSN := field_mem_lower (I := I) (M := M) g₀ a hT hT1 h2R fN hNB
  have hstarFix :
      nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le) hLip
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fstar) hSs =
        fstar :=
    MeasureTheory.Lp.ext
      ((nemytskiiOn_coeFn (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
        hLip _ hSs).trans hsE.symm)
  have hNfix :
      nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
          (projN_lip (I := I) (M := M) g₀ a N hLip)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fN) hSN =
        fN :=
    MeasureTheory.Lp.ext
      ((nemytskiiOn_coeFn (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
        (projN_lip (I := I) (M := M) g₀ a N hLip) _ hSN).trans hNE.symm)
  have hbridge :
      nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
          (projN_lip (I := I) (M := M) g₀ a N hLip)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fstar) hSs =
        timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N fstar := by
    rw [projN_nemytskii (I := I) (M := M) g₀ a hR.le N hLip _ hSs, hstarFix]
  have hcontr := forceMap_dist_le (I := I) (M := M) g₀ a hR.le
    (projN_lip (I := I) (M := M) g₀ a N hLip)
    (projN_single (I := I) (M := M) g₀ a N hsingle) hT hT1 fN fstar hSN hSs
  rw [hNfix, hbridge] at hcontr
  have hΛ := lamHalf (C₁ := C₁) (C₂ := C₂) (R := R) (T := T) hR.le hsmall hT1 hTlo
  have hΛ0 : (0 : ℝ) ≤ (C₁ : ℝ) * R * (1 + T) + (C₂ : ℝ) * (2 * Real.sqrt T) := by
    have := Real.sqrt_nonneg T
    have h1 : (0 : ℝ) ≤ (C₁ : ℝ) * R * (1 + T) := by
      have : (0 : ℝ) ≤ (C₁ : ℝ) * R := mul_nonneg C₁.coe_nonneg hR.le
      exact mul_nonneg this (add_nonneg zero_le_one hT.le)
    have h2 : (0 : ℝ) ≤ (C₂ : ℝ) * (2 * Real.sqrt T) := by positivity
    linarith
  have htri : ‖fN - fstar‖ ≤
      ‖fN - timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N fstar‖ +
        ‖timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N fstar - fstar‖ := by
    calc ‖fN - fstar‖
        = ‖(fN - timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N fstar) +
            (timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N fstar - fstar)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have hpos : (0 : ℝ) <
      1 - ((C₁ : ℝ) * R * (1 + T) + (C₂ : ℝ) * (2 * Real.sqrt T)) := by linarith
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  nlinarith only [htri, hcontr, norm_nonneg (fN - fstar)]

omit [BoundarylessManifold I M] in
theorem projFix_le_two
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (hR : 0 < R) (N : ℕ)
    {L C₁ C₂ : ℝ≥0}
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hLip : LipschitzWith L Nfun)
    (hsingle : ∀ u u' : lowerState (I := I) (M := M) g₀ a R,
      ‖Nfun u - Nfun u'‖ ≤
        (C₁ : ℝ) *
            max ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u : _)‖
                ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u' : _)‖ *
              ‖(u : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) - (u' : _)‖ +
          (C₂ : ℝ) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖)
    (hsmall : (C₁ : ℝ) * R ≤ 1 / 8)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hTlo : T ≤ 1 / (64 * ((C₂ : ℝ) + 1) ^ 2))
    (fstar fN : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (hsB : ‖fstar‖ ≤ R / 4) (hNB : ‖fN‖ ≤ R / 4)
    (hsE : ⇑fstar =ᵐ[timeMeasure T] fun t =>
      Nfun (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fstar) t))
    (hNE : ⇑fN =ᵐ[timeMeasure T] fun t =>
      projNfun (I := I) (M := M) g₀ a N Nfun
        (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fN) t)) :
    ‖fN - fstar‖ ≤
      2 * ‖timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N fstar - fstar‖ := by
  refine (projFix_dist_le (I := I) (M := M) g₀ a hR N hLip hsingle hsmall hT hT1
    hTlo fstar fN hsB hNB hsE hNE).trans ?_
  have hΛ := lamHalf (C₁ := C₁) (C₂ := C₂) (R := R) (T := T) hR.le hsmall hT1 hTlo
  have hpos : (0 : ℝ) <
      1 - ((C₁ : ℝ) * R * (1 + T) + (C₂ : ℝ) * (2 * Real.sqrt T)) := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [inv_le_comm₀ hpos (by norm_num)]
  linarith

omit [BoundarylessManifold I M] in
theorem projFix_tendsto (g₀ : SmoothRiemannianMetric I M) {σ T K : ℝ}
    (fstar : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 σ) T)
    (f : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 σ) T)
    (hK : ∀ N, ‖f N - fstar‖ ≤
      K * ‖timeL2EigenProj (I := I) (M := M) g₀ σ T N fstar - fstar‖) :
    Tendsto f atTop (𝓝 fstar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) hK ?_
  have h0 : Tendsto
      (fun N => ‖timeL2EigenProj (I := I) (M := M) g₀ σ T N fstar - fstar‖)
      atTop (𝓝 0) := by
    rw [← tendsto_iff_norm_sub_tendsto_zero]
    exact timeL2EigenProj_tendsto (I := I) (M := M) g₀ σ T fstar
  simpa using h0.const_mul K

omit [BoundarylessManifold I M] in
theorem projField_tendsto (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {T : ℝ}
    (hT : 0 < T)
    (f : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (fstar : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (hf : Tendsto f atTop (𝓝 fstar)) :
    Tendsto (fun N => maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
        (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) (f N)) atTop
      (𝓝 (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
        (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fstar)) := by
  have h_compact := tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2
  rw [tendsto_iff_norm_sub_tendsto_zero] at hf ⊢
  refine squeeze_zero (fun N => norm_nonneg _) (fun N =>
    maximalRegularityDuhamelSolutionField_dist_le (I := I) (M := M) (h_compact := h_compact)
      (a := (a : ℝ)) hT
      (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) (f N) fstar) ?_
  simpa using hf.const_mul (1 + T)

omit [BoundarylessManifold I M] in
theorem projForce_fixed (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R T : ℝ}
    (N : ℕ)
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (gforce : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (u : ℝ → lowerState (I := I) (M := M) g₀ a R)
    (hg : ⇑gforce =ᵐ[timeMeasure T]
      fun t => projNfun (I := I) (M := M) g₀ a N Nfun (u t)) :
    timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N gforce = gforce := by
  refine MeasureTheory.Lp.ext ?_
  have hP : ⇑(timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N gforce)
      =ᵐ[timeMeasure T] fun t =>
        spatialEigenProj (I := I) (M := M) g₀ (a : ℝ) N (gforce t) :=
    ContinuousLinearMap.coeFn_compLpL _ _
  filter_upwards [hP, hg] with t h1 h2
  rw [h1, h2]
  simp only [projNfun]
  exact spatialProj_idem (I := I) (M := M) g₀ (a : ℝ) N _

omit [BoundarylessManifold I M] in
theorem projField_fixed (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R T : ℝ}
    (hT : 0 < T) (N : ℕ)
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (gforce : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (u : ℝ → lowerState (I := I) (M := M) g₀ a R)
    (hg : ⇑gforce =ᵐ[timeMeasure T]
      fun t => projNfun (I := I) (M := M) g₀ a N Nfun (u t)) :
    timeL2EigenProj (I := I) (M := M) g₀ ((a : ℝ) + 2) T N
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) gforce) =
      maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
        (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) gforce := by
  have h_compact := tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2
  have hfix := projForce_fixed (I := I) (M := M) g₀ a N gforce u hg
  have h := projDuhamel_zero (I := I) (M := M) g₀ hT N h_compact gforce
  rw [hfix] at h
  exact h.symm

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Galerkin/PartialSolutionProjection.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Galerkin/TameSolutionProjection.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral hiding TensorEigenIdx
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
theorem projN_cont (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (N : ℕ)
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hcont : Continuous Nfun) :
    Continuous (projNfun (I := I) (M := M) g₀ a N Nfun) := by
  have h := (spatialProj_lip (I := I) (M := M) g₀ (a : ℝ) N).continuous.comp hcont
  change Continuous
    ((spatialEigenProj (I := I) (M := M) g₀ (a : ℝ) N) ∘ Nfun)
  exact h

omit [BoundarylessManifold I M] in
theorem projN_tame (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (N : ℕ)
    {A B C : ℝ≥0}
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hsingle : ∀ u u' : lowerState (I := I) (M := M) g₀ a R,
      ‖Nfun u - Nfun u'‖ ≤
        (A : ℝ) * R *
            ‖(u : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) - (u' : _)‖ +
          (B : ℝ) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖ +
          (C : ℝ) *
              (‖(u : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖ +
                ‖(u' : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖) :
    ∀ u u' : lowerState (I := I) (M := M) g₀ a R,
      ‖projNfun (I := I) (M := M) g₀ a N Nfun u -
          projNfun (I := I) (M := M) g₀ a N Nfun u'‖ ≤
        (A : ℝ) * R *
            ‖(u : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) - (u' : _)‖ +
          (B : ℝ) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖ +
          (C : ℝ) *
              (‖(u : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖ +
                ‖(u' : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖ := by
  intro u u'
  calc ‖projNfun (I := I) (M := M) g₀ a N Nfun u -
        projNfun (I := I) (M := M) g₀ a N Nfun u'‖
      = ‖spatialEigenProj (I := I) (M := M) g₀ (a : ℝ) N (Nfun u - Nfun u')‖ := by
        simp only [projNfun, map_sub]
    _ ≤ ‖Nfun u - Nfun u'‖ :=
        norm_spatialEigenProj_apply_le (I := I) (M := M) g₀ (a : ℝ) N _
    _ ≤ _ := hsingle u u'

omit [BoundarylessManifold I M] in
theorem exists_tame_projected_partial_solution
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (hR : 0 < R) (N : ℕ)
    (Nfun : lowerState (I := I) (M := M) g₀ a R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ))
    (hcont : Continuous Nfun)
    (A B C : ℝ≥0) (D : ℝ) (hD : 0 ≤ D)
    (hzero : ‖Nfun ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ a hR.le⟩‖ ≤ D)
    (hsmallA : (A : ℝ) * R ≤ 1 / 16)
    (hsmallC : (C : ℝ) * R ≤ 1 / 16)
    (hsingle : ∀ u u' : lowerState (I := I) (M := M) g₀ a R,
      ‖Nfun u - Nfun u'‖ ≤
        (A : ℝ) * R *
            ‖(u : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) - (u' : _)‖ +
          (B : ℝ) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖ +
          (C : ℝ) *
              (‖(u : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖ +
                ‖(u' : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖) :
    ∃ T₀ : ℝ,
      T₀ = min 1 (min (1 / (64 * ((B : ℝ) + 1) ^ 2))
        (((R / 4) / (2 * (D + 1))) ^ 2)) ∧
      0 < T₀ ∧ ∀ {T : ℝ} (hT : 0 < T) (_hTT₀ : T ≤ T₀),
      ∃ (u : MaximalRegularitySolutionSpace (I := I) (M := M) (a : ℝ) T)
        (gforce : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T),
        let field := maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) gforce
        u = maximalRegularityDuhamelMap (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) gforce ∧
          (∀ᵐ t ∂(timeMeasure T),
            field t ∈ lowerState (I := I) (M := M) g₀ a R) ∧
          gforce =ᵐ[timeMeasure T]
            (fun t => projNfun (I := I) (M := M) g₀ a N Nfun (aeSetLift
              (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le) field t)) ∧
          timeH1.trace0 _ T u = 0 ∧
          timeH1.timeDeriv _ T u =
            timeScaleLaplacian (I := I) (M := M) (a : ℝ) field + gforce ∧
          ‖gforce‖ ≤ R / 4 :=
  partial_solution_tame (I := I) (M := M) g₀ a hR
    (projNfun (I := I) (M := M) g₀ a N Nfun)
    (projN_cont (I := I) (M := M) g₀ a N hcont) A B C D hD
    (projN_zero (I := I) (M := M) g₀ a hR.le N hzero) hsmallA hsmallC
    (projN_tame (I := I) (M := M) g₀ a N hsingle)

omit [BoundarylessManifold I M] in
theorem projN_nemytskiiTame (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (N : ℕ) {A B C : ℝ≥0} {T : ℝ}
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hcont : Continuous Nfun)
    (hsingle : ∀ u u' : lowerState (I := I) (M := M) g₀ a R,
      ‖Nfun u - Nfun u'‖ ≤
        (A : ℝ) * R *
            ‖(u : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) - (u' : _)‖ +
          (B : ℝ) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖ +
          (C : ℝ) *
              (‖(u : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖ +
                ‖(u' : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖)
    (f : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) T)
    (hf : ∀ᵐ t ∂(timeMeasure T), f t ∈ lowerState (I := I) (M := M) g₀ a R) :
    nemytskiiTame (I := I) (M := M) g₀ a hR
        (projN_cont (I := I) (M := M) g₀ a N hcont)
        (projN_tame (I := I) (M := M) g₀ a N hsingle) f hf =
      timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N
        (nemytskiiTame (I := I) (M := M) g₀ a hR hcont hsingle f hf) := by
  refine MeasureTheory.Lp.ext ?_
  have hL := nemytskiiTame_coeFn (I := I) (M := M) g₀ a hR
    (projN_cont (I := I) (M := M) g₀ a N hcont)
    (projN_tame (I := I) (M := M) g₀ a N hsingle) f hf
  have hN := nemytskiiTame_coeFn (I := I) (M := M) g₀ a hR hcont hsingle f hf
  have hP : ⇑(timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N
        (nemytskiiTame (I := I) (M := M) g₀ a hR hcont hsingle f hf))
      =ᵐ[timeMeasure T] fun t => spatialEigenProj (I := I) (M := M) g₀ (a : ℝ) N
        ((nemytskiiTame (I := I) (M := M) g₀ a hR hcont hsingle f hf) t) :=
    ContinuousLinearMap.coeFn_compLpL _ _
  filter_upwards [hL, hP, hN] with t h1 h2 h3
  rw [h1, h2, h3, projNfun]

private lemma lamHalfTame {A B C : ℝ≥0} {R T : ℝ} (hR : 0 ≤ R)
    (hsmallA : (A : ℝ) * R ≤ 1 / 16) (hsmallC : (C : ℝ) * R ≤ 1 / 16)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hTlo : T ≤ 1 / (64 * ((B : ℝ) + 1) ^ 2)) :
    (A : ℝ) * R * (1 + T) + (B : ℝ) * (2 * Real.sqrt T) +
        2 * (C : ℝ) * (R / 4) * Real.sqrt (1 + T) * (1 + T) ≤ 1 / 2 := by
  have h1T : (1 : ℝ) + T ≤ 2 := by linarith
  have hsqrt1T : Real.sqrt (1 + T) ≤ 2 := by
    have hsq : Real.sqrt (1 + T) ≤ 1 + T := by
      calc
        Real.sqrt (1 + T) ≤ Real.sqrt ((1 + T) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 + T)])
        _ = 1 + T := Real.sqrt_sq (by linarith)
    linarith
  have harm1 : (A : ℝ) * R * (1 + T) ≤ 1 / 8 := by
    have hARnn : 0 ≤ (A : ℝ) * R := mul_nonneg A.coe_nonneg hR
    calc
      (A : ℝ) * R * (1 + T) ≤ (A : ℝ) * R * 2 :=
        mul_le_mul_of_nonneg_left h1T hARnn
      _ ≤ (1 / 16 : ℝ) * 2 := mul_le_mul_of_nonneg_right hsmallA (by positivity)
      _ = 1 / 8 := by norm_num
  have hsqrtT : Real.sqrt T ≤ 1 / (8 * ((B : ℝ) + 1)) := by
    rw [show (1 : ℝ) / (8 * ((B : ℝ) + 1)) =
      Real.sqrt ((1 / (8 * ((B : ℝ) + 1))) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt (le_trans hTlo ?_)
    rw [div_pow, one_pow, mul_pow]
    norm_num
  have harm2 : (B : ℝ) * (2 * Real.sqrt T) ≤ 1 / 4 := by
    calc
      (B : ℝ) * (2 * Real.sqrt T) = 2 * (B : ℝ) * Real.sqrt T := by ring
      _ ≤ 2 * (B : ℝ) * (1 / (8 * ((B : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hsqrtT (by positivity)
      _ = (B : ℝ) / ((B : ℝ) + 1) * (1 / 4) := by
        field_simp
        ring
      _ ≤ 1 / 4 := by
        have hfrac : (B : ℝ) / ((B : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [B.coe_nonneg]
        nlinarith [hfrac,
          div_nonneg B.coe_nonneg (by positivity : (0 : ℝ) ≤ (B : ℝ) + 1)]
  have harm3 :
      2 * (C : ℝ) * (R / 4) * Real.sqrt (1 + T) * (1 + T) ≤ 1 / 8 := by
    calc
      2 * (C : ℝ) * (R / 4) * Real.sqrt (1 + T) * (1 + T) ≤
          2 * (C : ℝ) * (R / 4) * 2 * 2 := by
        gcongr
      _ = 2 * ((C : ℝ) * R) := by ring
      _ ≤ 2 * (1 / 16 : ℝ) := mul_le_mul_of_nonneg_left hsmallC (by positivity)
      _ = 1 / 8 := by norm_num
  linarith

omit [BoundarylessManifold I M] in
theorem projFixTame_dist_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (hR : 0 < R) (N : ℕ)
    {A B C : ℝ≥0}
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hcont : Continuous Nfun)
    (hsingle : ∀ u u' : lowerState (I := I) (M := M) g₀ a R,
      ‖Nfun u - Nfun u'‖ ≤
        (A : ℝ) * R *
            ‖(u : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) - (u' : _)‖ +
          (B : ℝ) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖ +
          (C : ℝ) *
              (‖(u : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖ +
                ‖(u' : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖)
    (hsmallA : (A : ℝ) * R ≤ 1 / 16) (hsmallC : (C : ℝ) * R ≤ 1 / 16)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hTlo : T ≤ 1 / (64 * ((B : ℝ) + 1) ^ 2))
    (fstar fN : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (hsB : ‖fstar‖ ≤ R / 4) (hNB : ‖fN‖ ≤ R / 4)
    (hsE : ⇑fstar =ᵐ[timeMeasure T] fun t =>
      Nfun (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fstar) t))
    (hNE : ⇑fN =ᵐ[timeMeasure T] fun t =>
      projNfun (I := I) (M := M) g₀ a N Nfun
        (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fN) t)) :
    ‖fN - fstar‖ ≤
      (1 - ((A : ℝ) * R * (1 + T) + (B : ℝ) * (2 * Real.sqrt T) +
          2 * (C : ℝ) * (R / 4) * Real.sqrt (1 + T) * (1 + T)))⁻¹ *
        ‖timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N fstar - fstar‖ := by
  have h2R : 2 * (R / 4) ≤ R := by linarith
  have hSs := field_mem_lower (I := I) (M := M) g₀ a hT hT1 h2R fstar hsB
  have hSN := field_mem_lower (I := I) (M := M) g₀ a hT hT1 h2R fN hNB
  have hstarFix :
      nemytskiiTame (I := I) (M := M) g₀ a hR.le hcont hsingle
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fstar) hSs =
        fstar :=
    MeasureTheory.Lp.ext
      ((nemytskiiTame_coeFn (I := I) (M := M) g₀ a hR.le hcont hsingle _ hSs).trans
        hsE.symm)
  have hNfix :
      nemytskiiTame (I := I) (M := M) g₀ a hR.le
          (projN_cont (I := I) (M := M) g₀ a N hcont)
          (projN_tame (I := I) (M := M) g₀ a N hsingle)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fN) hSN =
        fN :=
    MeasureTheory.Lp.ext
      ((nemytskiiTame_coeFn (I := I) (M := M) g₀ a hR.le
        (projN_cont (I := I) (M := M) g₀ a N hcont)
        (projN_tame (I := I) (M := M) g₀ a N hsingle) _ hSN).trans hNE.symm)
  have hbridge :
      nemytskiiTame (I := I) (M := M) g₀ a hR.le
          (projN_cont (I := I) (M := M) g₀ a N hcont)
          (projN_tame (I := I) (M := M) g₀ a N hsingle)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fstar) hSs =
        timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N fstar := by
    rw [projN_nemytskiiTame (I := I) (M := M) g₀ a hR.le N hcont hsingle _ hSs,
      hstarFix]
  have hcontr := tameMap_dist_le (I := I) (M := M) g₀ a hR.le
    (projN_cont (I := I) (M := M) g₀ a N hcont)
    (projN_tame (I := I) (M := M) g₀ a N hsingle) hT hT1 fN fstar hNB hsB hSN hSs
  rw [hNfix, hbridge] at hcontr
  have hΛ := lamHalfTame (A := A) (B := B) (C := C) (R := R) (T := T) hR.le
    hsmallA hsmallC hT.le hT1 hTlo
  have hΛ0 : (0 : ℝ) ≤ (A : ℝ) * R * (1 + T) + (B : ℝ) * (2 * Real.sqrt T) +
      2 * (C : ℝ) * (R / 4) * Real.sqrt (1 + T) * (1 + T) := by
    have hs := Real.sqrt_nonneg T
    have hs1 := Real.sqrt_nonneg (1 + T)
    have h1 : (0 : ℝ) ≤ (A : ℝ) * R * (1 + T) := by
      have hAR : (0 : ℝ) ≤ (A : ℝ) * R := mul_nonneg A.coe_nonneg hR.le
      nlinarith [hT.le]
    have h2 : (0 : ℝ) ≤ (B : ℝ) * (2 * Real.sqrt T) := by positivity
    have h3 : (0 : ℝ) ≤ 2 * (C : ℝ) * (R / 4) * Real.sqrt (1 + T) * (1 + T) := by
      have hCR : (0 : ℝ) ≤ 2 * (C : ℝ) * (R / 4) := by positivity
      have h1T : (0 : ℝ) ≤ 1 + T := by linarith [hT.le]
      exact mul_nonneg (mul_nonneg hCR hs1) h1T
    linarith
  have htri : ‖fN - fstar‖ ≤
      ‖fN - timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N fstar‖ +
        ‖timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N fstar - fstar‖ := by
    calc ‖fN - fstar‖
        = ‖(fN - timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N fstar) +
            (timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N fstar - fstar)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have hpos : (0 : ℝ) <
      1 - ((A : ℝ) * R * (1 + T) + (B : ℝ) * (2 * Real.sqrt T) +
        2 * (C : ℝ) * (R / 4) * Real.sqrt (1 + T) * (1 + T)) := by linarith
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  nlinarith only [hΛ, htri, hcontr, norm_nonneg (fN - fstar)]

omit [BoundarylessManifold I M] in
theorem projFixTame_le_two
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (hR : 0 < R) (N : ℕ)
    {A B C : ℝ≥0}
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hcont : Continuous Nfun)
    (hsingle : ∀ u u' : lowerState (I := I) (M := M) g₀ a R,
      ‖Nfun u - Nfun u'‖ ≤
        (A : ℝ) * R *
            ‖(u : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) - (u' : _)‖ +
          (B : ℝ) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖ +
          (C : ℝ) *
              (‖(u : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖ +
                ‖(u' : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖)
    (hsmallA : (A : ℝ) * R ≤ 1 / 16) (hsmallC : (C : ℝ) * R ≤ 1 / 16)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hTlo : T ≤ 1 / (64 * ((B : ℝ) + 1) ^ 2))
    (fstar fN : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (hsB : ‖fstar‖ ≤ R / 4) (hNB : ‖fN‖ ≤ R / 4)
    (hsE : ⇑fstar =ᵐ[timeMeasure T] fun t =>
      Nfun (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fstar) t))
    (hNE : ⇑fN =ᵐ[timeMeasure T] fun t =>
      projNfun (I := I) (M := M) g₀ a N Nfun
        (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fN) t)) :
    ‖fN - fstar‖ ≤
      2 * ‖timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N fstar - fstar‖ := by
  refine (projFixTame_dist_le (I := I) (M := M) g₀ a hR N hcont hsingle hsmallA
    hsmallC hT hT1 hTlo fstar fN hsB hNB hsE hNE).trans ?_
  have hΛ := lamHalfTame (A := A) (B := B) (C := C) (R := R) (T := T) hR.le
    hsmallA hsmallC hT.le hT1 hTlo
  have hpos : (0 : ℝ) <
      1 - ((A : ℝ) * R * (1 + T) + (B : ℝ) * (2 * Real.sqrt T) +
        2 * (C : ℝ) * (R / 4) * Real.sqrt (1 + T) * (1 + T)) := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [inv_le_comm₀ hpos (by norm_num)]
  linarith

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/HeatSemigroup/Galerkin/TameSolutionProjection.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Galerkin/ForcingSequence.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral hiding TensorEigenIdx
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem exists_galerkin_projected_forcing_sequence (g₀ : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 D ρ P Rcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsLowRegularitySolutionAt (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap) :
    ∃ (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T),
      Tendsto fseq atTop (𝓝 fLo) ∧
      ∀ N : ℕ,
        timeL2EigenProj (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) T N (fseq N) =
            fseq N ∧
          (∀ᵐ t ∂(timeMeasure T),
            maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
              (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              (fseq N) t ∈
              lowerState (I := I) (M := M) g₀ 1 (lowRegularityStateRadius Ctop B1 ρ P)) ∧
          fseq N =ᵐ[timeMeasure T]
            (fun t => projNfun (I := I) (M := M) g₀ 1 N
              (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀
                hlo.threshold_lt_one hlo.top_nonneg hlo.slope_nonneg hlo.outer_pos hlo.realize_pos hlo.metric_realization)
              (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ 1
                  (lowRegularityStateRadius_pos hlo.top_nonneg hlo.slope_nonneg hlo.outer_pos hlo.realize_pos).le)
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                  (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
                  (fseq N)) t)) ∧
          timeH1.trace0 _ T (maximalRegularityDuhamelMap (I := I) (M := M) ((1 : ℕ) : ℝ)
              hT (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              (fseq N)) = 0 ∧
          timeH1.timeDeriv _ T (maximalRegularityDuhamelMap (I := I) (M := M) ((1 : ℕ) : ℝ)
              hT (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              (fseq N)) =
            timeScaleLaplacian (I := I) (M := M) ((1 : ℕ) : ℝ)
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                  (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
                  (fseq N)) + fseq N ∧
          ‖fseq N‖ ≤ lowRegularityStateRadius Ctop B1 ρ P / 4 := by
  classical
  obtain ⟨hδ, hCtop, hB1, hρ, hP, hreal, hδ0, hδ3, hcore, hB0, hcont, htame,
    hzero, hTτ, hball, hforce, -⟩ := hlo
  set R : ℝ := lowRegularityStateRadius Ctop B1 ρ P with hRdef
  have hRpos : 0 < R := lowRegularityStateRadius_pos hCtop hB1 hρ hP
  have hQnn : 0 ≤ lowRegularityOuterRadius Ctop ρ P := (lowRegularityOuterRadius_pos hCtop hρ hP).le
  set Nfun := boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal
    with hNfundef
  set A : ℝ≥0 := Real.toNNReal (Ctop * lowRegularityOuterRadius Ctop ρ P / R) with hAdef
  set B : ℝ≥0 := Real.toNNReal B0 with hBdef
  set C : ℝ≥0 := Real.toNNReal B1 with hCdef
  have hAarg : 0 ≤ Ctop * lowRegularityOuterRadius Ctop ρ P / R :=
    div_nonneg (mul_nonneg hCtop hQnn) hRpos.le
  have hAcoe : (A : ℝ) = Ctop * lowRegularityOuterRadius Ctop ρ P / R :=
    Real.coe_toNNReal _ hAarg
  have hBcoe : (B : ℝ) = B0 := Real.coe_toNNReal _ hB0
  have hCcoe : (C : ℝ) = B1 := Real.coe_toNNReal _ hB1
  have hAR : (A : ℝ) * R = Ctop * lowRegularityOuterRadius Ctop ρ P := by
    rw [hAcoe]
    exact div_mul_cancel₀ _ hRpos.ne'
  have hsmallA : (A : ℝ) * R ≤ 1 / 16 := by
    rw [hAR]; exact lowRegularityOuterRadius_small hCtop
  have hsmallC : (C : ℝ) * R ≤ 1 / 16 := by
    rw [hCcoe, hRdef]; exact lowRegularityStateRadius_small hB1
  have hsingle : ∀ u u' : lowerState (I := I) (M := M) g₀ 1 R,
      ‖Nfun u - Nfun u'‖ ≤
        (A : ℝ) * R *
            ‖(u : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) -
              (u' : _)‖ +
          (B : ℝ) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
              ((u : _) - (u' : _))‖ +
          (C : ℝ) *
              (‖(u : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))‖ +
                ‖(u' : TensorHs (I := I) (M := M) g₀ 0 2
                  (((1 : ℕ) : ℝ) + 2))‖) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
              ((u : _) - (u' : _))‖ := by
    intro u u'
    rw [hAR, hBcoe, hCcoe]
    exact htame u u'
  have hDnn : 0 ≤ D := le_trans (norm_nonneg _) hzero
  have hTB : T ≤ 1 / (64 * ((B : ℝ) + 1) ^ 2) := by
    rw [hBcoe]
    exact le_trans hTτ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hex : ∀ N : ℕ,
      ∃ gforce : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T,
        (timeL2EigenProj (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) T N gforce =
            gforce ∧
          (∀ᵐ t ∂(timeMeasure T),
            maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
              (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              gforce t ∈ lowerState (I := I) (M := M) g₀ 1 R) ∧
          gforce =ᵐ[timeMeasure T]
            (fun t => projNfun (I := I) (M := M) g₀ 1 N Nfun
              (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ 1 hRpos.le)
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                  (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
                  gforce) t)) ∧
          timeH1.trace0 _ T (maximalRegularityDuhamelMap (I := I) (M := M) ((1 : ℕ) : ℝ)
              hT (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              gforce) = 0 ∧
          timeH1.timeDeriv _ T (maximalRegularityDuhamelMap (I := I) (M := M) ((1 : ℕ) : ℝ)
              hT (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              gforce) =
            timeScaleLaplacian (I := I) (M := M) ((1 : ℕ) : ℝ)
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                  (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
                  gforce) + gforce ∧
          ‖gforce‖ ≤ R / 4) ∧
        ‖gforce - fLo‖ ≤
          2 * ‖timeL2EigenProj (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) T N fLo -
            fLo‖ := by
    intro N
    obtain ⟨T₀, hT₀eq, _hT₀pos, hsol⟩ :=
      exists_tame_projected_partial_solution
        (I := I) (M := M) g₀ 1 hRpos N Nfun hcont A B C D
        hDnn hzero hsmallA hsmallC hsingle
    have hTT₀ : T ≤ T₀ := by
      rw [hT₀eq, hBcoe]
      exact hTτ
    obtain ⟨u, gforce, hu, hstate, hgE, htr, hpde, hgball⟩ :=
      hsol hT hTT₀
    subst hu
    refine ⟨gforce, ⟨?_, hstate, hgE, htr, hpde, hgball⟩, ?_⟩
    · exact projForce_fixed (I := I) (M := M) g₀ 1 N gforce
        (fun t => aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ 1 hRpos.le)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) gforce) t)
        hgE
    · exact projFixTame_le_two (I := I) (M := M) g₀ 1 hRpos N hcont hsingle
        hsmallA hsmallC hT hT1 hTB fLo gforce hball hgball hforce hgE
  choose fseq hpack hK using hex
  exact ⟨fseq, projFix_tendsto (I := I) (M := M) g₀ (K := 2) fLo fseq hK, hpack⟩

theorem galerkin_projected_forcing_sequence_tendsto (g₀ : SmoothRiemannianMetric I M) {T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsLowRegularitySolution (I := I) (M := M) g₀ hT fLo) :
    ∃ (δ Ctop B1 ρ P : ℝ) (hδ : δ < 1) (hCtop : 0 ≤ Ctop) (hB1 : 0 ≤ B1)
      (hρ : 0 < ρ) (hP : 0 < P)
      (hreal : ∀ S : Integral.L2.SmoothCcTensor g₀ 0 2,
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ P →
          MetricRealization.gFibreOpBound (I := I) (M := M) g₀
            (MetricRealization.ccTensorBilinSymm (I := I) g₀ S) δ)
      (_hδ0 : 0 ≤ δ) (_hδ3 : δ ≤ 1 / 3)
      (_hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g₀ hδ
        (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1) (ρ := ρ)
          hP.le hreal)))
      (B0 : ℝ) (_hB0 : 0 ≤ B0)
      (_hcont : Continuous
        (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal))
      (_htame : ∀ u v : lowerState (I := I) (M := M) g₀ 1
          (lowRegularityStateRadius Ctop B1 ρ P),
        ‖boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal u -
            boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal v‖ ≤
          Ctop * lowRegularityOuterRadius Ctop ρ P *
              ‖(u.1 : TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2)) - v.1‖ +
            B0 *
              ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
                ((u.1 : TensorHs (I := I) (M := M) g₀ 0 2
                  (((1 : ℕ) : ℝ) + 2)) - v.1)‖ +
            B1 *
                (‖(u.1 : TensorHs (I := I) (M := M) g₀ 0 2
                  (((1 : ℕ) : ℝ) + 2))‖ +
                  ‖(v.1 : TensorHs (I := I) (M := M) g₀ 0 2
                    (((1 : ℕ) : ℝ) + 2))‖) *
              ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
                ((u.1 : TensorHs (I := I) (M := M) g₀ 0 2
                  (((1 : ℕ) : ℝ) + 2)) - v.1)‖)
      (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T),
      Tendsto fseq atTop (𝓝 fLo) ∧
      ∀ N : ℕ,
        timeL2EigenProj (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) T N (fseq N) =
            fseq N ∧
          (∀ᵐ t ∂(timeMeasure T),
            maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
              (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              (fseq N) t ∈
              lowerState (I := I) (M := M) g₀ 1 (lowRegularityStateRadius Ctop B1 ρ P)) ∧
          fseq N =ᵐ[timeMeasure T]
            (fun t => projNfun (I := I) (M := M) g₀ 1 N
              (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
              (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ 1
                  (lowRegularityStateRadius_pos hCtop hB1 hρ hP).le)
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                  (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
                  (fseq N)) t)) ∧
          timeH1.trace0 _ T (maximalRegularityDuhamelMap (I := I) (M := M) ((1 : ℕ) : ℝ)
              hT (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              (fseq N)) = 0 ∧
          timeH1.timeDeriv _ T (maximalRegularityDuhamelMap (I := I) (M := M) ((1 : ℕ) : ℝ)
              hT (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              (fseq N)) =
            timeScaleLaplacian (I := I) (M := M) ((1 : ℕ) : ℝ)
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                  (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
                  (fseq N)) + fseq N ∧
          ‖fseq N‖ ≤ lowRegularityStateRadius Ctop B1 ρ P / 4 := by
  obtain ⟨δ, Ctop, B0, B1, D, ρ, P, hδ, hCtop, hB1, hρ, hP, hreal, hδ0, hδ3,
    hcore, hB0, hcont, htame, hzero, hTτ, hball, hforce⟩ := hlo
  have hat : IsLowRegularitySolutionAt (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo (lowRegularityStateRadius Ctop B1 ρ P) :=
    ⟨hδ, hCtop, hB1, hρ, hP, hreal, hδ0, hδ3, hcore, hB0, hcont, htame,
      hzero, hTτ, hball, hforce, le_rfl⟩
  obtain ⟨fseq, hconv, hpack⟩ :=
    exists_galerkin_projected_forcing_sequence (I := I) (M := M) g₀ hT hT1 fLo hat
  exact ⟨δ, Ctop, B1, ρ, P, hδ, hCtop, hB1, hρ, hP, hreal, hδ0, hδ3,
    hcore, B0, hB0, hcont, htame, fseq, hconv, hpack⟩

theorem exists_galerkin_projected_forcing_sequence_with_mode_convergence (g₀ : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 D ρ P Rcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsLowRegularitySolutionAt (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap) :
    ∃ (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T),
      Tendsto fseq atTop (𝓝 fLo) ∧
      (∀ (i : TensorEigenIdx (I := I) (M := M) g₀ 0 2), ∀ t ∈ Set.Icc (0 : ℝ) T,
        Tendsto (fun N => perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) (fseq N) i) u) t) atTop
          (𝓝 (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t))) ∧
      ∀ N : ℕ,
        timeL2EigenProj (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) T N (fseq N) =
            fseq N ∧
          (∀ᵐ t ∂(timeMeasure T),
            maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
              (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              (fseq N) t ∈
              lowerState (I := I) (M := M) g₀ 1 (lowRegularityStateRadius Ctop B1 ρ P)) ∧
          fseq N =ᵐ[timeMeasure T]
            (fun t => projNfun (I := I) (M := M) g₀ 1 N
              (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀
                hlo.threshold_lt_one hlo.top_nonneg hlo.slope_nonneg hlo.outer_pos hlo.realize_pos hlo.metric_realization)
              (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ 1
                  (lowRegularityStateRadius_pos hlo.top_nonneg hlo.slope_nonneg hlo.outer_pos hlo.realize_pos).le)
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                  (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
                  (fseq N)) t)) ∧
          timeH1.trace0 _ T (maximalRegularityDuhamelMap (I := I) (M := M) ((1 : ℕ) : ℝ)
              hT (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              (fseq N)) = 0 ∧
          timeH1.timeDeriv _ T (maximalRegularityDuhamelMap (I := I) (M := M) ((1 : ℕ) : ℝ)
              hT (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              (fseq N)) =
            timeScaleLaplacian (I := I) (M := M) ((1 : ℕ) : ℝ)
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                  (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
                  (fseq N)) + fseq N ∧
          ‖fseq N‖ ≤ lowRegularityStateRadius Ctop B1 ρ P / 4 := by
  obtain ⟨fseq, hconv, hpack⟩ :=
    exists_galerkin_projected_forcing_sequence (I := I) (M := M) g₀ hT hT1 fLo hlo
  refine ⟨fseq, hconv, fun i t ht => ?_, hpack⟩
  have hmode : Tendsto (fun N => timeModeCoeff (I := I) (M := M) (fseq N) i)
      atTop (𝓝 (timeModeCoeff (I := I) (M := M) fLo i)) := by
    have hcl := ((tensorHsCoeffL (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
      (a := ((1 : ℕ) : ℝ)) i).compLpL 2 (timeMeasure T)).continuous.tendsto fLo
    exact Tendsto.congr' (Filter.Eventually.of_forall fun _ => rfl) (hcl.comp hconv)
  exact tendsto_perModeConvolution_of_tendsto_timeL2
    (TensorEigenIdx.lambda (I := I) (M := M) i)
    (tensor_lambda_nonneg (I := I) (M := M) i) hmode ht

theorem galerkin_projected_forcing_sequence_mode_tendsto (g₀ : SmoothRiemannianMetric I M) {T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsLowRegularitySolution (I := I) (M := M) g₀ hT fLo) :
    ∃ (δ Ctop B1 ρ P : ℝ) (hδ : δ < 1) (hCtop : 0 ≤ Ctop) (hB1 : 0 ≤ B1)
      (hρ : 0 < ρ) (hP : 0 < P)
      (hreal : ∀ S : Integral.L2.SmoothCcTensor g₀ 0 2,
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ P →
          MetricRealization.gFibreOpBound (I := I) (M := M) g₀
            (MetricRealization.ccTensorBilinSymm (I := I) g₀ S) δ)
      (_hδ0 : 0 ≤ δ) (_hδ3 : δ ≤ 1 / 3)
      (_hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g₀ hδ
        (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1) (ρ := ρ)
          hP.le hreal)))
      (B0 : ℝ) (_hB0 : 0 ≤ B0)
      (_hcont : Continuous
        (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal))
      (_htame : ∀ u v : lowerState (I := I) (M := M) g₀ 1
          (lowRegularityStateRadius Ctop B1 ρ P),
        ‖boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal u -
            boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal v‖ ≤
          Ctop * lowRegularityOuterRadius Ctop ρ P *
              ‖(u.1 : TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2)) - v.1‖ +
            B0 *
              ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
                ((u.1 : TensorHs (I := I) (M := M) g₀ 0 2
                  (((1 : ℕ) : ℝ) + 2)) - v.1)‖ +
            B1 *
                (‖(u.1 : TensorHs (I := I) (M := M) g₀ 0 2
                  (((1 : ℕ) : ℝ) + 2))‖ +
                  ‖(v.1 : TensorHs (I := I) (M := M) g₀ 0 2
                    (((1 : ℕ) : ℝ) + 2))‖) *
              ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
                ((u.1 : TensorHs (I := I) (M := M) g₀ 0 2
                  (((1 : ℕ) : ℝ) + 2)) - v.1)‖)
      (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T),
      Tendsto fseq atTop (𝓝 fLo) ∧
      (∀ (i : TensorEigenIdx (I := I) (M := M) g₀ 0 2), ∀ t ∈ Set.Icc (0 : ℝ) T,
        Tendsto (fun N => perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) (fseq N) i) u) t) atTop
          (𝓝 (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t))) ∧
      ∀ N : ℕ,
        timeL2EigenProj (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) T N (fseq N) =
            fseq N ∧
          (∀ᵐ t ∂(timeMeasure T),
            maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
              (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              (fseq N) t ∈
              lowerState (I := I) (M := M) g₀ 1 (lowRegularityStateRadius Ctop B1 ρ P)) ∧
          fseq N =ᵐ[timeMeasure T]
            (fun t => projNfun (I := I) (M := M) g₀ 1 N
              (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
              (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ 1
                  (lowRegularityStateRadius_pos hCtop hB1 hρ hP).le)
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                  (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
                  (fseq N)) t)) ∧
          timeH1.trace0 _ T (maximalRegularityDuhamelMap (I := I) (M := M) ((1 : ℕ) : ℝ)
              hT (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              (fseq N)) = 0 ∧
          timeH1.timeDeriv _ T (maximalRegularityDuhamelMap (I := I) (M := M) ((1 : ℕ) : ℝ)
              hT (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
              (fseq N)) =
            timeScaleLaplacian (I := I) (M := M) ((1 : ℕ) : ℝ)
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                  (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
                  (fseq N)) + fseq N ∧
          ‖fseq N‖ ≤ lowRegularityStateRadius Ctop B1 ρ P / 4 := by
  obtain ⟨δ, Ctop, B1, ρ, P, hδ, hCtop, hB1, hρ, hP, hreal, hδ0, hδ3, hcore,
    B0, hB0, hcont, htame, fseq, hconv, hpack⟩ :=
    galerkin_projected_forcing_sequence_tendsto (I := I) (M := M) g₀ hT hT1 fLo hlo
  refine ⟨δ, Ctop, B1, ρ, P, hδ, hCtop, hB1, hρ, hP, hreal, hδ0, hδ3, hcore,
    B0, hB0, hcont, htame, fseq, hconv, fun i t ht => ?_, hpack⟩
  have hmode : Tendsto (fun N => timeModeCoeff (I := I) (M := M) (fseq N) i)
      atTop (𝓝 (timeModeCoeff (I := I) (M := M) fLo i)) := by
    have hcl := ((tensorHsCoeffL (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
      (a := ((1 : ℕ) : ℝ)) i).compLpL 2 (timeMeasure T)).continuous.tendsto fLo
    exact Tendsto.congr' (Filter.Eventually.of_forall fun _ => rfl) (hcl.comp hconv)
  exact tendsto_perModeConvolution_of_tendsto_timeL2
    (TensorEigenIdx.lambda (I := I) (M := M) i)
    (tensor_lambda_nonneg (I := I) (M := M) i) hmode ht

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Galerkin/ForcingSequence.lean ======
