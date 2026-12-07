-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Measure/ParametricLower.lean, DifferentialGeometry/Geometry/Exponential/IntrinsicMetricBounds.lean, DifferentialGeometry/Geometry/Exponential/IntrinsicBallVolume.lean, DifferentialGeometry/Geometry/Metric/CompactInjectivity.lean, DifferentialGeometry/Geometry/Metric/IntrinsicInjectivityRadius.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ReducedVolumeSetLower.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CompleteInitialCurvatureControl.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CompleteInitialGeometryControl.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InitialGeodesicArc.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InitialReducedLength.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InitialVolumeLower.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InitialVolumeHorizon.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Integration.Measure.Riemannian.MetricComparison
import Submission.DG.Geometry.Metric.Construction.CompactPerturbationCompleteness
import Submission.DG.Geometry.Comparison.Volume.Bishop.PolarFramed
import Submission.DG.Geometry.Metric.Coordinates.ChartGram
import Submission.DG.Geometry.Comparison.Volume.Intrinsic.Gronwall
import Submission.DG.Geometry.Exponential.Intrinsic.Framed.Jacobi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Submission.DG.Geometry.Comparison.InjectivityRadius.Intrinsic
import Submission.DG.Geometry.Exponential.Intrinsic.Framed.BallChart
import Submission.DG.Geometry.Comparison.Convexity.Geodesic
import Submission.DG.Geometry.Exponential.DiagonalExponential.LocalInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ReducedVolumeComplete
import Submission.DG.Analysis.Parabolic.Bernstein.Reaction
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.Scalar.CompleteScalarComparison
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCurvatureControl
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Shi.Cutoff.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.SolutionHeatEquation
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.Solution.MovingMetricDifferenceEnergy
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.MetricComparison
import Submission.DG.Geometry.Curvature.Bounds.ScalarNorm
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CarrierJoinCost
import Submission.DG.Geometry.Exponential.MinimizingGeodesic
import Submission.DG.Geometry.Metric.Comparison.DistanceScaling
import Submission.DG.Bundle.TangentSpace
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Defs
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.Minimum.DimensionBound
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Length
import Submission.DG.Geometry.Comparison.Distance.Continuity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Measure/ParametricLower.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped ContDiff Manifold Topology ENNReal Matrix

namespace DifferentialGeometry.Geometry.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem paramDensity_ge_of_inner_half
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1) (z : E)
    (hhalf : ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g.inner (Ψ z)
        (mfderiv 𝓘(ℝ, E) I Ψ z v) (mfderiv 𝓘(ℝ, E) I Ψ z v)) :
    Real.sqrt ((1 / 2 : ℝ) ^ Module.finrank ℝ E) *
        Real.sqrt (Matrix.of (fun i j : Fin (Module.finrank ℝ E) ↦
          inner ℝ (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j))).det ≤
      paramDensity (I := I) g Ψ z := by
  let D : E →L[ℝ] TangentSpace I (Ψ z) := mfderiv 𝓘(ℝ, E) I Ψ z
  let β : E →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ D).comp ((g.inner (Ψ z)).comp D)
  obtain ⟨G, hG⟩ := DifferentialGeometry.Geometry.smoothMetric_of_localCoeff
    (I := 𝓘(ℝ, E)) (M := E) (fun _ ↦ β)
    (fun _ v w ↦ g.symm (Ψ z) (D v) (D w))
    (fun _ v hv ↦ by
      have hp : 0 < (1 / 2 : ℝ) * ‖v‖ ^ 2 :=
        mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hv))
      exact hp.trans_le (hhalf v))
    (fun x₀ i j ↦ by
      refine (contMDiffOn_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) (M := E) (M' := ℝ)
        (c := β (Module.finBasis ℝ E i) (Module.finBasis ℝ E j))).congr ?_
      intro x _
      simp only [DifferentialGeometry.Geometry.frameVec, TangentBundle.symmL_model_space]
      rfl)
  have hcomp (v : TangentSpace 𝓘(ℝ, E) (0 : E)) :
      (flatModelMetric E).inner 0 v v ≤ 2 * G.inner 0 v v := by
    have hh : (1 / 2 : ℝ) * ‖(show E from v)‖ ^ 2 ≤
        β (show E from v) (show E from v) := hhalf (show E from v)
    calc
      (flatModelMetric E).inner 0 v v = ‖(show E from v)‖ ^ 2 :=
        real_inner_self_eq_norm_sq (show E from v)
      _ ≤ 2 * β (show E from v) (show E from v) := by linarith
      _ = 2 * G.inner 0 v v := congrArg (2 * ·) (hG 0 v v).symm
  have hcompare := chartDensity_le (I := 𝓘(ℝ, E)) G (flatModelMetric E)
    (by norm_num : (0 : ℝ) < 2) (0 : E)
    (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) (0 : E)) hcomp
  have hGdensity : chartDensity (I := 𝓘(ℝ, E)) G 0 0 =
      paramDensity (I := I) g Ψ z := by
    unfold chartDensity paramDensity
    apply congrArg Real.sqrt
    apply congrArg Matrix.det
    ext i j
    simp only [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber,
      TangentBundle.symmL_model_space, hG, paramGramMatrix_apply]
    rfl
  have hflatDensity : chartDensity (I := 𝓘(ℝ, E)) (flatModelMetric E) 0 0 =
      Real.sqrt (Matrix.of (fun i j : Fin (Module.finrank ℝ E) ↦
        inner ℝ (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j))).det := by
    unfold chartDensity
    apply congrArg Real.sqrt
    apply congrArg Matrix.det
    ext i j
    simp only [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber,
      TangentBundle.symmL_model_space, Matrix.of_apply]
    rfl
  rw [hGdensity, hflatDensity] at hcompare
  have hroot : Real.sqrt ((1 / 2 : ℝ) ^ Module.finrank ℝ E) *
      Real.sqrt ((2 : ℝ) ^ Module.finrank ℝ E) = 1 := by
    rw [← Real.sqrt_mul (by positivity), ← mul_pow]
    norm_num
  have hmul := mul_le_mul_of_nonneg_left hcompare
    (Real.sqrt_nonneg ((1 / 2 : ℝ) ^ Module.finrank ℝ E))
  simpa only [← mul_assoc, hroot, one_mul] using hmul

private theorem euclidean_density_smul_modelHaar :
    ENNReal.ofReal
        (Real.sqrt (Matrix.of (fun i j : Fin (Module.finrank ℝ E) ↦
          inner ℝ (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j))).det) •
        (modelHaar (E := E)) = (volume : Measure E) := by
  simpa only [framedDens_zero] using
    (framedDens_haar (I := 𝓘(ℝ, E)) (flatModelMetric E) (0 : E))

theorem riemannianVolumeMeasure_image_ge_of_inner_half
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1)
    {B : Set E} (hB : MeasurableSet B) (hsource : B ⊆ Ψ.source)
    (hhalf : ∀ z ∈ B, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g.inner (Ψ z)
        (mfderiv 𝓘(ℝ, E) I Ψ z v) (mfderiv 𝓘(ℝ, E) I Ψ z v)) :
    ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) ^ Module.finrank ℝ E)) *
        (volume : Measure E) B ≤
      riemannianVolumeMeasure (I := I) (M := M) g (Ψ '' B) := by
  have hparam := param_vol_ge (I := I) g Ψ hB hsource
    (fun z hz ↦ paramDensity_ge_of_inner_half g Ψ z (hhalf z hz))
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc] at hparam
  have hhaar := congrArg (fun μ : Measure E ↦ μ B)
    (euclidean_density_smul_modelHaar (E := E))
  simp only [Measure.smul_apply, smul_eq_mul] at hhaar
  rw [hhaar] at hparam
  exact hparam

end DifferentialGeometry.Geometry.Measure

end
end
-- ====== end DifferentialGeometry/Geometry/Measure/ParametricLower.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/IntrinsicMetricBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian

def intrinsicNormalMetricRadius (n : ℕ) (K : ℝ) : ℝ :=
  Real.sqrt ((1 / (4 * (Real.exp 1 + 1))) / (Real.sqrt n * K + 1))

theorem intrinsicNormalMetricRadius_pos (n : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    0 < intrinsicNormalMetricRadius n K := by
  unfold intrinsicNormalMetricRadius
  exact Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity))

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrFrameMetric_bound_of_rm04
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (K : ℝ) (hK : 0 ≤ K)
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (hRm : ∀ x : M,
      Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) ≤ K)
    (p : M) {z : E}
    (hz : z ∈ Metric.ball (0 : E)
      (intrinsicNormalMetricRadius (Module.finrank ℝ E) K)) (v : E) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ intrinsicFrameMetric (I := I) g hEnorm p z v v ∧
      intrinsicFrameMetric (I := I) g hEnorm p z v v ≤ 2 * ‖v‖ ^ 2 := by
  let C : ℝ := Real.sqrt (Module.finrank ℝ E) * K
  let κ : ℝ := 1 / (4 * (Real.exp 1 + 1))
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) hK
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hC1 : 0 < C + 1 := by linarith
  have hexp : 0 < Real.exp 1 + 1 := by positivity
  have hκeval : κ * (Real.exp 1 + 1) = 1 / 4 := by
    dsimp only [κ]
    field_simp [hexp.ne']
  have hκ1 : κ ≤ 1 := by
    dsimp only [κ]
    apply (div_le_iff₀ (show 0 < 4 * (Real.exp 1 + 1) by positivity)).2
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hr : 0 < intrinsicNormalMetricRadius (Module.finrank ℝ E) K :=
    intrinsicNormalMetricRadius_pos _ _ hK
  have hzNorm : ‖z‖ < intrinsicNormalMetricRadius (Module.finrank ℝ E) K := by
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hradSq : intrinsicNormalMetricRadius (Module.finrank ℝ E) K ^ 2 =
      κ / (C + 1) := by
    exact Real.sq_sqrt (div_pos hκ hC1).le
  have hsq : ‖z‖ ^ 2 ≤ κ / (C + 1) := by
    rw [← hradSq]
    exact (sq_le_sq₀ (norm_nonneg z) hr.le).2 hzNorm.le
  let u : TangentSpace I p := normalFrame (I := I) g p z
  let w : TangentSpace I p := normalFrame (I := I) g p v
  let k : ℝ := Real.sqrt (Module.finrank ℝ E) * K * g.inner p u u
  have hkEq : k = C * ‖z‖ ^ 2 := by
    dsimp only [k, C, u]
    rw [normalFrame_normSq]
  have hk0 : 0 ≤ k := by rw [hkEq]; positivity
  have hkκ : k ≤ κ := by
    rw [hkEq]
    calc
      C * ‖z‖ ^ 2 ≤ C * (κ / (C + 1)) := mul_le_mul_of_nonneg_left hsq hC
      _ ≤ (C + 1) * (κ / (C + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_pos hκ hC1).le
      _ = κ := by field_simp [hC1.ne']
  have hk1 : k ≤ 1 := hkκ.trans hκ1
  have herr : gronwallBound 0 (max k 1) k 1 ≤ 1 / 4 := by
    rw [max_eq_right hk1]
    simp only [gronwallBound, one_ne_zero, ite_false, zero_mul, zero_add,
      div_one, one_mul]
    calc
      k * (Real.exp 1 - 1) ≤ k * (Real.exp 1 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hk0
      _ ≤ κ * (Real.exp 1 + 1) := mul_le_mul_of_nonneg_right hkκ hexp.le
      _ = 1 / 4 := hκeval
  have hscale : gronwallBound 0 (max k 1) (k * ‖v‖) 1 =
      ‖v‖ * gronwallBound 0 (max k 1) k 1 := by
    rw [max_eq_right hk1]
    simp only [gronwallBound, one_ne_zero, ite_false, zero_mul, zero_add,
      div_one, one_mul]
    ring
  have herror : gronwallBound 0 (max k 1) (k * ‖v‖) 1 ≤ (1 / 4 : ℝ) * ‖v‖ := by
    rw [hscale]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left herr (norm_nonneg v)
  have hRmRay : IntrinsicRm04Bound (I := I) g hEnorm p u K :=
    fun t _ ↦ hRm (intrinsicGeodesic (I := I) g hEnorm p u t)
  have hODE := intrinsicJacobi_ode (I := I) g hEnorm p u w hK hRmRay
  obtain ⟨hupper, hlower⟩ := intrinsicJacobi_bounds (I := I) g hEnorm p u w
    hk0 zero_lt_one (by simpa only [k, Fintype.card_fin] using hODE)
  have hu1 := hupper 1 (by norm_num)
  have hl1 := hlower 1 (by norm_num)
  have hw : Real.sqrt (g.inner p w w) = ‖v‖ := by
    exact normalFrame_sqrt (I := I) g p v
  simp only [one_mul, hw] at hu1 hl1
  let q : M := intrinsicGeodesic (I := I) g hEnorm p u 1
  let J : TangentSpace I q := intrinsicJacobi (I := I) g hEnorm p u w 1
  have hsqrtU : Real.sqrt (g.inner q J J) ≤ (5 / 4 : ℝ) * ‖v‖ := by
    change Real.sqrt (g.inner q J J) ≤ _ at hu1
    linarith
  have hsqrtL : (3 / 4 : ℝ) * ‖v‖ ≤ Real.sqrt (g.inner q J J) := by
    change _ ≤ Real.sqrt (g.inner q J J) at hl1
    linarith
  have hnonneg : 0 ≤ g.inner q J J := by
    rcases eq_or_ne J 0 with hJ | hJ
    · simp [hJ]
    · exact (g.pos q J hJ).le
  have hLsq := (sq_le_sq₀
    (show 0 ≤ (3 / 4 : ℝ) * ‖v‖ by positivity) (Real.sqrt_nonneg _)).2 hsqrtL
  have hUsq := (sq_le_sq₀ (Real.sqrt_nonneg _)
    (show 0 ≤ (5 / 4 : ℝ) * ‖v‖ by positivity)).2 hsqrtU
  rw [Real.sq_sqrt hnonneg] at hLsq hUsq
  have heq : intrinsicFrameMetric (I := I) g hEnorm p z v v = g.inner q J J := by
    rw [intrinsic_metric_jacobi (I := I) g hEnorm p z v v]
    dsimp only [q, J, u, w, intrinsicFramedExp, expMapIntrinsic]
    rw [intrinsicFrameCLM_apply]
    rfl
  rw [heq]
  constructor <;> nlinarith [sq_nonneg ‖v‖]

end DifferentialGeometry.Geometry.Riemannian

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/IntrinsicMetricBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/IntrinsicBallVolume.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian

def intrinsicBallVolumeCoeff (n : ℕ) : ℝ :=
  Real.sqrt ((1 / 2 : ℝ) ^ n) *
    (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1))

theorem intrinsicBallVolumeCoeff_pos (n : ℕ) : 0 < intrinsicBallVolumeCoeff n := by
  unfold intrinsicBallVolumeCoeff
  exact mul_pos (Real.sqrt_pos.mpr (pow_pos (by norm_num) _))
    (div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _)
      (Real.Gamma_pos_of_pos (by positivity)))

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsicBallChart_of_rm04_inj
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (K : ℝ) (hK : 0 ≤ K) (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (hRm : ∀ x : M,
      Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) ≤ K)
    (hInj : ∀ p : M, ENNReal.ofReal c ≤ intrinsicInjRadius (I := I) g hEnorm p)
    (p : M) {r : ℝ} (hr : 0 < r)
    (hradius : r ≤ min (c / 2) (intrinsicNormalMetricRadius (Module.finrank ℝ E) K)) :
    Nonempty (IntrinsicBallChart (I := I) g hEnorm p r) := by
  have hrmetric : r ≤ intrinsicNormalMetricRadius (Module.finrank ℝ E) K :=
    hradius.trans (min_le_right _ _)
  have hrc : r < c :=
    (hradius.trans (min_le_left _ _)).trans_lt (half_lt_self hc)
  have hinj : InjOn (intrinsicFramedExp (I := I) g hEnorm p)
      (Metric.ball (0 : E) r) :=
    intrinsicInjOn_ball (I := I) g hEnorm p
      (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mpr hrc).trans_le (hInj p))
  have hbranch : ∀ z ∈ Metric.ball (0 : E) r,
      ∃ B : ExponentialInverseBranch (I := I) g hEnorm p,
        (normalFrame (I := I) g p z : E) ∈ B.hom.source := by
    intro z hz
    have hzmetric : z ∈ Metric.ball (0 : E)
        (intrinsicNormalMetricRadius (Module.finrank ℝ E) K) :=
      Metric.ball_subset_ball hrmetric hz
    have hlower : ∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
        intrinsicFrameMetric (I := I) g hEnorm p z v v :=
      fun v ↦ (intrFrameMetric_bound_of_rm04 K hK g hEnorm hRm p hzmetric v).1
    have hnot := intrinsicFrame_not_conj (I := I) g hEnorm p z
      (by norm_num : (0 : ℝ) < 1 / 2) hlower
    exact branch_of_not_conj (I := I) g hEnorm hnot
  exact exists_intrinsic_ball_chart (I := I) g hEnorm p
    (intrinsicFrame_localOn (I := I) g hEnorm p (Metric.ball (0 : E) r) hbranch) hinj

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsicBall_volume_ge_of_rm04_inj
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (K : ℝ) (hK : 0 ≤ K) (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (hRm : ∀ x : M,
      Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) ≤ K)
    (hInj : ∀ p : M, ENNReal.ofReal c ≤ intrinsicInjRadius (I := I) g hEnorm p)
    (p : M) {r : ℝ} (hr : 0 < r)
    (hradius : r ≤ min (c / 2) (intrinsicNormalMetricRadius (Module.finrank ℝ E) K)) :
    ENNReal.ofReal (intrinsicBallVolumeCoeff (Module.finrank ℝ E) * r ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure (I := I) (M := M) g (smallNormalBall (I := I) p r) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (R := ℝ) (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  obtain ⟨C⟩ := intrinsicBallChart_of_rm04_inj K hK c hc g hEnorm hRm hInj p hr hradius
  let Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1 :=
    { toPartialEquiv := C.hom.toPartialEquiv
      open_source := C.hom.open_source
      open_target := C.hom.open_target
      contMDiffOn_toFun := C.hom.contMDiffOn_toFun.of_le (by simp)
      contMDiffOn_invFun := C.hom.contMDiffOn_invFun.of_le (by simp) }
  have hsource : Metric.ball (0 : E) r ⊆ Ψ.source := by
    change Metric.ball (0 : E) r ⊆ C.hom.source
    rw [C.source_eq]
  have hhalf : ∀ z ∈ Metric.ball (0 : E) r, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g.inner (Ψ z)
        (mfderiv 𝓘(ℝ, E) I Ψ z v) (mfderiv 𝓘(ℝ, E) I Ψ z v) := by
    intro z hz v
    have hev : (Ψ : E → M) =ᶠ[nhds z] intrinsicFramedExp (I := I) g hEnorm p :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz)
        (fun q hq ↦ C.hom_eq hq)
    have hD := Filter.EventuallyEq.mfderiv_eq
      (I := 𝓘(ℝ, E)) (I' := I) hev
    have hpoint : (Ψ.toPartialEquiv z : M) =
        intrinsicFramedExp (I := I) g hEnorm p z := by
      change C.hom z = intrinsicFramedExp (I := I) g hEnorm p z
      exact C.hom_eq hz
    rw [show Ψ z = intrinsicFramedExp (I := I) g hEnorm p z from C.hom_eq hz,
      hD, hpoint]
    have hcast :
        (tangentSpaceCast I (intrinsicFramedExp (I := I) g hEnorm p z)
            (intrinsicFramedExp (I := I) g hEnorm p z) :
          TangentSpace I (intrinsicFramedExp (I := I) g hEnorm p z) →L[ℝ]
            TangentSpace I (intrinsicFramedExp (I := I) g hEnorm p z)) =
        ContinuousLinearMap.id ℝ _ := by
      apply ContinuousLinearMap.ext
      intro w
      rfl
    rw [hcast]
    have hzmetric : z ∈ Metric.ball (0 : E)
        (intrinsicNormalMetricRadius (Module.finrank ℝ E) K) :=
      Metric.ball_subset_ball (hradius.trans (min_le_right _ _)) hz
    simpa only [intrinsicFrameMetric_apply, ContinuousLinearMap.id_comp] using
      (intrFrameMetric_bound_of_rm04 K hK g hEnorm hRm p hzmetric v).1
  have himage := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_image_ge_of_inner_half
    g Ψ measurableSet_ball hsource hhalf
  have hsub : Ψ '' Metric.ball (0 : E) r ⊆ smallNormalBall (I := I) p r := by
    rintro y ⟨z, hz, rfl⟩
    change C.hom z ∈ smallNormalBall (I := I) p r
    rw [C.hom_eq hz, intrinsicFrame_apply]
    apply smallNormalBall_radial_confined (I := I) g hEnorm p
    · simpa only [normalFrame_sqrt, Metric.mem_ball, dist_zero_right] using hz
    · exact ⟨zero_le_one, le_rfl⟩
  have hfactor :
      ENNReal.ofReal (intrinsicBallVolumeCoeff (Module.finrank ℝ E) * r ^ Module.finrank ℝ E) =
        ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) ^ Module.finrank ℝ E)) *
          (volume : Measure E) (Metric.ball (0 : E) r) := by
    rw [ENNReal.ofReal_mul (intrinsicBallVolumeCoeff_pos _).le,
      ENNReal.ofReal_pow hr.le, intrinsicBallVolumeCoeff,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), InnerProductSpace.volume_ball]
    ac_rfl
  rw [hfactor]
  exact himage.trans (measure_mono hsub)

end DifferentialGeometry.Geometry.Riemannian

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/IntrinsicBallVolume.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/CompactInjectivity.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

def intrinsicInjectivityRadius (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hg : RiemannianMetricComplete g) (p : E) : ℝ≥0∞ := by
  letI : RiemannianBundle (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let metricSpace : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  letI : PseudoEMetricSpace E := metricSpace.toPseudoEMetricSpace
  letI : @CompleteSpace E metricSpace.toUniformSpace := hg.complete
  have hnorm : ∀ (x : E) (v : TangentSpace 𝓘(ℝ, E) x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) := by
    intro x v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  exact intrinsicInjRadius g hnorm p

theorem exists_pos_le_intrinsicInjectivityRadius_on_compact (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hg : RiemannianMetricComplete g) {K : Set E} (hK : IsCompact K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p ∈ K, ENNReal.ofReal ρ ≤ intrinsicInjectivityRadius g hg p := by
  classical
  have hflat : ∀ x v : E, (flatModelMetric E).inner x v v = ‖v‖ ^ 2 := by
    intro x v
    exact real_inner_self_eq_norm_sq v
  let : RiemannianBundle (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let metricSpace : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : PseudoEMetricSpace E := metricSpace.toPseudoEMetricSpace
  let : @CompleteSpace E metricSpace.toUniformSpace := hg.complete
  have hnorm : ∀ (x : E) (v : TangentSpace 𝓘(ℝ, E) x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) := by
    intro x v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  have hsource : ∀ p : E, ∃ δ : ℝ, 0 < δ ∧
      ∀ q v : E, dist q p < δ → ‖v‖ < δ →
        (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) E) ∈ (standardDiagonalInverseBranch g hnorm p).hom.source := by
    intro p
    let B := standardDiagonalInverseBranch g hnorm p
    let Φ := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm
    have hzero : (p, (0 : E)) ∈ Φ ⁻¹' B.hom.source := B.zero_mem
    have hopen : IsOpen (Φ ⁻¹' B.hom.source) := B.hom.open_source.preimage Φ.continuous
    obtain ⟨δ, hδ, hball⟩ := (Metric.mem_nhds_iff (α := E × E)).mp (hopen.mem_nhds hzero)
    refine ⟨δ, hδ, fun q v hq hv => ?_⟩
    have hz : (q, v) ∈ Φ ⁻¹' B.hom.source := hball (by
      change dist (q, v) (p, (0 : E)) < δ
      simpa only [Prod.dist_eq, dist_zero_right, max_lt_iff] using And.intro hq hv)
    exact hz
  choose δ hδ hsource using hsource
  obtain ⟨t, _htK, hcover⟩ := hK.elim_nhds_subcover (fun p => Metric.ball p (δ p))
    (fun p _ => Metric.ball_mem_nhds p (hδ p))
  by_cases hne : t.Nonempty
  · let a := t.inf' hne δ
    have ha : 0 < a := (Finset.lt_inf'_iff hne).mpr (fun p _ => hδ p)
    obtain ⟨c, hc, hlower⟩ := metric_lower_on hK g (flatModelMetric E)
    let ρ := Real.sqrt c * a
    have hρ : 0 < ρ := mul_pos (Real.sqrt_pos.mpr hc) ha
    refine ⟨ρ, hρ, fun p hp => ?_⟩
    change ENNReal.ofReal ρ ≤ intrinsicInjRadius g hnorm p
    apply le_intrInjRadius g hnorm p
    change Set.InjOn (intrinsicFramedExp g hnorm p) _
    rw [Metric.eball_ofReal]
    intro v hv w hw heq
    obtain ⟨q, hqt, hpq⟩ := Set.mem_iUnion₂.mp (hcover hp)
    have hvel : ∀ u : E, ‖u‖ < ρ → ‖intrinsicFrameCLM g p u‖ < a := by
      intro u hu
      have hbound : c * ‖intrinsicFrameCLM g p u‖ ^ 2 ≤ ‖u‖ ^ 2 := calc
        c * ‖intrinsicFrameCLM g p u‖ ^ 2 =
            c * (flatModelMetric E).inner p (normalFrame g p u) (normalFrame g p u) :=
          congrArg (fun z => c * z) (hflat p (intrinsicFrameCLM g p u)).symm
        _ ≤ g.inner p (normalFrame g p u) (normalFrame g p u) :=
          hlower p hp (normalFrame g p u)
        _ = ‖u‖ ^ 2 := normalFrame_normSq g p u
      have hsq : (Real.sqrt c * ‖intrinsicFrameCLM g p u‖) ^ 2 ≤ ‖u‖ ^ 2 := by
        rwa [mul_pow, Real.sq_sqrt hc.le]
      have hle := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg _))
        (norm_nonneg u)).mp hsq
      exact (mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr hc)).mp (hle.trans_lt hu)
    have hsrcv := hsource q p (normalFrame g p v) hpq
      ((hvel v (by simpa only [Metric.mem_ball, dist_zero_right] using hv)).trans_le
        (Finset.inf'_le δ hqt))
    have hsrcw := hsource q p (normalFrame g p w) hpq
      ((hvel w (by simpa only [Metric.mem_ball, dist_zero_right] using hw)).trans_le
        (Finset.inf'_le δ hqt))
    have hdiag : diagExp g hnorm (⟨p, normalFrame g p v⟩ : TangentBundle 𝓘(ℝ, E) E) =
        diagExp g hnorm (⟨p, normalFrame g p w⟩ : TangentBundle 𝓘(ℝ, E) E) :=
      Prod.ext rfl heq
    have htotal := (standardDiagonalInverseBranch g hnorm q).hom.injOn hsrcv hsrcw
      (((standardDiagonalInverseBranch g hnorm q).hom_eq hsrcv).trans
        (hdiag.trans ((standardDiagonalInverseBranch g hnorm q).hom_eq hsrcw).symm))
    apply (normalFrame g p).injective
    exact congrArg (fun u : TangentBundle 𝓘(ℝ, E) E => (u.2 : E)) htotal
  · refine ⟨1, zero_lt_one, fun p hp => ?_⟩
    have hno := Finset.not_nonempty_iff_eq_empty.mp hne
    have hempty : p ∈ (∅ : Set E) := by
      simpa only [hno, Finset.notMem_empty, iUnion_of_empty, iUnion_empty] using hcover hp
    exact hempty.elim

theorem intrinsicInjectivityRadius_pos (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hg : RiemannianMetricComplete g) (p : E) :
    0 < intrinsicInjectivityRadius g hg p := by
  obtain ⟨ρ, hρ, hbound⟩ :=
    exists_pos_le_intrinsicInjectivityRadius_on_compact g hg (K := {p}) isCompact_singleton
  exact (ENNReal.ofReal_pos.mpr hρ).trans_le (hbound p (mem_singleton p))

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/CompactInjectivity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/IntrinsicInjectivityRadius.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian

variable {E F M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace F] {I : ModelWithCorners ℝ E F} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
def intrinsicInjectivityRadiusOf
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g) (p : M) : ENNReal := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let metricSpace : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := metricSpace.toPseudoEMetricSpace
  let : @CompleteSpace M metricSpace.toUniformSpace := hcomplete.complete
  have hnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) :=
    fun x v ↦ tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  exact intrinsicInjRadius (I := I) g hnorm p

@[simp] theorem intrinsicInjectivityRadiusOf_model_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete g) (p : E) :
    intrinsicInjectivityRadiusOf g hcomplete p = intrinsicInjectivityRadius g hcomplete p := by
  rfl

end DifferentialGeometry.Geometry.Riemannian

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/IntrinsicInjectivityRadius.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ReducedVolumeSetLower.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow

private theorem setVolume_density_factor (n : ℕ) (tau L : ℝ) (htau : 0 < tau) :
    Real.exp (-L - ((n : ℝ) / 2) * Real.log tau -
        ((n : ℝ) / 2) * Real.log (4 * Real.pi)) =
      (4 * Real.pi * tau) ^ (-(n : ℝ) / 2) * Real.exp (-L) := by
  have hpi : 0 < 4 * Real.pi := by positivity
  rw [Real.rpow_def_of_pos (mul_pos hpi htau), ← Real.exp_add,
    Real.log_mul hpi.ne' htau.ne']
  congr 1
  ring

private theorem setVolume_density_factor_pos (n : ℕ) (tau L : ℝ) (htau : 0 < tau) :
    0 < (4 * Real.pi * tau) ^ (-(n : ℝ) / 2) * Real.exp (-L) :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

section General

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem redVolume_set_lower
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (x : M)
    (tau L : ℝ) (htau : 0 < tau) {A : Set M} (hA : MeasurableSet A)
    (hL : ∀ y ∈ A, redLength S T x y tau ≤ L) :
    riemannianVolumeMeasure (I := I) (M := M) (S.base.metric (T - tau)) A *
        ENNReal.ofReal ((4 * Real.pi * tau) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-L)) ≤
      DifferentialGeometry.PDE.RicciFlow.redVolume S T x tau := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric (T - tau))
  let c := (4 * Real.pi * tau) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-L)
  have hc : ∀ y ∈ A, ENNReal.ofReal c ≤ ENNReal.ofReal (redDensity S T x y tau) := by
    intro y hy
    apply ENNReal.ofReal_le_ofReal
    rw [show c = Real.exp (-L - ((Module.finrank ℝ E : ℝ) / 2) * Real.log tau -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) from
      (setVolume_density_factor (Module.finrank ℝ E) tau L htau).symm]
    unfold redDensity
    apply Real.exp_le_exp.mpr
    linarith [hL y hy]
  calc
    μ A * ENNReal.ofReal c = ENNReal.ofReal c * μ A := mul_comm _ _
    _ = ∫⁻ _y in A, ENNReal.ofReal c ∂μ := by rw [setLIntegral_const]
    _ ≤ ∫⁻ y in A, ENNReal.ofReal (redDensity S T x y tau) ∂μ :=
      setLIntegral_mono' hA hc
    _ ≤ ∫⁻ y, ENNReal.ofReal (redDensity S T x y tau) ∂μ := by
      simpa using lintegral_mono_set (subset_univ A)
    _ = DifferentialGeometry.PDE.RicciFlow.redVolume S T x tau := rfl

theorem redVolume_toReal_set_lower
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (x : M)
    (tau L : ℝ) (htau : 0 < tau) {A : Set M} (hA : MeasurableSet A)
    (hL : ∀ y ∈ A, redLength S T x y tau ≤ L)
    (hfinite : DifferentialGeometry.PDE.RicciFlow.redVolume S T x tau ≠ ⊤) :
    riemannianVolumeMeasure (I := I) (M := M) (S.base.metric (T - tau)) A ≠ ⊤ ∧
      (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric (T - tau)) A).toReal *
          ((4 * Real.pi * tau) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-L)) ≤
        (DifferentialGeometry.PDE.RicciFlow.redVolume S T x tau).toReal := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric (T - tau))
  let c := (4 * Real.pi * tau) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-L)
  have hc : 0 < c := setVolume_density_factor_pos (Module.finrank ℝ E) tau L htau
  have hlow : μ A * ENNReal.ofReal c ≤ DifferentialGeometry.PDE.RicciFlow.redVolume S T x tau :=
    redVolume_set_lower S T x tau L htau hA hL
  have hprod : μ A * ENNReal.ofReal c ≠ ⊤ := ne_top_of_le_ne_top hfinite hlow
  have hAfinite : μ A ≠ ⊤ := by
    intro htop
    apply hprod
    rw [htop, ENNReal.top_mul (ne_of_gt (ENNReal.ofReal_pos.mpr hc))]
  have hreal := ENNReal.toReal_mono hfinite hlow
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at hreal
  exact ⟨hAfinite, hreal⟩

end General

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ReducedVolumeSetLower.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CompleteInitialCurvatureControl.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Integral.Measure
open scoped BigOperators ContDiff Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem initialControl_gram_continuous
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : {t : ℝ // t ∈ D.carrier} × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (S.base.metric q.1.1) x₀ q.2 i j)
        {q : {t : ℝ // t ∈ D.carrier} × M |
          q.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet} := by
  intro x₀ i j
  rw [continuousOn_iff_continuous_domRestrict]
  have hslot : ∀ k : Fin 2, Continuous
      (fun p : {q : {t : ℝ // t ∈ D.carrier} × M //
          q.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet} ↦
        TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y) p.1.2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (if k = 0 then i else j) p.1.2)) := by
    intro k
    exact (DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) x₀ (if k = 0 then i else j)).continuousOn.comp_continuous
      (continuous_snd.comp continuous_subtype_val) (fun p ↦ p.2)
  have hev := hS.smoothMetric.metricTensor_cont.eval_continuous
    (P := {q : {t : ℝ // t ∈ D.carrier} × M //
      q.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet})
    (τ := fun p ↦ p.1.1.1) (b := fun p ↦ p.1.2)
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    (fun p ↦ p.1.1.2) (continuous_snd.comp continuous_subtype_val) hslot
  refine hev.congr ?_
  intro p
  change metricTensorField (S.base.metric p.1.1.1) p.1.2
    (fun k : Fin 2 ↦ DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀
      (if k = 0 then i else j) p.1.2) =
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (S.base.metric p.1.1.1) x₀ p.1.2 i j
  rw [metricTensorField_apply, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem initialControl_rmNormSq_continuousOn_carrier
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) :
    ContinuousOn (fun p : ℝ × M ↦
      normSq0S (I := I) (S.base.metric p.1) p.2 4 (S.base.rm04 p.1 p.2))
      (D.carrier ×ˢ (univ : Set M)) := by
  have hnorm := DifferentialGeometry.Analysis.Spectral.normSq0S_family_continuousOn
    (I := I) S.base.metric (fun t x ↦ S.base.rm04 t x)
      (initialControl_gram_continuous S hS) hS.rm04Cont
  rw [continuousOn_iff_continuous_domRestrict]
  have hmap : Continuous (fun p : D.carrier ×ˢ (univ : Set M) ↦
      ((⟨p.1.1, p.2.1⟩ : D.carrier), p.1.2)) :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  apply (hnorm.comp hmap).congr
  intro p
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem initialControl_rmNormSq_time_continuous
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (hslab : Icc (0 : ℝ) T ⊆ D.carrier) (x : M) :
    ContinuousOn (fun r : ℝ ↦
      normSq0S (I := I) (S.base.metric r) x 4 (S.base.rm04 r x)) (Icc (0 : ℝ) T) := by
  exact (initialControl_rmNormSq_continuousOn_carrier S hS).comp
    (f := fun r : ℝ ↦ (r, x))
    (continuous_id.prodMk continuous_const).continuousOn
    (fun r hr ↦ ⟨hslab hr, mem_univ x⟩)

private theorem initialControl_regular_slab
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (hT : 0 < T) (K : ℝ)
    (hcontrol : T ≤ compactCurvatureControlTime (Module.finrank ℝ E) K)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric 0))
    (hslab : Icc (0 : ℝ) T ⊆ D.carrier)
    (hregular : Ioc (0 : ℝ) T ⊆ D.regular)
    (hbounded : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ B)
    (hinit : ∀ x : M,
      normSq0S (I := I) (S.base.metric 0) x 4 (S.base.rm04 0 x) ≤ K ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ 2 * K ^ 2 + 1 := by
  let u := nablaKRm04NormSqIntrinsic (I := I) S 0
  let c := rmTowerCost (Module.finrank ℝ E) 0
  have hc : 0 ≤ c := rmTowerCost_nonneg _ _
  have hu : ContinuousOn (fun p : ℝ × M ↦ u p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) := by
    simpa only [u, nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero, Nat.add_zero] using
      (initialControl_rmNormSq_continuousOn_carrier S hS).mono
        (prod_mono hslab subset_rfl)
  have hreg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (hp : 0 < t) : t ∈ D.regular :=
    hregular ⟨hp, ht.2⟩
  have htime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (hp : 0 < t) (x : M) :
      DifferentiableWithinAt ℝ (fun r ↦ u r x) (Icc (0 : ℝ) T) t := by
    obtain ⟨d, hd, _⟩ := towerHeatBoundOn_of_solution S hS 0 ⟨t, hreg t ht hp⟩ x
    exact (hd.mono hslab).differentiableWithinAt
  have hheat (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (hp : 0 < t) (x : M) :
      parabolicOperatorWithDrift (flowG S) T (fun _ _ ↦ 0) u t x ≤
        -2 * nablaKRm04NormSqIntrinsic S 1 t x + c * (u t x + 1) ^ 2 := by
    obtain ⟨d, hd, hle⟩ := towerHeatBoundOn_of_solution S hS 0 ⟨t, hreg t ht hp⟩ x
    have hderiv := (hd.mono hslab).derivWithin ((uniqueDiffOn_Icc hT) t ht)
    rw [parabolicOperatorWithDrift_eq, hderiv, heatOperatorWithDrift_zero_drift]
    change d - nablaKNormLap S 0 t x ≤ _
    have hnonneg : 0 ≤ u t x := nablaKRm04NormSqIntrinsic_nonneg S 0 t x
    have hs := Real.sq_sqrt hnonneg
    have hroot : Real.sqrt (u t x) ≤ u t x + 1 := by
      apply Real.sqrt_le_iff.mpr
      constructor <;> nlinarith [sq_nonneg (u t x)]
    have hr : towerReactionSum (nablaKRm04NormSqIntrinsic S) c 0 t x =
        c * u t x * Real.sqrt (u t x) := by
      simp only [towerReactionSum, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, Nat.sub_zero]
      change c * Real.sqrt (u t x) * Real.sqrt (u t x) * Real.sqrt (u t x) = _
      calc
        _ = c * (Real.sqrt (u t x)) ^ 2 * Real.sqrt (u t x) := by ring
        _ = _ := by rw [hs]
    change d ≤ nablaKNormLap S 0 t x +
      (-2 * nablaKRm04NormSqIntrinsic S 1 t x +
        towerReactionSum (nablaKRm04NormSqIntrinsic S) c 0 t x) at hle
    rw [hr] at hle
    have hm := mul_le_mul_of_nonneg_left hroot (mul_nonneg hc hnonneg)
    nlinarith [mul_nonneg hc (show 0 ≤ u t x + 1 by linarith)]
  obtain ⟨B₀, hB₀⟩ := hbounded
  let B : ℝ := max 0 B₀
  have hB : 0 ≤ B := le_max_left _ _
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : M) : u t x ≤ B :=
    (hB₀ t ht x).trans (le_max_right _ _)
  have hcut := nonempty_shi_barrier_cutoff_data_of_solution S hS hT hslab hregular
    hcomplete hB hbound
  have hb := DifferentialGeometry.Analysis.scalar_quadratic_reaction_bound_cutoffs
    (flowG S) T hT u (nablaKRm04NormSqIntrinsic S 1) c (K ^ 2) B
    hc (sq_nonneg K) hB
    (compactCurvatureControlTime_reaction_bound (Module.finrank ℝ E) K T hcontrol)
    hu htime (fun t _ _ ↦ nablaKNorm_smooth S t 0) hbound
    (fun t _ x ↦ nablaKRm04NormSqIntrinsic_nonneg S 1 t x)
    (fun t _ _ x ↦ towerNorm_grad_le S 0 t x) hheat hinit hcut
  exact hb

theorem curvature_normSq_bound_from_initial_complete
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (hT : 0 ≤ T) (K : ℝ)
    (hcontrol : T ≤ compactCurvatureControlTime (Module.finrank ℝ E) K)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric 0))
    (hslab : Icc (0 : ℝ) T ⊆ D.carrier)
    (hregular : Ioo (0 : ℝ) T ⊆ D.regular)
    (hbounded : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ B)
    (hinit : ∀ x : M,
      normSq0S (I := I) (S.base.metric 0) x 4 (S.base.rm04 0 x) ≤ K ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ 2 * K ^ 2 + 1 := by
  by_cases hp : 0 < T
  · intro t ht x
    have hb : ∀ r ∈ Ico (0 : ℝ) T,
        normSq0S (I := I) (S.base.metric r) x 4 (S.base.rm04 r x) ≤ 2 * K ^ 2 + 1 := by
      intro r hr
      let tau := (r + T) / 2
      have htau : 0 < tau := by dsimp only [tau]; linarith [hr.1]
      have htauT : tau < T := by dsimp only [tau]; linarith [hr.2]
      have hrtau : r ≤ tau := by dsimp only [tau]; linarith [hr.2]
      have hsub : Icc (0 : ℝ) tau ⊆ Icc (0 : ℝ) T :=
        fun q hq ↦ ⟨hq.1, hq.2.trans htauT.le⟩
      have hbounded' : ∃ B : ℝ, ∀ q ∈ Icc (0 : ℝ) tau, ∀ y : M,
          normSq0S (I := I) (S.base.metric q) y 4 (S.base.rm04 q y) ≤ B := by
        obtain ⟨B, hB⟩ := hbounded
        exact ⟨B, fun q hq y ↦ hB q (hsub hq) y⟩
      exact initialControl_regular_slab S hS tau htau K (htauT.le.trans hcontrol)
        hcomplete (hsub.trans hslab)
        (fun q hq ↦ hregular ⟨hq.1, hq.2.trans_lt htauT⟩)
        hbounded' hinit r ⟨hr.1, hrtau⟩ x
    have hc : ContinuousOn
        (fun r : ℝ ↦ normSq0S (I := I) (S.base.metric r) x 4 (S.base.rm04 r x))
        (Icc (0 : ℝ) T) :=
      initialControl_rmNormSq_time_continuous S hS T hslab x
    have hclosure : closure (Ico (0 : ℝ) T) = Icc (0 : ℝ) T := closure_Ico hp.ne
    rw [← hclosure] at hc
    exact le_on_closure hb hc continuousOn_const (by rw [hclosure]; exact ht)
  · have hzero : T = 0 := le_antisymm (le_of_not_gt hp) hT
    subst T
    intro t ht x
    have htzero : t = 0 := le_antisymm ht.2 ht.1
    subst t
    exact (hinit x).trans (by nlinarith [sq_nonneg K])

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CompleteInitialCurvatureControl.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CompleteInitialGeometryControl.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem initialFan_metric_comparison_closed
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T α Q : ℝ) (hT : 0 ≤ T) (hTα : T ≤ α) (hQ : 0 ≤ Q)
    (hslab : Icc (0 : ℝ) T ⊆ D.carrier)
    (hregular : Ioo (0 : ℝ) T ⊆ D.regular)
    (hRic : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      |ricciTensor (I := I) (S.base.metric t) x v v| ≤
        Q * (S.base.metric t).inner x v v) :
    ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn univ (S.base.metric 0) (S.base.metric t)
        (Real.exp (2 * Q * α)) := by
  have hα : 0 ≤ α := hT.trans hTα
  have hΛ : 1 ≤ Real.exp (2 * Q * α) := Real.one_le_exp (by positivity)
  intro t ht
  refine ⟨hΛ, ?_⟩
  intro x _ v
  have hg0 : 0 ≤ (S.base.metric 0).inner x v v := by
    by_cases hv : v = 0
    · simp only [hv, map_zero, le_refl]
    · exact ((S.base.metric 0).pos x v hv).le
  by_cases hp : 0 < T
  · have hb : ∀ r ∈ Ico (0 : ℝ) T,
        (Real.exp (2 * Q * α))⁻¹ * (S.base.metric 0).inner x v v ≤
            (S.base.metric r).inner x v v ∧
          (S.base.metric r).inner x v v ≤
            Real.exp (2 * Q * α) * (S.base.metric 0).inner x v v := by
      intro r hr
      let τ := (r + T) / 2
      have hτ : 0 < τ := by dsimp only [τ]; linarith [hr.1]
      have hτT : τ < T := by dsimp only [τ]; linarith [hr.2]
      have hrτ : r ≤ τ := by dsimp only [τ]; linarith [hr.2]
      have hsub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) T :=
        fun s hs ↦ ⟨hs.1, hs.2.trans hτT.le⟩
      have hpde := metricPDE_Icc (I := I) S hS (hsub.trans hslab)
        (fun s hs ↦ hregular ⟨hs.1, hs.2.trans hτT⟩)
      have hh := metricEquiv_Icc (I := I) S.base.metric hpde
        (fun s hs y w ↦ hRic s (hsub hs) y w) r ⟨hr.1, hrτ⟩ x v
      simp only [sub_zero] at hh
      have hscale : 2 * Q * r ≤ 2 * Q * α :=
        mul_le_mul_of_nonneg_left (hr.2.le.trans hTα) (by positivity)
      constructor
      · have he : (Real.exp (2 * Q * α))⁻¹ ≤ Real.exp (-(2 * Q * r)) := by
          rw [← Real.exp_neg]
          exact Real.exp_le_exp.mpr (neg_le_neg hscale)
        exact (mul_le_mul_of_nonneg_right he hg0).trans hh.1
      · exact hh.2.trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hscale) hg0)
    have hc : ContinuousOn (fun r : ℝ ↦ (S.base.metric r).inner x v v)
        (Icc (0 : ℝ) T) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hev := hS.smoothMetric.metricTensor_cont.eval_continuous
        (P := {s : ℝ // s ∈ Icc (0 : ℝ) T}) (τ := Subtype.val)
        (b := fun _ ↦ x) continuous_subtype_val (fun p ↦ hslab p.2)
        continuous_const (v := fun _ _ ↦ v) (fun _ ↦ continuous_const)
      refine hev.congr ?_
      intro p
      simp only [metricTensorField_apply, SolutionOn.family_metric, Set.domRestrict]
    have hclosure : closure (Ico (0 : ℝ) T) = Icc (0 : ℝ) T := closure_Ico hp.ne
    rw [← hclosure] at hc
    exact ⟨le_on_closure (fun r hr ↦ (hb r hr).1) continuousOn_const hc
        (by rw [hclosure]; exact ht),
      le_on_closure (fun r hr ↦ (hb r hr).2) hc continuousOn_const
        (by rw [hclosure]; exact ht)⟩
  · have hzero : T = 0 := le_antisymm (le_of_not_gt hp) hT
    have htzero : t = 0 := le_antisymm (ht.2.trans hzero.le) ht.1
    subst t
    constructor
    · have hi : (Real.exp (2 * Q * α))⁻¹ ≤ (1 : ℝ) :=
        inv_le_one_of_one_le₀ hΛ
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hi hg0
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hΛ hg0

theorem metric_scalar_bounds_from_initial_complete
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (hT : 0 ≤ T) (K : ℝ)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric 0))
    (hslab : Icc (0 : ℝ) T ⊆ D.carrier)
    (hregular : Ioo (0 : ℝ) T ⊆ D.regular)
    (hbounded : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ B)
    (hinit : ∀ x : M,
      normSq0S (I := I) (S.base.metric 0) x 4 (S.base.rm04 0 x) ≤ K ^ 2) :
    ∀ t ∈ Icc (0 : ℝ)
        (min T (compactCurvatureControlTime (Module.finrank ℝ E) K)),
      MetricUniformEquivalentOn univ (S.base.metric 0) (S.base.metric t)
        (Real.exp (2 * ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (2 * K ^ 2 + 1)) *
          compactCurvatureControlTime (Module.finrank ℝ E) K)) ∧
      ∀ x : M, |S.scalar t x| ≤
        (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (2 * K ^ 2 + 1) := by
  let δ := compactCurvatureControlTime (Module.finrank ℝ E) K
  let τ := min T δ
  let Q := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (2 * K ^ 2 + 1)
  have hδ : 0 < δ := compactCurvatureControlTime_pos _ _
  have hτ : 0 ≤ τ := le_min hT hδ.le
  have hτT : τ ≤ T := min_le_left _ _
  have hτδ : τ ≤ δ := min_le_right _ _
  have hQ : 0 ≤ Q := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hsub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) T :=
    fun t ht ↦ ⟨ht.1, ht.2.trans hτT⟩
  have hregular' : Ioo (0 : ℝ) τ ⊆ D.regular :=
    fun t ht ↦ hregular ⟨ht.1, ht.2.trans_le hτT⟩
  have hbounded' : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) τ, ∀ x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ B := by
    obtain ⟨B, hB⟩ := hbounded
    exact ⟨B, fun t ht x ↦ hB t (hsub ht) x⟩
  have hcurv := curvature_normSq_bound_from_initial_complete S hS τ hτ K hτδ
    hcomplete (hsub.trans hslab) hregular' hbounded' hinit
  have hRic : ∀ t ∈ Icc (0 : ℝ) τ, ∀ x : M, ∀ v : TangentSpace I x,
      |ricciTensor (I := I) (S.base.metric t) x v v| ≤
        Q * (S.base.metric t).inner x v v :=
    fun t ht x v ↦ ricci_quadratic_form_bound_of_solution_curvature_bound
      (I := I) S x v (hcurv t ht x)
  have hmetric := initialFan_metric_comparison_closed S hS τ δ Q hτ hτδ hQ
    (hsub.trans hslab) hregular' hRic
  intro t ht
  refine ⟨hmetric t ht, ?_⟩
  intro x
  have hs := scalar_abs_le_rm (I := I) (S.base.metric t) x
  have hs' : |S.scalar t x| ≤ (Module.finrank ℝ E : ℝ) ^ 2 *
      Real.sqrt (normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x)) := by
    simpa only [SolutionOn.scalar, SolutionFamily.scalar, SolutionFamily.rm04,
      metricRm04_apply,
      show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E by rfl] using hs
  exact hs'.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (hcurv t ht x)) (sq_nonneg _))

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CompleteInitialGeometryControl.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InitialGeodesicArc.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

private theorem initialArc_velocity_affine
    (gamma : ℝ → M) (c a s : ℝ)
    (hgamma : MDifferentiableAt (modelWithCornersSelf ℝ ℝ) I gamma (c * (s - a))) :
    lVelocity (I := I) (fun r : ℝ ↦ gamma (c * (r - a))) s =
      c • lVelocity (I := I) gamma (c * (s - a)) := by
  let A : TangentSpace (modelWithCornersSelf ℝ ℝ) s →L[ℝ]
      TangentSpace (modelWithCornersSelf ℝ ℝ) (c * (s - a)) :=
    modelLinearMapToTangent
      (x := s) (y := c * (s - a)) (A := c • ContinuousLinearMap.id ℝ ℝ)
  have hclock : HasMFDerivAt (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ ℝ) (fun r : ℝ ↦ c * (r - a)) s A := by
    exact HasFDerivAt.hasMFDerivAt_model
      (((hasFDerivAt_id s).sub_const a).const_mul c)
  have hcomp := hgamma.hasMFDerivAt.comp s hclock
  have hmodel := congrArg tangentLinearMapToModel hcomp.mfderiv
  rw [tangentLinearMapToModel_comp] at hmodel
  have hA : tangentLinearMapToModel A = c • ContinuousLinearMap.id ℝ ℝ :=
    tangentLinearMapToModel_modelLinearMapToTangent
  rw [hA] at hmodel
  have happ := congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) hmodel
  have hfun : (gamma ∘ fun r : ℝ ↦ c * (r - a)) =
      (fun r : ℝ ↦ gamma (c * (r - a))) := rfl
  rw [hfun] at happ
  apply (tangentSpaceModelContinuousLinearEquiv
    (I := I) (gamma (c * (s - a)))).injective
  simpa only [lVelocity, tangentLinearMapToModel_apply,
    tangentSpaceModelContinuousLinearEquiv_apply,
    tangentSpaceModelContinuousLinearEquiv_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    Function.comp_apply, smul_apply, id_eq, map_smul] using happ

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem initialArc_exists_geodesic
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (q y : M) (hfin : riemannianEDistOf (I := I) g q y ≠ (⊤ : ENNReal))
    (a b : ℝ) (hab : a < b) :
    ∃ beta : ℝ → M,
      ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 beta ∧
      beta a = q ∧ beta b = y ∧
      ∀ s : ℝ,
        g.inner (beta s) (lVelocity (I := I) beta s) (lVelocity (I := I) beta s) =
          (riemannianEDistOf (I := I) g q y).toReal ^ 2 / (b - a) ^ 2 := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M :=
    (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro x v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hfin' : riemannianEDist I q y ≠ (⊤ : ENNReal) := by
    rwa [riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm] at hfin
  obtain ⟨v, hvend, hvnorm⟩ := minExp_of_ne_top (I := I) g hEnorm q y hfin'
  let gamma := intrinsicGeodesic (I := I) g hEnorm q v
  let beta : ℝ → M := fun s ↦ gamma ((b - a)⁻¹ * (s - a))
  have hgamma : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 gamma :=
    contMDiffOn_univ.mp (intrinsicGeodesic_contMDiffOn (I := I) g hEnorm q v)
  have hclock : ContMDiff (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ ℝ) 1 (fun s : ℝ ↦ (b - a)⁻¹ * (s - a)) := by
    exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff
  have hbeta : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 beta :=
    hgamma.comp hclock
  have hstart : beta a = q := by
    simp only [beta, sub_self, mul_zero, gamma, intrinsicGeodesic_zero]
  have hend : beta b = y := by
    simp only [beta, inv_mul_cancel₀ (sub_pos.mpr hab).ne']
    exact hvend
  have hnorm : Real.sqrt (g.inner q v v) =
      (riemannianEDistOf (I := I) g q y).toReal := by
    rw [riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
    exact hvnorm
  have hsq : g.inner q v v =
      (riemannianEDistOf (I := I) g q y).toReal ^ 2 := by
    rw [← hnorm, Real.sq_sqrt (gInner_self_nonneg (I := I) g q v)]
  refine ⟨beta, hbeta, hstart, hend, ?_⟩
  intro s
  have hvel := initialArc_velocity_affine gamma (b - a)⁻¹ a s
    (hgamma.mdifferentiableAt (by simp))
  have hspeed := intrinsicGeodesic_speedSq_eq (I := I) g hEnorm q v
    ((b - a)⁻¹ * (s - a))
  change g.inner (gamma ((b - a)⁻¹ * (s - a)))
    (lVelocity (I := I) gamma ((b - a)⁻¹ * (s - a)))
    (lVelocity (I := I) gamma ((b - a)⁻¹ * (s - a))) = g.inner q v v at hspeed
  change g.inner (gamma ((b - a)⁻¹ * (s - a)))
    (lVelocity (I := I) (fun r ↦ gamma ((b - a)⁻¹ * (r - a))) s)
    (lVelocity (I := I) (fun r ↦ gamma ((b - a)⁻¹ * (r - a))) s) = _
  rw [hvel, gInner_smul_self, hspeed, hsq]
  simp only [div_eq_mul_inv, inv_pow]
  ring

variable {D : RealTimeInterval}

theorem exists_initial_geodesic_arc_action_le
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (hT : 0 ≤ T) (K : ℝ)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric 0))
    (hslab : Icc (0 : ℝ) T ⊆ D.carrier)
    (hregular : Ioo (0 : ℝ) T ⊆ D.regular)
    (hbounded : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ B)
    (hinit : ∀ x : M,
      normSq0S (I := I) (S.base.metric 0) x 4 (S.base.rm04 0 x) ≤ K ^ 2)
    (q y : M) (r : ℝ) (hr : 0 < r)
    (hy : riemannianEDistOf (I := I) (S.base.metric 0) q y < ENNReal.ofReal r)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbT : b ^ 2 ≤ T)
    (hearly : T - a ^ 2 ≤ compactCurvatureControlTime (Module.finrank ℝ E) K) :
    ∃ beta : ℝ → M,
      ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 beta ∧
      beta a = q ∧ beta b = y ∧
      lRegularizedAction S T beta a b ≤
        Real.exp (2 * ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (2 * K ^ 2 + 1)) *
          compactCurvatureControlTime (Module.finrank ℝ E) K) * r ^ 2 / (2 * (b - a)) +
        (2 / 3 : ℝ) * ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (2 * K ^ 2 + 1)) *
          (b ^ 3 - a ^ 3) := by
  let δ := compactCurvatureControlTime (Module.finrank ℝ E) K
  let Q := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (2 * K ^ 2 + 1)
  let Λ := Real.exp (2 * Q * δ)
  have hΛ : 0 < Λ := Real.exp_pos _
  have hdelta : 0 < b - a := sub_pos.mpr hab
  have hfin : riemannianEDistOf (I := I) (S.base.metric 0) q y ≠ (⊤ : ENNReal) :=
    (hy.trans (ENNReal.ofReal_lt_top)).ne
  have hd : (riemannianEDistOf (I := I) (S.base.metric 0) q y).toReal ≤ r :=
    ENNReal.toReal_le_of_le_ofReal hr.le hy.le
  obtain ⟨beta, hbeta, hstart, hend, hspeed⟩ :=
    initialArc_exists_geodesic (S.base.metric 0) hcomplete q y hfin a b hab
  have hgeometry := metric_scalar_bounds_from_initial_complete S hS T hT K
    hcomplete hslab hregular hbounded hinit
  have hback : ∀ s ∈ Icc a b,
      T - s ^ 2 ∈ Icc (0 : ℝ) (min T δ) := by
    intro s hs
    have hs0 : 0 ≤ s := ha.trans hs.1
    have hasq : a ^ 2 ≤ s ^ 2 := (sq_le_sq₀ ha hs0).mpr hs.1
    have hbsq : s ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hs0 (ha.trans hab.le)).mpr hs.2
    refine ⟨sub_nonneg.mpr (hbsq.trans hbT), le_min (sub_le_self _ (sq_nonneg s)) ?_⟩
    exact (sub_le_sub_left hasq T).trans hearly
  have hLag : IntervalIntegrable (lRegularizedLagrangian S T beta) volume a b :=
    lRegLag_integrable_on_carrier S hS.smoothMetric ⟨hS.scalarCont⟩ T a b beta hbeta
      (fun s hs ↦ hslab ⟨(hback s (by simpa only [uIcc_of_le hab.le] using hs)).1,
        (hback s (by simpa only [uIcc_of_le hab.le] using hs)).2.trans (min_le_left _ _)⟩)
  let C : ℝ := Λ * r ^ 2 / (2 * (b - a) ^ 2)
  have hpotInt : IntervalIntegrable (fun s : ℝ ↦ 2 * s ^ 2 * Q) volume a b :=
    ((continuous_const.fun_mul (continuous_id.fun_pow 2)).mul continuous_const).intervalIntegrable a b
  have hpolyInt : IntervalIntegrable (fun s : ℝ ↦ C + 2 * s ^ 2 * Q) volume a b :=
    intervalIntegrable_const.add hpotInt
  have hpoint : ∀ s ∈ Icc a b, lRegularizedLagrangian S T beta s ≤ C + 2 * s ^ 2 * Q := by
    intro s hs
    have hgeom := hgeometry (T - s ^ 2) (hback s hs)
    have hspeedle : (S.base.metric 0).inner (beta s)
        (lVelocity (I := I) beta s) (lVelocity (I := I) beta s) ≤ r ^ 2 / (b - a) ^ 2 := by
      rw [hspeed s]
      exact div_le_div_of_nonneg_right
        ((sq_le_sq₀ ENNReal.toReal_nonneg hr.le).mpr hd) (sq_nonneg _)
    have hmetric := ((hgeom.1.2 (beta s) (mem_univ _) (lVelocity (I := I) beta s)).2).trans
      (mul_le_mul_of_nonneg_left hspeedle hΛ.le)
    have hscalar : S.scalar (T - s ^ 2) (beta s) ≤ Q :=
      (le_abs_self _).trans (hgeom.2 (beta s))
    have hpot := mul_le_mul_of_nonneg_left hscalar
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg s))
    calc
      lRegularizedLagrangian S T beta s ≤ (1 / 2 : ℝ) * (Λ * (r ^ 2 / (b - a) ^ 2)) +
          2 * s ^ 2 * Q :=
        add_le_add (mul_le_mul_of_nonneg_left hmetric (by norm_num)) hpot
      _ = C + 2 * s ^ 2 * Q := by
        dsimp only [C]
        field_simp [hdelta.ne']
  have hmono := intervalIntegral.integral_mono_on hab.le hLag hpolyInt hpoint
  have hpoly : (∫ s in a..b, C + 2 * s ^ 2 * Q) =
      Λ * r ^ 2 / (2 * (b - a)) + (2 / 3 : ℝ) * Q * (b ^ 3 - a ^ 3) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hpotInt,
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, integral_pow]
    simp only [smul_eq_mul]
    dsimp only [C]
    field_simp [hdelta.ne']
    ring
  rw [hpoly] at hmono
  exact ⟨beta, hbeta, hstart, hend, hmono⟩

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InitialGeodesicArc.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InitialReducedLength.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow

private theorem initialFan_early_algebra
    (Λ Q r b C : ℝ) (hΛ : 0 ≤ Λ) (hQ : 0 ≤ Q)
    (hr : 0 ≤ r) (hb : 0 < b) (hrb : r ≤ b) (hbC : b ^ 2 ≤ C) :
    (Λ * r ^ 2 / (2 * b) + (2 / 3 : ℝ) * Q * b ^ 3) / (2 * b) ≤
      Λ / 4 + Q * C / 3 := by
  have hsq : r ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hr hb.le).mpr hrb
  have hkin : Λ * r ^ 2 / (2 * b) ≤ Λ * b / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * b)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hsq hΛ]
  calc
    (Λ * r ^ 2 / (2 * b) + (2 / 3 : ℝ) * Q * b ^ 3) / (2 * b) ≤
        (Λ * b / 2 + (2 / 3 : ℝ) * Q * b ^ 3) / (2 * b) :=
      div_le_div_of_nonneg_right (add_le_add hkin le_rfl) (by positivity)
    _ = Λ / 4 + Q * b ^ 2 / 3 := by field_simp [hb.ne']; ring
    _ ≤ Λ / 4 + Q * C / 3 := by
      linarith only [mul_le_mul_of_nonneg_left hbC hQ]

private theorem initialFan_late_algebra
    (n Λ Q r a b δ : ℝ) (hn : 0 ≤ n) (hΛ : 0 ≤ Λ) (hQ : 0 ≤ Q)
    (ha : 0 < a) (hab : a < b) (hδ : 0 < δ) (hδeq : δ = b ^ 2 - a ^ 2) :
    (n * a + (Λ * r ^ 2 / (2 * (b - a)) +
      (2 / 3 : ℝ) * Q * (b ^ 3 - a ^ 3))) / (2 * b) ≤
      n / 2 + Λ * r ^ 2 / (2 * δ) + Q * δ := by
  have hb : 0 < b := ha.trans hab
  have hgap : 0 < b - a := sub_pos.mpr hab
  have hkin0 : 0 ≤ Λ * r ^ 2 := mul_nonneg hΛ (sq_nonneg r)
  have hden : δ ≤ 2 * b * (b - a) := by
    rw [hδeq]
    nlinarith only [sq_nonneg (b - a)]
  have hkin : Λ * r ^ 2 / (2 * (b - a)) ≤ Λ * r ^ 2 * b / δ := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * (b - a)) hδ).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hden hkin0]
  have habsq : a ^ 2 ≤ b ^ 2 := (sq_le_sq₀ ha.le hb.le).mpr hab.le
  have habmul : a * b ≤ b ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hab.le hb.le]
  have hcube : b ^ 3 - a ^ 3 ≤ 3 * b * δ := by
    calc
      b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + a * b + a ^ 2) := by ring
      _ ≤ (b - a) * (3 * b ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hgap.le
        linarith only [habsq, habmul]
      _ ≤ 3 * b * δ := by
        rw [hδeq]
        nlinarith only [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hb.le)
          (mul_nonneg ha.le hgap.le)]
  have hpot : (2 / 3 : ℝ) * Q * (b ^ 3 - a ^ 3) ≤ 2 * Q * b * δ := by
    nlinarith only [mul_le_mul_of_nonneg_left hcube
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) hQ)]
  apply (div_le_iff₀ (by positivity : 0 < 2 * b)).mpr
  calc
    n * a + (Λ * r ^ 2 / (2 * (b - a)) +
        (2 / 3 : ℝ) * Q * (b ^ 3 - a ^ 3)) ≤
        n * b + (Λ * r ^ 2 * b / δ + 2 * Q * b * δ) :=
      add_le_add (mul_le_mul_of_nonneg_left hab.le hn) (add_le_add hkin hpot)
    _ = (n / 2 + Λ * r ^ 2 / (2 * δ) + Q * δ) * (2 * b) := by
      field_simp [hδ.ne']
      ring

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  {D : RealTimeInterval}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem redLength_initial_ball_early
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (hT : 0 < T) (K : ℝ)
    (hsmall : T ≤ compactCurvatureControlTime (Module.finrank ℝ E) K)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric 0))
    (hslab : Icc (0 : ℝ) T ⊆ D.carrier)
    (hregular : Ioo (0 : ℝ) T ⊆ D.regular)
    (hbounded : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ B)
    (hinit : ∀ z : M,
      normSq0S (I := I) (S.base.metric 0) z 4 (S.base.rm04 0 z) ≤ K ^ 2)
    (x : M) (r : ℝ) (hr : 0 < r) (y : M)
    (hy : riemannianEDistOf (I := I) (S.base.metric 0) x y <
      ENNReal.ofReal (min r (Real.sqrt T))) :
    redLength S T x y T ≤
      Real.exp (2 * ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (2 * K ^ 2 + 1)) *
        compactCurvatureControlTime (Module.finrank ℝ E) K) / 4 +
      ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (2 * K ^ 2 + 1)) *
        compactCurvatureControlTime (Module.finrank ℝ E) K / 3 := by
  let C := compactCurvatureControlTime (Module.finrank ℝ E) K
  let Q := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (2 * K ^ 2 + 1)
  let Λ := Real.exp (2 * Q * C)
  let b := Real.sqrt T
  let R := min r b
  have hb : 0 < b := Real.sqrt_pos.mpr hT
  have hb2 : b ^ 2 = T := Real.sq_sqrt hT.le
  have hR : 0 < R := lt_min hr hb
  have hQ : 0 ≤ Q := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨beta, hbeta, hbeta0, hbetab, hact⟩ :=
    exists_initial_geodesic_arc_action_le S hS T hT.le K hcomplete hslab hregular
      hbounded hinit x y R hR hy 0 b le_rfl hb hb2.le (by simpa using hsmall)
  have hact' : lRegularizedAction S T beta 0 b ≤
      Λ * R ^ 2 / (2 * b) + (2 / 3 : ℝ) * Q * b ^ 3 := by
    simpa only [sub_zero, zero_pow (by norm_num : 3 ≠ 0)] using hact
  have hback : ∀ s ∈ Icc (0 : ℝ) b, T - s ^ 2 ∈ D.carrier := by
    intro s hs
    have hs2 : s ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hs.1 hb.le).mpr hs.2
    apply hslab
    exact ⟨by linarith only [hs2, hb2], sub_le_self T (sq_nonneg s)⟩
  obtain ⟨B, hB⟩ := hbounded
  have hRm : ∀ t ∈ Icc (T - b ^ 2) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ B := by
    simpa only [hb2, sub_self] using hB
  have hcostSet := lCost_competitors_bddBelow_of_rm_on_carrier
    S hS B T b hb.le x y hback hRm
  rw [hb2] at hcostSet
  have hcost : lCost S T x y T ≤ lRegularizedAction S T beta 0 b := by
    unfold lCost
    apply csInf_le hcostSet
    refine ⟨beta, hbeta, hbeta0, hbetab, ?_⟩
    exact lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T beta T hT.le
  change lCost S T x y T / (2 * b) ≤ Λ / 4 + Q * C / 3
  exact (div_le_div_of_nonneg_right (hcost.trans hact') (by positivity)).trans
    (initialFan_early_algebra Λ Q R b C (Real.exp_pos _).le hQ hR.le hb
      (min_le_right _ _) (by simpa only [hb2] using hsmall))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_redLength_initial_ball_late [ConnectedSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T K : ℝ)
    (hlate : compactCurvatureControlTime (Module.finrank ℝ E) K ≤ T)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric 0))
    (hslab : Icc (0 : ℝ) T ⊆ D.carrier)
    (hregular : Ioc (0 : ℝ) T ⊆ D.regular)
    (hbounded : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ B)
    (hinit : ∀ z : M,
      normSq0S (I := I) (S.base.metric 0) z 4 (S.base.rm04 0 z) ≤ K ^ 2)
    (x : M) :
    ∃ q : M, ∀ r : ℝ, 0 < r → ∀ y : M,
      riemannianEDistOf (I := I) (S.base.metric 0) q y < ENNReal.ofReal r →
      redLength S T x y T ≤ (Module.finrank ℝ E : ℝ) / 2 +
        Real.exp (2 * ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (2 * K ^ 2 + 1)) *
          compactCurvatureControlTime (Module.finrank ℝ E) K) * r ^ 2 /
          (2 * (compactCurvatureControlTime (Module.finrank ℝ E) K / 2)) +
        ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (2 * K ^ 2 + 1)) *
          (compactCurvatureControlTime (Module.finrank ℝ E) K / 2) := by
  let C := compactCurvatureControlTime (Module.finrank ℝ E) K
  let δ := C / 2
  let Q := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (2 * K ^ 2 + 1)
  let Λ := Real.exp (2 * Q * C)
  let tau := T - δ
  let sigma := T - δ / 2
  have hC : 0 < C := compactCurvatureControlTime_pos _ _
  have hδ : 0 < δ := half_pos hC
  have hT : 0 < T := hC.trans_le hlate
  have htau : 0 < tau := by dsimp only [tau, δ]; linarith only [hlate, hC]
  have htausigma : tau < sigma := by dsimp only [tau, sigma]; linarith only [hδ]
  have hQ : 0 ≤ Q := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨B, hB⟩ := hbounded
  have hRic : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : M, ∀ v : TangentSpace I z,
      |ricciTensor (I := I) (S.base.metric t) z v v| ≤
        ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt B) *
          (S.base.metric t).inner z v v :=
    fun t ht z v ↦ ricci_quadratic_form_bound_of_solution_curvature_bound
      (I := I) S z v (hB t ht z)
  have hcompleteT : RiemannianMetricComplete (I := I) (S.base.metric T) :=
    complete_of_ricBound S hS hslab hregular
      (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg B)) hRic hcomplete ⟨hT.le, le_rfl⟩
  have hregSigma : Icc (T - sigma) T ⊆ D.regular := by
    intro t ht
    apply hregular
    refine ⟨?_, ht.2⟩
    dsimp only [sigma] at ht
    linarith only [ht.1, hδ]
  have hRmSigma : ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ B := by
    intro t ht z
    apply hB t ⟨?_, ht.2⟩ z
    dsimp only [sigma] at ht
    linarith only [ht.1, hδ]
  obtain ⟨q0, hq0⟩ := exists_redLen_le S hS B T sigma tau hcompleteT
    htau htausigma hregSigma hRmSigma x
  have hsub : Icc (T - tau) T ⊆ Icc (T - sigma) T := by
    intro t ht
    exact ⟨(sub_le_sub_left htausigma.le T).trans ht.1, ht.2⟩
  obtain ⟨q, Z, hmin, hend, _hval, hminimum⟩ :=
    exists_redMin_vec S hS B T hcompleteT tau htau
      (hsub.trans hregSigma) (fun t ht z ↦ hRmSigma t (hsub ht) z) x
  have hq : redLength S T x q tau ≤ (Module.finrank ℝ E : ℝ) / 2 :=
    (hminimum q0).trans hq0
  let a := Real.sqrt tau
  let b := Real.sqrt T
  let alpha := lRegularizedCurve S T x Z
  have ha : 0 < a := Real.sqrt_pos.mpr htau
  have hb : 0 < b := Real.sqrt_pos.mpr hT
  have ha2 : a ^ 2 = tau := Real.sq_sqrt htau.le
  have hb2 : b ^ 2 = T := Real.sq_sqrt hT.le
  have hab : a < b := by
    apply (sq_lt_sq₀ ha.le hb.le).mp
    rw [ha2, hb2]
    dsimp only [tau]
    linarith only [hδ]
  have hδeq : δ = b ^ 2 - a ^ 2 := by rw [ha2, hb2]; dsimp only [tau]; ring
  have hminSpec := (mem_lMinDomain S T x Z tau).mp hmin
  obtain ⟨_htau, _htau0, haDom⟩ :=
    (mem_lExpPosDom S T x Z tau).mp hminSpec.1
  have halpha : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 alpha (Icc (0 : ℝ) a) :=
    lRegularizedCurve_c1On S hS T x Z haDom
  have halpha0 : alpha 0 = x := lRegularizedCurve_zero S T x Z
  have halphaa : alpha a = q := hend
  have hheadEq : lRegularizedAction S T alpha 0 a = lCost S T x q tau := by
    calc
      lRegularizedAction S T alpha 0 a =
          lLength S T (fun s : ℝ ↦ lExp S T x Z s) 0 tau := by
        change lRegularizedAction S T alpha 0 (Real.sqrt tau) =
          lLength S T (squareRootReparametrization alpha) 0 tau
        exact (lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T alpha tau htau.le).symm
      _ = lCost S T x q tau := by rw [hminSpec.2, hend]
  have hhead : lRegularizedAction S T alpha 0 a ≤ (Module.finrank ℝ E : ℝ) * a := by
    rw [hheadEq]
    have hcost := (div_le_iff₀ (by positivity : 0 < 2 * a)).mp hq
    nlinarith only [hcost]
  have hback : ∀ s ∈ Icc (0 : ℝ) b, T - s ^ 2 ∈ D.carrier := by
    intro s hs
    have hs2 : s ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hs.1 hb.le).mpr hs.2
    apply hslab
    exact ⟨by linarith only [hs2, hb2], sub_le_self T (sq_nonneg s)⟩
  have hRmBack : ∃ B : ℝ, ∀ t ∈ Icc (T - b ^ 2) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ B := by
    refine ⟨B, ?_⟩
    simpa only [hb2, sub_self] using hB
  refine ⟨q, ?_⟩
  intro r hr y hy
  obtain ⟨beta, hbeta, hbetaa, hbetab, htail⟩ :=
    exists_initial_geodesic_arc_action_le S hS T hT.le K hcomplete hslab
      (fun t ht ↦ hregular ⟨ht.1, ht.2.le⟩) ⟨B, hB⟩ hinit
      q y r hr hy a b ha.le hab hb2.le (by
        rw [ha2]
        dsimp only [tau, δ]
        linarith only [hC])
  have hjoin := lCost_le_join_on_carrier_of_bounded_rm S hS T b ha hab
    alpha beta halpha hbeta.contMDiffOn (halphaa.trans hbetaa.symm) hback hRmBack
  rw [halpha0, hbetab, hb2] at hjoin
  have hcost : lCost S T x y T ≤ (Module.finrank ℝ E : ℝ) * a +
      (Λ * r ^ 2 / (2 * (b - a)) + (2 / 3 : ℝ) * Q * (b ^ 3 - a ^ 3)) :=
    hjoin.trans (add_le_add hhead htail)
  change lCost S T x y T / (2 * b) ≤
    (Module.finrank ℝ E : ℝ) / 2 + Λ * r ^ 2 / (2 * δ) + Q * δ
  exact (div_le_div_of_nonneg_right hcost (by positivity)).trans
    (initialFan_late_algebra (Module.finrank ℝ E) Λ Q r a b δ
      (Nat.cast_nonneg _) (Real.exp_pos _).le hQ ha hab hδ hδeq)

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InitialReducedLength.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InitialVolumeLower.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Riemannian
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow

def initialReducedVolumeLowerCoeff (n : ℕ) (H K c : ℝ) : ℝ :=
  let r₀ := min (c / 2) (intrinsicNormalMetricRadius n K)
  let C := compactCurvatureControlTime n K
  let δ := C / 2
  let Q := (n : ℝ) ^ 2 * Real.sqrt (2 * K ^ 2 + 1)
  let Λ := Real.exp (2 * Q * C)
  let L := max (Λ / 4 + Q * C / 3)
    ((n : ℝ) / 2 + Λ * r₀ ^ 2 / (2 * δ) + Q * δ)
  intrinsicBallVolumeCoeff n *
    min (r₀ ^ n * (4 * Real.pi * H) ^ (-(n : ℝ) / 2))
      ((4 * Real.pi) ^ (-(n : ℝ) / 2)) * Real.exp (-L)

theorem initialReducedVolumeLowerCoeff_pos (n : ℕ) (H K c : ℝ)
    (hH : 0 < H) (hK : 0 < K) (hc : 0 < c) :
    0 < initialReducedVolumeLowerCoeff n H K c := by
  have hr : 0 < min (c / 2) (intrinsicNormalMetricRadius n K) :=
    lt_min (half_pos hc) (intrinsicNormalMetricRadius_pos n K hK.le)
  unfold initialReducedVolumeLowerCoeff
  exact mul_pos
    (mul_pos (intrinsicBallVolumeCoeff_pos n)
      (lt_min
        (mul_pos (pow_pos hr n) (Real.rpow_pos_of_pos (by positivity) _))
        (Real.rpow_pos_of_pos (by positivity) _)))
    (Real.exp_pos _)

private theorem initialVolume_gaussian_sqrt_cancel (n : ℕ) (T : ℝ) (hT : 0 < T) :
    Real.sqrt T ^ n * (4 * Real.pi * T) ^ (-(n : ℝ) / 2) =
      (4 * Real.pi) ^ (-(n : ℝ) / 2) := by
  have hpow : T ^ ((n : ℝ) / 2) = Real.sqrt T ^ n := by
    rw [Real.rpow_div_two_eq_sqrt (n : ℝ) hT.le, Real.rpow_natCast]
  have hcancel : T ^ ((n : ℝ) / 2) * T ^ (-(n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hT, show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  rw [Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) hT.le, ← hpow]
  calc
    T ^ ((n : ℝ) / 2) *
        ((4 * Real.pi) ^ (-(n : ℝ) / 2) * T ^ (-(n : ℝ) / 2)) =
        (4 * Real.pi) ^ (-(n : ℝ) / 2) *
          (T ^ ((n : ℝ) / 2) * T ^ (-(n : ℝ) / 2)) := by ring
    _ = (4 * Real.pi) ^ (-(n : ℝ) / 2) := by rw [hcancel, mul_one]

private theorem initialVolume_gaussian_floor
    (n : ℕ) (r₀ H T : ℝ) (hr₀ : 0 < r₀) (hT : 0 < T) (hTH : T ≤ H) :
    min (r₀ ^ n * (4 * Real.pi * H) ^ (-(n : ℝ) / 2))
        ((4 * Real.pi) ^ (-(n : ℝ) / 2)) ≤
      (min r₀ (Real.sqrt T)) ^ n * (4 * Real.pi * T) ^ (-(n : ℝ) / 2) := by
  have hG : (4 * Real.pi * H) ^ (-(n : ℝ) / 2) ≤
      (4 * Real.pi * T) ^ (-(n : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 4 * Real.pi * T)
      (mul_le_mul_of_nonneg_left hTH (by positivity))
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by norm_num))
  by_cases hrT : r₀ ≤ Real.sqrt T
  · rw [min_eq_left hrT]
    exact (min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left hG (pow_nonneg hr₀.le n))
  · rw [min_eq_right (le_of_not_ge hrT), initialVolume_gaussian_sqrt_cancel n T hT]
    exact min_le_right _ _

variable {E F M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace F] {I : ModelWithCorners ℝ E F} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace F M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M] {D : RealTimeInterval}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem initial_reducedVolume_lower_connected
    (H K c : ℝ) (hH : 0 < H) (hK : 0 < K) (hc : 0 < c)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (hT : 0 < T) (hTH : T ≤ H)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric 0))
    (hslab : Icc (0 : ℝ) T ⊆ D.carrier)
    (hregular : Ioc (0 : ℝ) T ⊆ D.regular)
    (hbounded : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ B)
    (hinit : ∀ z : M,
      Real.sqrt (normSq0S (I := I) (S.base.metric 0) z 4 (S.base.rm04 0 z)) ≤ K)
    (hInj : ∀ p : M, ENNReal.ofReal c ≤
      intrinsicInjectivityRadiusOf (I := I) (S.base.metric 0) hcomplete p)
    (x : M) :
    ENNReal.ofReal (initialReducedVolumeLowerCoeff (Module.finrank ℝ E) H K c) ≤
      DifferentialGeometry.PDE.RicciFlow.redVolume S T x T := by
  let n := Module.finrank ℝ E
  let r₀ := min (c / 2) (intrinsicNormalMetricRadius n K)
  let C := compactCurvatureControlTime n K
  let δ := C / 2
  let Q := (n : ℝ) ^ 2 * Real.sqrt (2 * K ^ 2 + 1)
  let Λ := Real.exp (2 * Q * C)
  let Learly := Λ / 4 + Q * C / 3
  let Llate := (n : ℝ) / 2 + Λ * r₀ ^ 2 / (2 * δ) + Q * δ
  let L := max Learly Llate
  let omega := intrinsicBallVolumeCoeff n
  let m := min (r₀ ^ n * (4 * Real.pi * H) ^ (-(n : ℝ) / 2))
    ((4 * Real.pi) ^ (-(n : ℝ) / 2))
  have hr₀ : 0 < r₀ :=
    lt_min (half_pos hc) (intrinsicNormalMetricRadius_pos n K hK.le)
  have homega : 0 < omega := intrinsicBallVolumeCoeff_pos n
  have hm : 0 < m := lt_min
    (mul_pos (pow_pos hr₀ n) (Real.rpow_pos_of_pos (by positivity) _))
    (Real.rpow_pos_of_pos (by positivity) _)
  have hi : ∀ z : M,
      normSq0S (I := I) (S.base.metric 0) z 4 (S.base.rm04 0 z) ≤ K ^ 2 :=
    fun z ↦ (Real.sqrt_le_iff.mp (hinit z)).2
  have hfan : ∃ (q : M) (R : ℝ), 0 < R ∧ R ≤ r₀ ∧
      (∀ y : M, riemannianEDistOf (I := I) (S.base.metric 0) q y < ENNReal.ofReal R →
        redLength S T x y T ≤ L) ∧
      m ≤ R ^ n * (4 * Real.pi * T) ^ (-(n : ℝ) / 2) := by
    by_cases hsmall : T ≤ C
    · refine ⟨x, min r₀ (Real.sqrt T), lt_min hr₀ (Real.sqrt_pos.mpr hT),
        min_le_left _ _, ?_, initialVolume_gaussian_floor n r₀ H T hr₀ hT hTH⟩
      intro y hy
      have h : redLength S T x y T ≤ Learly :=
        redLength_initial_ball_early S hS T hT K hsmall hcomplete hslab
          (fun t ht ↦ hregular ⟨ht.1, ht.2.le⟩) hbounded hi x r₀ hr₀ y hy
      exact h.trans (le_max_left _ _)
    · obtain ⟨q, hq⟩ := exists_redLength_initial_ball_late S hS T K
        (le_of_not_ge hsmall) hcomplete hslab hregular hbounded hi x
      refine ⟨q, r₀, hr₀, le_rfl, ?_, ?_⟩
      · intro y hy
        exact (hq r₀ hr₀ y hy).trans (le_max_right _ _)
      · have hG : (4 * Real.pi * H) ^ (-(n : ℝ) / 2) ≤
            (4 * Real.pi * T) ^ (-(n : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 4 * Real.pi * T)
            (mul_le_mul_of_nonneg_left hTH (by positivity))
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by norm_num))
        exact (min_le_left _ _).trans
          (mul_le_mul_of_nonneg_left hG (pow_nonneg hr₀.le n))
  obtain ⟨q, R, hR, hRr₀, hL, hfloor⟩ := hfan
  let U : Set M :=
    {y | riemannianEDistOf (I := I) (S.base.metric 0) q y < ENNReal.ofReal R}
  have hU : MeasurableSet U := by
    have hdist : Continuous (fun y : M ↦
        riemannianEDistOf (I := I) (S.base.metric 0) q y) := by
      simpa only [riemannianEDistOf] using continuous_riemannianEDist (S.base.metric 0) q
    exact (isOpen_lt hdist continuous_const).measurableSet
  have hball : ENNReal.ofReal (omega * R ^ n) ≤
      riemannianVolumeMeasure (I := I) (M := M) (S.base.metric 0) U := by
    let g := S.base.metric 0
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : T3Space M := inferInstance
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let metricSpace : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    let : PseudoEMetricSpace M := metricSpace.toPseudoEMetricSpace
    let : @CompleteSpace M metricSpace.toUniformSpace := hcomplete.complete
    have hnorm : ∀ (p : M) (v : TangentSpace I p),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner p v v)) :=
      fun p v ↦ tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g p v
    have hRm : ∀ p : M,
        Real.sqrt (normSq0S (I := I) g p 4 (metricRm04At (I := I) g p)) ≤ K :=
      fun p ↦ hinit p
    have hInj' : ∀ p : M, ENNReal.ofReal c ≤ intrinsicInjRadius (I := I) g hnorm p := hInj
    have h := intrinsicBall_volume_ge_of_rm04_inj (I := I)
      K hK.le c hc g hnorm hRm hInj' q hR hRr₀
    simpa only [smallNormalBall, U, omega, n, g, riemannianEDistOf] using h
  have hset := redVolume_set_lower S T x T L hT hU hL
  have hset' : riemannianVolumeMeasure (I := I) (M := M) (S.base.metric 0) U *
      ENNReal.ofReal ((4 * Real.pi * T) ^ (-(n : ℝ) / 2) * Real.exp (-L)) ≤
        DifferentialGeometry.PDE.RicciFlow.redVolume S T x T := by
    simpa only [sub_self] using hset
  have hmass : omega * m ≤ (omega * R ^ n) * (4 * Real.pi * T) ^ (-(n : ℝ) / 2) := by
    nlinarith only [mul_le_mul_of_nonneg_left hfloor homega.le]
  have hGnonneg : 0 ≤ (4 * Real.pi * T) ^ (-(n : ℝ) / 2) :=
    (Real.rpow_pos_of_pos (by positivity) _).le
  change ENNReal.ofReal (omega * m * Real.exp (-L)) ≤ _
  calc
    ENNReal.ofReal (omega * m * Real.exp (-L)) =
        ENNReal.ofReal (omega * m) * ENNReal.ofReal (Real.exp (-L)) :=
      ENNReal.ofReal_mul (mul_nonneg homega.le hm.le)
    _ ≤ ENNReal.ofReal ((omega * R ^ n) * (4 * Real.pi * T) ^ (-(n : ℝ) / 2)) *
        ENNReal.ofReal (Real.exp (-L)) :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal hmass) _
    _ = ENNReal.ofReal (omega * R ^ n) *
        ENNReal.ofReal ((4 * Real.pi * T) ^ (-(n : ℝ) / 2) * Real.exp (-L)) := by
      rw [ENNReal.ofReal_mul (mul_nonneg homega.le (pow_nonneg hR.le n)),
        ENNReal.ofReal_mul hGnonneg, mul_assoc]
    _ ≤ riemannianVolumeMeasure (I := I) (M := M) (S.base.metric 0) U *
        ENNReal.ofReal ((4 * Real.pi * T) ^ (-(n : ℝ) / 2) * Real.exp (-L)) :=
      mul_le_mul_left hball _
    _ ≤ DifferentialGeometry.PDE.RicciFlow.redVolume S T x T := hset'

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InitialVolumeLower.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InitialVolumeHorizon.lean ======
section


set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

theorem initialReducedVolumeLowerCoeff_antitoneOn (n : ℕ) (K c : ℝ)
    (hK : 0 < K) (hc : 0 < c) :
    AntitoneOn (fun H : ℝ ↦ initialReducedVolumeLowerCoeff n H K c) (Ioi 0) := by
  have hr : 0 ≤ min (c / 2) (intrinsicNormalMetricRadius n K) :=
    (lt_min (half_pos hc) (intrinsicNormalMetricRadius_pos n K hK.le)).le
  intro H₁ hH₁ H₂ _hH₂ hH
  change 0 < H₁ at hH₁
  have hG : (4 * Real.pi * H₂) ^ (-(n : ℝ) / 2) ≤
      (4 * Real.pi * H₁) ^ (-(n : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 4 * Real.pi * H₁)
      (mul_le_mul_of_nonneg_left hH (by positivity))
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by norm_num))
  unfold initialReducedVolumeLowerCoeff
  apply mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left ?_ (intrinsicBallVolumeCoeff_pos n).le
  apply min_le_min ?_ le_rfl
  exact mul_le_mul_of_nonneg_left hG (pow_nonneg hr n)

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InitialVolumeHorizon.lean ======
