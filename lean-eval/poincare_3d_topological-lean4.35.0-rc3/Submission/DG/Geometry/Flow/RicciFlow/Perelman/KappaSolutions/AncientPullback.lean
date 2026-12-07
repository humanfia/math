-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Noncollapsing/Pullback.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Solutions/PointedPullback.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientPullback.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CrossModelBallTransport
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
import Submission.DG.Bundle.FiberBundleHausdorff
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Noncollapsing/Pullback.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open KappaSolutions
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {D : RealTimeInterval}

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by decide)

theorem FlowMetricBall.isSpatiallyKappaNoncollapsed_pullback
    (S : SolutionOn (I := J) (M := N) D) (Phi : M ≃ₘ⟮I, J⟯ N)
    {kappa : ℝ} {time : D.FlowTime}
    (hNC : ∀ B : FlowMetricBall S time, B.IsSpatiallyKappaNoncollapsed kappa)
    (B : FlowMetricBall (S.pullback Phi) time) :
    B.IsSpatiallyKappaNoncollapsed kappa := by
  intro hB
  let B' : FlowMetricBall S time := ⟨Phi B.center, B.radius, B.radius_pos⟩
  have hB' : B'.IsSpatiallyRmControlled := by
    intro y hy
    change y ∈ riemannianBallOf (I := J) (S.base.metric (time : ℝ))
      (Phi B.center) B.radius at hy
    rw [← image_riemannianBallOf_pullbackMetricCross
      (S.base.metric (time : ℝ)) Phi B.center B.radius] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hzB : z ∈ B.set := hz
    have h := hB z hzB
    change B.radius ^ 4 * normSq0S (I := I)
      (Diffeomorph.pullbackMetricCross (S.base.metric (time : ℝ)) Phi) z 4
      (metricRm04At (I := I)
        (Diffeomorph.pullbackMetricCross (S.base.metric (time : ℝ)) Phi) z) ≤ 1 at h
    rw [DifferentialGeometry.CheegerGromovCompactness.riemannNormSq_cross] at h
    exact h
  have hNC' := hNC B' hB'
  refine ⟨hNC'.1, ?_⟩
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F :=
    (Diffeomorph.mfderivToContinuousLinearEquiv Phi (by decide) B.center).toLinearEquiv.finrank_eq
  change ENNReal.ofReal kappa * ENNReal.ofReal B.radius ^ Module.finrank ℝ E ≤
    riemannianVolumeMeasure (I := I) (M := M)
      (Diffeomorph.pullbackMetricCross (S.base.metric (time : ℝ)) Phi)
      (riemannianBallOf (I := I)
        (Diffeomorph.pullbackMetricCross (S.base.metric (time : ℝ)) Phi) B.center B.radius)
  rw [hdim, riemannianBallOf_volume_pullbackMetricCross]
  exact hNC'.2

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Noncollapsing/Pullback.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Solutions/PointedPullback.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness.PointedFlowData

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open Bundle
open scoped _root_.Manifold ContDiff

universe u v uE uH uE' uH'
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {E' : Type uE'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {H' : Type uH'} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {D : RealTimeInterval}
  (F : PointedFlowData.{v, uE', uH'} (I := J) D)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

local instance pullbackTargetTopology : TopologicalSpace F.M := F.topology
local instance pullbackTargetCharted : ChartedSpace H' F.M := F.charted
local instance pullbackTargetSmooth : IsManifold J ∞ F.M := F.smooth
local instance pullbackTargetT2 : T2Space F.M := F.t2
local instance pullbackTargetSigmaCompact : SigmaCompactSpace F.M := F.sigmaCompact

def pullback (Phi : M ≃ₘ⟮I, J⟯ F.M) : PointedFlowData.{u, uE, uH} (I := I) D where
  M := M
  topology := inferInstance
  charted := inferInstance
  smooth := inferInstance
  sigmaCompact := inferInstance
  t2 := inferInstance
  t2TangentBundle := inferInstance
  basepoint := Phi.symm F.basepoint
  S := F.S.pullback Phi
  isSolution := F.isSolution.pullback F.S Phi

theorem pullback_rmNormSq (Phi : M ≃ₘ⟮I, J⟯ F.M) (t : ℝ) (x : M) :
    (F.pullback Phi).rmNormSq t x = F.rmNormSq t (Phi x) := by
  exact riemannNormSq_cross (F.S.base.metric t) Phi x

theorem pullback_complete (Phi : M ≃ₘ⟮I, J⟯ F.M) (t : ℝ)
    (hF : MetricComplete (F.atTime t)) :
    MetricComplete ((F.pullback Phi).atTime t) := by
  have hg : RiemannianMetricComplete (F.S.base.metric t) := ⟨hF⟩
  exact (RiemannianMetricComplete.pullbackCross (F.S.base.metric t) Phi hg).complete

end DifferentialGeometry.CheegerGromovCompactness.PointedFlowData
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Solutions/PointedPullback.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientPullback.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness.PointedFlowData

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open Bundle
open scoped _root_.Manifold ContDiff

universe u v uE uH uE' uH'
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {E' : Type uE'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {H' : Type uH'} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {D : RealTimeInterval}
  (F : PointedFlowData.{v, uE', uH'} (I := J) D)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [local instance] pullbackTargetTopology pullbackTargetCharted
  pullbackTargetSmooth pullbackTargetT2 pullbackTargetSigmaCompact

theorem pullback_nonnegativeCurvatureOperator (Phi : M ≃ₘ⟮I, J⟯ F.M) (t : ℝ)
    (hF : PointedFlowNonnegativeCurvatureOperator F t) :
    PointedFlowNonnegativeCurvatureOperator (F.pullback Phi) t := by
  change ∀ (x : M) (n : ℕ) (c : Fin n → ℝ)
    (v w : Fin n → TangentSpace I x),
    0 ≤ ∑ i, ∑ j, c i * c j *
      metricRm04At (Diffeomorph.pullbackMetricCross (F.S.base.metric t) Phi) x
        (vec4 (v i) (w i) (w j) (v j))
  intro x n c v w
  have hh := hF (Phi x) n c
    (fun i => mfderiv I J (Phi : M → F.M) x (v i))
    (fun i => mfderiv I J (Phi : M → F.M) x (w i))
  have hcurv (a b c d : TangentSpace I x) :
      metricRm04At (Diffeomorph.pullbackMetricCross (F.S.base.metric t) Phi) x
        (vec4 a b c d) = metricRm04At (F.S.base.metric t) (Phi x)
          (vec4 (mfderiv I J Phi x a) (mfderiv I J Phi x b)
            (mfderiv I J Phi x c) (mfderiv I J Phi x d)) := by
    simpa only [metricRm04StandardAt_apply] using
      metricRm04Standard_pullbackCross (F.S.base.metric t) Phi x a b c d
  simpa only [hcurv, SolutionFamily.rm04, metricRm04_apply] using hh

theorem pullback_scalarBounded (Phi : M ≃ₘ⟮I, J⟯ F.M) (C : ℝ)
    (hF : PointedFlowScalarBounded F C) :
    PointedFlowScalarBounded (F.pullback Phi) C := by
  change ∀ t ∈ D.carrier, ∀ x : M, _
  intro t ht x
  change 0 ≤ (F.S.pullback Phi).scalar t x ∧ (F.S.pullback Phi).scalar t x ≤ C
  rw [SolutionOn.pullback_scalar]
  exact hF t ht (Phi x)

theorem pullback_notFlat (Phi : M ≃ₘ⟮I, J⟯ F.M)
    (hF : PointedFlowNotFlat F) : PointedFlowNotFlat (F.pullback Phi) := by
  obtain ⟨t, ht, x, hx⟩ := hF
  refine ⟨t, ht, Phi.symm x, ?_⟩
  simpa only [pullback_rmNormSq, Phi.apply_symm_apply] using hx

theorem pullback_noncollapsed (Phi : M ≃ₘ⟮I, J⟯ F.M) (kappa : ℝ)
    (hF : PointedFlowNoncollapsedAllScales F kappa) :
    PointedFlowNoncollapsedAllScales (F.pullback Phi) kappa := by
  change ∀ (time : D.FlowTime)
    (B : Perelman.FlowMetricBall (F.S.pullback Phi) time),
    B.IsSpatiallyKappaNoncollapsed kappa
  intro time B
  exact Perelman.FlowMetricBall.isSpatiallyKappaNoncollapsed_pullback F.S Phi (hF time) B

theorem pullback_isAncientKappaSolution (Phi : M ≃ₘ⟮I, J⟯ F.M) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) :
    IsAncientKappaSolution kappa (F.pullback Phi) where
  kappa_pos := hF.kappa_pos
  carrier_eq := hF.carrier_eq
  regular_eq := hF.regular_eq
  connected := Phi.toHomeomorph.connectedSpace_iff.mpr hF.connected
  complete := fun t ht => F.pullback_complete Phi t (hF.complete t ht)
  nonnegativeCurvatureOperator := fun t ht =>
    F.pullback_nonnegativeCurvatureOperator Phi t (hF.nonnegativeCurvatureOperator t ht)
  globalScalarBound := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    exact ⟨C, F.pullback_scalarBounded Phi C hC⟩
  noncollapsed := F.pullback_noncollapsed Phi kappa hF.noncollapsed
  notFlat := F.pullback_notFlat Phi hF.notFlat

end DifferentialGeometry.CheegerGromovCompactness.PointedFlowData
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientPullback.lean ======
