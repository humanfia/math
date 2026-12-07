-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/ConnectedComponentInjectivity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ComponentBallTransfer.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CarrierActionDilation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InitialVolumeEndpoint.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/OriginalVolumeSplit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/GaussianTailRate.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ConnectedNoncollapse.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CompleteNoncollapse.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.ConnectedComponentDistance
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.InitialVolumeHorizon
import Submission.DG.Geometry.Geodesic.Naturality.OpenSubtype
import Submission.DG.Geometry.Measure.OpenSubtypeVolume
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Defs
import Submission.DG.Geometry.Comparison.Distance.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CarrierJoinCost
import Submission.DG.Bundle.TangentSpace
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CutMultiNull
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ReducedVolumeBounds
import Submission.DG.Geometry.Metric.Path.Length
import Submission.DG.Geometry.Exponential.MinimizingGeodesic
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.MetricComparison
import Submission.DG.Analysis.Integration.Measure.Riemannian.MetricComparison
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Length
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.FiniteDistanceCutoff
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Integrability
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Curvature.ScalarBound
import Submission.DG.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.Lp
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.OriginalRayLocalization
import Submission.DG.Bundle.FiberBundleHausdorff

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/ConnectedComponentInjectivity.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Function Filter Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian

section RawExponential

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem expMapIntrinsic_restrictOpen_subtypeVal
    (U : Opens M) [SigmaCompactSpace U]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [metricM : PseudoEMetricSpace M] [IsRiemannianManifold I M]
    [@CompleteSpace M metricM.toUniformSpace]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    [RiemannianBundle (TangentSpace I : U → Type _)]
    [metricU : PseudoEMetricSpace U] [IsRiemannianManifold I U]
    [@CompleteSpace U metricU.toUniformSpace]
    [IsContinuousRiemannianBundle E (TangentSpace I : U → Type _)]
    (g : SmoothRiemannianMetric I M)
    (hnormM : IsMetricNorm (I := I) g)
    (hnormU : IsMetricNorm (I := I) (g.restrictOpen U))
    (x : U) (v : TangentSpace I x) :
    (expMapIntrinsic (M := U) (g.restrictOpen U) hnormU x v : M) =
      expMapIntrinsic g hnormM (x : M)
        (mfderiv I I (Subtype.val : U → M) x v) := by
  let γU : ℝ → U := intrinsicGeodesic (I := I) (M := U) (g.restrictOpen U) hnormU x v
  let γM : ℝ → M := intrinsicGeodesic g hnormM (x : M)
    (mfderiv I I (Subtype.val : U → M) x v)
  have hgeoU : IsGeodesic (g.restrictOpen U) γU :=
    intrinsicGeodesic_isGeodesic (I := I) (M := U) (g.restrictOpen U) hnormU x v
  have hgeoProj : IsGeodesic g (fun t => (γU t : M)) :=
    (geodesic_open_iff g U γU).mp hgeoU
  have hcontU : Continuous γU :=
    intrinsicGeodesic_continuous (I := I) (M := U) (g.restrictOpen U) hnormU x v
  have hc1U : ContMDiff 𝓘(ℝ) I 1 γU := by
    rw [← contMDiffOn_univ]
    exact intrinsicGeodesic_contMDiffOn (I := I) (M := U) (g.restrictOpen U) hnormU x v
  have hcomp :
      mfderiv 𝓘(ℝ) I ((Subtype.val : U → M) ∘ γU) 0 =
        (mfderiv I I (Subtype.val : U → M) (γU 0)).comp
          (mfderiv 𝓘(ℝ) I γU 0) :=
    mfderiv_comp 0 (hasMFDerivAt_subtype_val U (γU 0)).mdifferentiableAt
      (hc1U.mdifferentiableAt one_ne_zero)
  have hvProj :
      (mfderiv 𝓘(ℝ) I (fun t => (γU t : M)) 0 (1 : ℝ) : E) =
        (mfderiv I I (Subtype.val : U → M) x v : E) := by
    change mfderiv 𝓘(ℝ) I ((Subtype.val : U → M) ∘ γU) 0 1 = _
    rw [hcomp, ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply,
      mfderiv_subtype_val_apply]
    exact intrinsicGeodesic_mfderiv_zero (I := I) (M := U) (g.restrictOpen U) hnormU x v
  have hvM :
      (mfderiv 𝓘(ℝ) I γM 0 (1 : ℝ) : E) =
        (mfderiv I I (Subtype.val : U → M) x v : E) :=
    intrinsicGeodesic_mfderiv_zero g hnormM (x : M)
      (mfderiv I I (Subtype.val : U → M) x v)
  have h0 : (γU 0 : M) = γM 0 := by
    dsimp only [γU, γM]
    rw [intrinsicGeodesic_zero, intrinsicGeodesic_zero]
  have heq : (fun t => (γU t : M)) = γM :=
    isGeodesic_eq_of_initial g hgeoProj
      (intrinsicGeodesic_isGeodesic g hnormM (x : M)
        (mfderiv I I (Subtype.val : U → M) x v))
      (continuous_subtype_val.comp hcontU)
      (intrinsicGeodesic_continuous g hnormM (x : M)
        (mfderiv I I (Subtype.val : U → M) x v))
      h0 (hvProj.trans hvM.symm)
  exact congrFun heq 1

end RawExponential

section ComponentRadius

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [T2Space M] in
private local instance componentSigmaCompact (p : M) :
    SigmaCompactSpace (connectedComponentOpen (I := I) p) :=
  (isClosed_connectedComponent (x := p)).sigmaCompactSpace

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem component_normalFrame_isometry
    (g : SmoothRiemannianMetric I M) (U : Opens M) (x : U) :
    ∃ A : E ≃ₗᵢ[ℝ] E, ∀ z : E,
      normalFrame g (x : M) (A z) =
        mfderiv I I (Subtype.val : U → M) x
          (normalFrame (g.restrictOpen U) x z) := by
  let LC : E ≃ₗ[ℝ] E := (normalFrame (g.restrictOpen U) x).toLinearEquiv
  let LM : E ≃ₗ[ℝ] E := (normalFrame g (x : M)).toLinearEquiv
  let T : E ≃ₗ[ℝ] E := LC.trans LM.symm
  have hframe (z : E) : normalFrame g (x : M) (T z) =
      normalFrame (g.restrictOpen U) x z := by
    change normalFrame g (x : M)
      ((normalFrame g (x : M)).symm (normalFrame (g.restrictOpen U) x z)) = _
    exact (normalFrame g (x : M)).apply_symm_apply _
  have hnorm (z : E) : ‖T z‖ = ‖z‖ := by
    calc
      ‖T z‖ = Real.sqrt (g.inner (x : M)
          (normalFrame g (x : M) (T z))
          (normalFrame g (x : M) (T z))) :=
        (normalFrame_sqrt g (x : M) (T z)).symm
      _ = Real.sqrt ((g.restrictOpen U).inner x
          (normalFrame (g.restrictOpen U) x z)
          (normalFrame (g.restrictOpen U) x z)) := by
        rw [hframe, SmoothRiemannianMetric.restrictOpen_inner]
      _ = ‖z‖ := normalFrame_sqrt (g.restrictOpen U) x z
  refine ⟨{ toLinearEquiv := T, norm_map' := hnorm }, ?_⟩
  intro z
  rw [mfderiv_subtype_val_apply]
  exact hframe z

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsicInjectivityRadiusOf_le_restrictOpen_connCompOpen
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) (x : connectedComponentOpen (I := I) p) :
    intrinsicInjectivityRadiusOf g hg (x : M) ≤
      intrinsicInjectivityRadiusOf (g.restrictOpen (connectedComponentOpen (I := I) p))
        (riemannianMetricComplete_restrictOpen_connCompOpen g p hg) x := by
  let C := connectedComponentOpen (I := I) p
  let gC : SmoothRiemannianMetric I C := g.restrictOpen C
  have hgC : RiemannianMetricComplete gC :=
    riemannianMetricComplete_restrictOpen_connCompOpen g p hg
  let : MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let metricM : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := metricM.toPseudoEMetricSpace
  let : @CompleteSpace M metricM.toUniformSpace := hg.complete
  have hnormM : ∀ (q : M) (v : TangentSpace I q),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner q v v)) :=
    fun q v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g q v
  let : MetrizableSpace C := Manifold.metrizableSpace I C
  let : T3Space C := inferInstance
  let : RiemannianBundle (TangentSpace I : C → Type _) :=
    ⟨gC.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : C → Type _) :=
    ⟨gC.inner, gC.contMDiff.continuous, fun _ _ _ => rfl⟩
  let metricC : EMetricSpace C := EMetricSpace.ofRiemannianMetric I C
  let : PseudoEMetricSpace C := metricC.toPseudoEMetricSpace
  let : @CompleteSpace C metricC.toUniformSpace := hgC.complete
  have hnormC : ∀ (q : C) (v : TangentSpace I q),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gC.inner q v v)) :=
    fun q v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gC q v
  change intrinsicInjRadius g hnormM (x : M) ≤ intrinsicInjRadius gC hnormC x
  obtain ⟨A, hA⟩ := component_normalFrame_isometry g C x
  have hmap (z : E) : (intrinsicFramedExp (M := C) gC hnormC x z : M) =
      intrinsicFramedExp g hnormM (x : M) (A z) := by
    rw [intrinsicFrame_apply, intrinsicFrame_apply, hA]
    exact expMapIntrinsic_restrictOpen_subtypeVal C g hnormM hnormC x
      (normalFrame gC x z)
  have hAedist (z : E) : edist (A z) (0 : E) = edist z 0 := by
    simpa only [A.map_zero] using A.isometry.edist_eq z (0 : E)
  change sSup (intrinsicInjRadiusSet g hnormM (x : M)) ≤
    sSup (intrinsicInjRadiusSet gC hnormC x)
  apply sSup_le_sSup
  intro r hr
  change InjOn (intrinsicFramedExp g hnormM (x : M)) (Metric.eball (0 : E) r) at hr
  change InjOn (intrinsicFramedExp gC hnormC x) (Metric.eball (0 : E) r)
  intro z hz w hw heq
  apply A.injective
  apply hr
  · simpa only [Metric.mem_eball, hAedist] using hz
  · simpa only [Metric.mem_eball, hAedist] using hw
  · exact (hmap z).symm.trans
      ((congrArg (Subtype.val : C → M) heq).trans (hmap w))

end ComponentRadius

end DifferentialGeometry.Geometry.Riemannian

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ConnectedComponentInjectivity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ComponentBallTransfer.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance componentBallSigmaCompact (p : M) :
    SigmaCompactSpace (connectedComponentOpen (I := I) p) :=
  (isClosed_connectedComponent (x := p)).sigmaCompactSpace

theorem isSolutionOn_restrict_connCompOpen
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S) (p : M) :
    IsSolutionOn (I := I) (solutionOnRestrictOpen (I := I) S (connectedComponentOpen (I := I) p)) := by
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (connectedComponentOpen (I := I) p) := by
    simpa using (inferInstance : IsManifold I ∞ (connectedComponentOpen (I := I) p))
  exact isSolutionOn_restrictOpen (I := I) S hS (connectedComponentOpen (I := I) p)

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem rmNormSq_solutionOnRestrictOpen
    (S : SolutionOn (I := I) (M := M) D) (U : Opens M)
    [SigmaCompactSpace U] (t : ℝ) (x : U) :
    FlowMetricBall.rmNormSq (solutionOnRestrictOpen (I := I) S U) t x =
      FlowMetricBall.rmNormSq S t (x : M) := by
  have hsec : metricRm04 (I := I) (M := U) ((S.base.metric t).restrictOpen U) x =
      metricRm04 (I := I) (M := M) (S.base.metric t) (x : M) := by
    ext slots
    have h := metricRm04_restrictOpen_eval (I := I) (S.base.metric t) U x slots
    simp only [mfderiv_subtype_val_apply] at h
    exact h
  change normSq0S (I := I) (M := U) ((S.base.metric t).restrictOpen U) x 4
      (metricRm04 (I := I) (M := U) ((S.base.metric t).restrictOpen U) x) =
    normSq0S (I := I) (M := M) (S.base.metric t) (x : M) 4
      (metricRm04 (I := I) (M := M) (S.base.metric t) (x : M))
  rw [normSq0S_restrictOpen_apply, hsec]

theorem rmNormSq_restrict_connCompOpen
    (S : SolutionOn (I := I) (M := M) D) (p : M) (t : ℝ)
    (x : connectedComponentOpen (I := I) p) :
    FlowMetricBall.rmNormSq
        (solutionOnRestrictOpen (I := I) S (connectedComponentOpen (I := I) p)) t x =
      FlowMetricBall.rmNormSq S t (x : M) :=
  rmNormSq_solutionOnRestrictOpen S (connectedComponentOpen (I := I) p) t x

variable {S : SolutionOn (I := I) (M := M) D} {time : RealTimeInterval.FlowTime D}

def FlowMetricBall.onConnectedComponent (B : FlowMetricBall S time) :
    FlowMetricBall
      (solutionOnRestrictOpen (I := I) S (connectedComponentOpen (I := I) B.center)) time where
  center := connectedComponentPoint (I := I) B.center
  radius := B.radius
  radius_pos := B.radius_pos

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
theorem FlowMetricBall.set_subset_connCompOpen (B : FlowMetricBall S time) :
    B.set ⊆ (connectedComponentOpen (I := I) B.center : Set M) :=
  edistOf_ball_subset_connCompOpen (I := I) (S.base.metric (time : ℝ)) B.center B.radius

theorem FlowMetricBall.onConnectedComponent_set (B : FlowMetricBall S time) :
    (FlowMetricBall.onConnectedComponent B).set = (Subtype.val : connectedComponentOpen (I := I) B.center → M) ⁻¹' B.set := by
  ext x
  change riemannianEDistOf (I := I)
      ((S.base.metric (time : ℝ)).restrictOpen (connectedComponentOpen (I := I) B.center))
      (connectedComponentPoint (I := I) B.center) x < ENNReal.ofReal B.radius ↔
    riemannianEDistOf (I := I) (S.base.metric (time : ℝ)) B.center (x : M) <
      ENNReal.ofReal B.radius
  rw [edistOf_restrictOpen_connCompOpen (I := I)
    (S.base.metric (time : ℝ)) B.center (connectedComponentPoint (I := I) B.center) x]
  rfl

theorem FlowMetricBall.onConnectedComponent_image_set (B : FlowMetricBall S time) :
    (Subtype.val : connectedComponentOpen (I := I) B.center → M) '' (FlowMetricBall.onConnectedComponent B).set = B.set := by
  rw [FlowMetricBall.onConnectedComponent_set B, image_preimage_eq_inter_range, Subtype.range_coe,
    inter_eq_left.mpr (FlowMetricBall.set_subset_connCompOpen B)]

theorem FlowMetricBall.onConnectedComponent_volume (B : FlowMetricBall S time) :
    (FlowMetricBall.onConnectedComponent B).volume = B.volume := by
  have hB : MeasurableSet B.set := by
    have hd : Continuous (fun y : M ↦
        riemannianEDistOf (I := I) (S.base.metric (time : ℝ)) B.center y) := by
      simpa only [riemannianEDistOf] using
        continuous_riemannianEDist (S.base.metric (time : ℝ)) B.center
    exact (isOpen_lt hd continuous_const).measurableSet
  change riemannianVolumeMeasure (I := I) (M := connectedComponentOpen (I := I) B.center)
      ((S.base.metric (time : ℝ)).restrictOpen (connectedComponentOpen (I := I) B.center))
      (FlowMetricBall.onConnectedComponent B).set =
    riemannianVolumeMeasure (I := I) (M := M) (S.base.metric (time : ℝ)) B.set
  rw [FlowMetricBall.onConnectedComponent_set B]
  exact DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    (I := I) (S.base.metric (time : ℝ)) (connectedComponentOpen (I := I) B.center)
    hB (FlowMetricBall.set_subset_connCompOpen B)

theorem FlowMetricBall.onConnectedComponent_noncollapsed_iff
    (B : FlowMetricBall S time) (kappa : ℝ) :
    (FlowMetricBall.onConnectedComponent B).IsKappaNoncollapsed kappa ↔ B.IsKappaNoncollapsed kappa := by
  change (0 < kappa ∧ ENNReal.ofReal kappa * ENNReal.ofReal B.radius ^ Module.finrank ℝ E ≤
      (FlowMetricBall.onConnectedComponent B).volume) ↔
    (0 < kappa ∧ ENNReal.ofReal kappa * ENNReal.ofReal B.radius ^ Module.finrank ℝ E ≤ B.volume)
  rw [FlowMetricBall.onConnectedComponent_volume B]

theorem FlowMetricBall.fixed_terminal_rm_control_onConnectedComponent
    (B : FlowMetricBall S time)
    (hslab : Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ D.carrier)
    (hRm : ∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ), ∀ x ∈ B.set,
      B.radius ^ 4 * normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ 1) :
    Icc ((time : ℝ) - (FlowMetricBall.onConnectedComponent B).radius ^ 2) (time : ℝ) ⊆ D.carrier ∧
      ∀ t ∈ Icc ((time : ℝ) - (FlowMetricBall.onConnectedComponent B).radius ^ 2) (time : ℝ),
        ∀ x ∈ (FlowMetricBall.onConnectedComponent B).set,
          (FlowMetricBall.onConnectedComponent B).radius ^ 4 * normSq0S (I := I)
            ((solutionOnRestrictOpen (I := I) S (connectedComponentOpen (I := I) B.center)).base.metric t)
            x 4
            ((solutionOnRestrictOpen (I := I) S (connectedComponentOpen (I := I) B.center)).base.rm04 t x)
            ≤ 1 := by
  refine ⟨hslab, ?_⟩
  intro t ht x hx
  have hxM : (x : M) ∈ B.set := by
    rwa [FlowMetricBall.onConnectedComponent_set B] at hx
  change B.radius ^ 4 * FlowMetricBall.rmNormSq
    (solutionOnRestrictOpen (I := I) S (connectedComponentOpen (I := I) B.center)) t x ≤ 1
  rw [rmNormSq_restrict_connCompOpen]
  exact hRm t ht (x : M) hxM

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ComponentBallTransfer.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CarrierActionDilation.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Function MeasureTheory Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped ContDiff Manifold Topology Interval

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private theorem lVelocity_comp_mul_of_mdifferentiableAt
    (alpha : ℝ → M) (c s : ℝ)
    (halpha : MDifferentiableAt (modelWithCornersSelf ℝ ℝ) I alpha (c * s)) :
    lVelocity (I := I) (fun r : ℝ ↦ alpha (c * r)) s =
      c • lVelocity (I := I) alpha (c * s) := by
  let A : TangentSpace (modelWithCornersSelf ℝ ℝ) s →L[ℝ]
      TangentSpace (modelWithCornersSelf ℝ ℝ) (c * s) :=
    modelLinearMapToTangent
      (x := s) (y := c * s) (A := c • ContinuousLinearMap.id ℝ ℝ)
  have hscaleM : HasMFDerivAt (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ ℝ) (fun r : ℝ ↦ c * r) s A := by
    exact HasFDerivAt.hasMFDerivAt_model
      ((hasFDerivAt_id s).const_mul c)
  have hcomp := halpha.hasMFDerivAt.comp s hscaleM
  have hmodel := congrArg tangentLinearMapToModel hcomp.mfderiv
  rw [tangentLinearMapToModel_comp] at hmodel
  have hA : tangentLinearMapToModel A =
      c • ContinuousLinearMap.id ℝ ℝ :=
    tangentLinearMapToModel_modelLinearMapToTangent
  rw [hA] at hmodel
  have happ := congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) hmodel
  have hfun : (alpha ∘ fun r : ℝ ↦ c * r) =
      (fun r : ℝ ↦ alpha (c * r)) := rfl
  rw [hfun] at happ
  apply (tangentSpaceModelContinuousLinearEquiv
    (I := I) (alpha (c * s))).injective
  simpa only [lVelocity, tangentLinearMapToModel_apply,
    tangentSpaceModelContinuousLinearEquiv_apply,
    tangentSpaceModelContinuousLinearEquiv_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    Function.comp_apply, smul_apply, id_eq, map_smul] using happ

variable [FiniteDimensional ℝ E] {D : RealTimeInterval}

private def dilatedActionIntegrand
    (S : SolutionOn (I := I) (M := M) D) (T B : ℝ)
    (alpha : ℝ → M) (b u : ℝ) : ℝ :=
  b * ((1 / 2 : ℝ) * (B / b) ^ 2 *
      (S.base.metric (T - (b * u) ^ 2)).inner (alpha (B * u))
        (lVelocity (I := I) alpha (B * u))
        (lVelocity (I := I) alpha (B * u)) +
    2 * (b * u) ^ 2 * S.scalar (T - (b * u) ^ 2) (alpha (B * u)))

private theorem lRegAction_dilate_eq_unit
    (S : SolutionOn (I := I) (M := M) D) (T B b : ℝ) (hb : b ≠ 0)
    (alpha : ℝ → M)
    (halpha : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 alpha) :
    lRegularizedAction S T (fun s : ℝ ↦ alpha (B * s / b)) 0 b =
      ∫ u in (0 : ℝ)..1, dilatedActionIntegrand S T B alpha b u := by
  have hcurve : (fun s : ℝ ↦ alpha (B * s / b)) =
      (fun s : ℝ ↦ alpha ((B / b) * s)) := by
    funext s
    congr 1
    ring
  rw [hcurve]
  calc
    lRegularizedAction S T (fun s : ℝ ↦ alpha ((B / b) * s)) 0 b =
        ∫ u in (0 : ℝ)..1,
          b * lRegularizedLagrangian S T (fun s : ℝ ↦ alpha ((B / b) * s)) (b * u) := by
      symm
      simpa only [lRegularizedAction, smul_eq_mul, mul_zero, mul_one,
        intervalIntegral.integral_const_mul] using
        (intervalIntegral.smul_integral_comp_mul_left
          (a := (0 : ℝ)) (b := (1 : ℝ))
          (fun s : ℝ ↦ lRegularizedLagrangian S T (fun r : ℝ ↦ alpha ((B / b) * r)) s) b)
    _ = ∫ u in (0 : ℝ)..1,
        dilatedActionIntegrand S T B alpha b u := by
      apply intervalIntegral.integral_congr
      intro u _hu
      have hscale : (B / b) * (b * u) = B * u := by
        field_simp [hb]
      have hvel := lVelocity_comp_mul_of_mdifferentiableAt
        (I := I) alpha (B / b) (b * u)
        (halpha.contMDiffAt.mdifferentiableAt (by simp))
      let g := S.base.metric (T - (b * u) ^ 2)
      have hquad : g.inner (alpha ((B / b) * (b * u)))
          (lVelocity (I := I) (fun s : ℝ ↦ alpha ((B / b) * s)) (b * u))
          (lVelocity (I := I) (fun s : ℝ ↦ alpha ((B / b) * s)) (b * u)) =
          (B / b) ^ 2 * g.inner (alpha ((B / b) * (b * u)))
            (lVelocity (I := I) alpha ((B / b) * (b * u)))
            (lVelocity (I := I) alpha ((B / b) * (b * u))) := by
        rw [hvel]
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      have hquad' := hquad.trans (congrArg (fun v : ℝ ↦
        (B / b) ^ 2 * g.inner (alpha v)
          (lVelocity (I := I) alpha v) (lVelocity (I := I) alpha v)) hscale)
      have hpot := congrArg
        (fun v : ℝ ↦ S.scalar (T - (b * u) ^ 2) (alpha v)) hscale
      change b * ((1 / 2 : ℝ) * g.inner (alpha ((B / b) * (b * u)))
          (lVelocity (I := I) (fun s : ℝ ↦ alpha ((B / b) * s)) (b * u))
          (lVelocity (I := I) (fun s : ℝ ↦ alpha ((B / b) * s)) (b * u)) +
        2 * (b * u) ^ 2 * S.scalar (T - (b * u) ^ 2)
          (alpha ((B / b) * (b * u)))) = _
      rw [hquad', hpot]
      dsimp only [dilatedActionIntegrand, g]
      ring

theorem lRegAction_dilation_tendsto_on_carrier
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T B : ℝ) (hB : 0 < B)
    (hslab : Icc (T - B ^ 2) T ⊆ D.carrier)
    (alpha : ℝ → M)
    (halpha : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 alpha) :
    Tendsto
      (fun b : ℝ ↦ lRegularizedAction S T (fun s : ℝ ↦ alpha (B * s / b)) 0 b)
      (𝓝[Ioc (0 : ℝ) B] B)
      (𝓝 (lRegularizedAction S T alpha 0 B)) := by
  let J : Set ℝ := Icc (B / 2) B
  let Q : Set (ℝ × ℝ) := J ×ˢ Icc (0 : ℝ) 1
  let P := {q : ℝ × ℝ // q ∈ Q}
  have hBmem : B ∈ J := ⟨half_le_self hB.le, le_rfl⟩
  have hbpos : ∀ q : P, 0 < q.1.1 := by
    intro q
    exact (half_pos hB).trans_le q.2.1.1
  have hclock : ∀ q : P, T - (q.1.1 * q.1.2) ^ 2 ∈ Icc (T - B ^ 2) T := by
    intro q
    have hprod0 : 0 ≤ q.1.1 * q.1.2 := mul_nonneg (hbpos q).le q.2.2.1
    have hprodB : q.1.1 * q.1.2 ≤ B :=
      (mul_le_of_le_one_right (hbpos q).le q.2.2.2).trans q.2.1.2
    have hsq : (q.1.1 * q.1.2) ^ 2 ≤ B ^ 2 :=
      (sq_le_sq₀ hprod0 hB.le).mpr hprodB
    exact ⟨sub_le_sub_left hsq T, sub_le_self T (sq_nonneg _)⟩
  let timeLift : P → {t : ℝ // t ∈ D.carrier} := fun q ↦
    ⟨T - (q.1.1 * q.1.2) ^ 2, hslab (hclock q)⟩
  let velLift : P → TangentBundle I M := fun q ↦
    ⟨alpha (B * q.1.2), lVelocity (I := I) alpha (B * q.1.2)⟩
  have hbcont : Continuous (fun q : P ↦ q.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hucont : Continuous (fun q : P ↦ q.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have htime : Continuous timeLift :=
    (continuous_const.sub ((hbcont.mul hucont).pow 2)).subtype_mk _
  have hparam : Continuous (fun q : P ↦ B * q.1.2) :=
    continuous_const.mul hucont
  have hvel : Continuous velLift := by
    exact
      (DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.continuous_tangentMap_unitLift
        (I := I) (M := M) (n := (1 : WithTop ℕ∞)) (by simp) halpha).comp hparam
  have hbase : Continuous (fun q : P ↦ alpha (B * q.1.2)) :=
    halpha.continuous.comp hparam
  have hquad := metricTimeBundleQuad_cont_of_metricFamilySmoothOn
    (I := I) (M := M) S.family.metric hMet
    (K := D.carrier) (fun _ ht ↦ ht)
  have hkin : Continuous (fun q : P ↦
      (S.base.metric (T - (q.1.1 * q.1.2) ^ 2)).inner (alpha (B * q.1.2))
        (lVelocity (I := I) alpha (B * q.1.2))
        (lVelocity (I := I) alpha (B * q.1.2))) := by
    have h := hquad.comp (htime.prodMk hvel)
    change Continuous (fun q : P ↦
      (S.base.metric (T - (q.1.1 * q.1.2) ^ 2)).inner (alpha (B * q.1.2))
        (lVelocity (I := I) alpha (B * q.1.2))
        (lVelocity (I := I) alpha (B * q.1.2))) at h
    exact h
  have hscalar := hSc.continuous_subtype.comp (htime.prodMk hbase)
  have hratio : Continuous (fun q : P ↦ B / q.1.1) :=
    continuous_const.div hbcont (fun q ↦ (hbpos q).ne')
  have hFsub : Continuous (fun q : P ↦
      dilatedActionIntegrand S T B alpha q.1.1 q.1.2) := by
    change Continuous (fun q : P ↦ q.1.1 *
      ((1 / 2 : ℝ) * (B / q.1.1) ^ 2 *
          (S.base.metric (T - (q.1.1 * q.1.2) ^ 2)).inner (alpha (B * q.1.2))
            (lVelocity (I := I) alpha (B * q.1.2))
            (lVelocity (I := I) alpha (B * q.1.2)) +
        2 * (q.1.1 * q.1.2) ^ 2 *
          S.scalar (T - (q.1.1 * q.1.2) ^ 2) (alpha (B * q.1.2))))
    exact hbcont.mul (((continuous_const.mul (hratio.pow 2)).mul hkin).add
      ((continuous_const.mul ((hbcont.mul hucont).pow 2)).mul hscalar))
  have hF : ContinuousOn
      (fun q : ℝ × ℝ ↦ dilatedActionIntegrand S T B alpha q.1 q.2) Q := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hFsub
  have hQcpt : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hQcpt.exists_bound_of_continuousOn hF
  have hInt : ContinuousWithinAt
      (fun b : ℝ ↦ ∫ u in (0 : ℝ)..1, dilatedActionIntegrand S T B alpha b u)
      J B := by
    apply intervalIntegral.continuousWithinAt_of_dominated_interval
      (F := fun b u : ℝ ↦ dilatedActionIntegrand S T B alpha b u)
      (bound := fun _ : ℝ ↦ C)
    · filter_upwards [self_mem_nhdsWithin] with b hb
      have hslice : ContinuousOn
          (dilatedActionIntegrand S T B alpha b) (uIoc (0 : ℝ) 1) := by
        apply hF.comp (continuous_const.prodMk continuous_id).continuousOn
        intro u hu
        refine ⟨hb, ?_⟩
        simpa only [uIcc_of_le zero_le_one, id_eq] using uIoc_subset_uIcc hu
      exact hslice.aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact ae_of_all _ fun u hu ↦ hC (b, u) ⟨hb, by
        simpa only [uIcc_of_le zero_le_one, id_eq] using uIoc_subset_uIcc hu⟩
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun u hu ↦ by
        have hu' : u ∈ Icc (0 : ℝ) 1 := by
          simpa only [uIcc_of_le zero_le_one, id_eq] using uIoc_subset_uIcc hu
        have hslice : ContinuousOn
            (fun b : ℝ ↦ dilatedActionIntegrand S T B alpha b u) J := by
          exact hF.comp (f := fun b : ℝ => (b, u)) (continuous_id.prodMk continuous_const).continuousOn
            (fun b hb ↦ ⟨hb, hu'⟩)
        exact hslice B hBmem
  have hnear : J ∈ 𝓝[Ioc (0 : ℝ) B] B := by
    have hhalf : Ioi (B / 2) ∈ 𝓝[Ioc (0 : ℝ) B] B :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (half_lt_self hB))
    filter_upwards [self_mem_nhdsWithin, hhalf] with b hb hbhalf
    exact ⟨hbhalf.le, hb.2⟩
  have hlim : Tendsto
      (fun b : ℝ ↦ ∫ u in (0 : ℝ)..1, dilatedActionIntegrand S T B alpha b u)
      (𝓝[Ioc (0 : ℝ) B] B)
      (𝓝 (∫ u in (0 : ℝ)..1, dilatedActionIntegrand S T B alpha B u)) :=
    hInt.mono_of_mem_nhdsWithin hnear
  have hterminal : (∫ u in (0 : ℝ)..1,
      dilatedActionIntegrand S T B alpha B u) = lRegularizedAction S T alpha 0 B := by
    rw [← lRegAction_dilate_eq_unit S T B B hB.ne' alpha halpha]
    have hcurve : (fun s : ℝ ↦ alpha (B * s / B)) = alpha := by
      funext s
      congr 1
      field_simp [hB.ne']
    rw [hcurve]
  rw [hterminal] at hlim
  have heq :
      (fun b : ℝ ↦ ∫ u in (0 : ℝ)..1, dilatedActionIntegrand S T B alpha b u)
        =ᶠ[𝓝[Ioc (0 : ℝ) B] B]
      (fun b : ℝ ↦ lRegularizedAction S T (fun s : ℝ ↦ alpha (B * s / b)) 0 b) := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact (lRegAction_dilate_eq_unit S T B b hb.1.ne' alpha halpha).symm
  exact hlim.congr' heq

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CarrierActionDilation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InitialVolumeEndpoint.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Function MeasureTheory Set Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [ConnectedSpace M] {D : RealTimeInterval}

omit [I.Boundaryless] [T2Space M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lCost_competitors_nonempty
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (x y : M)
    (tau : ℝ) (htau : 0 < tau) :
    Set.Nonempty {r : ℝ | ∃ alpha : ℝ → M,
      ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 alpha ∧
        alpha 0 = x ∧ alpha (Real.sqrt tau) = y ∧
        lLength S T (squareRootReparametrization alpha) 0 tau = r} := by
  let g := S.base.metric T
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hxy : Manifold.riemannianEDist I x y < (⊤ : ENNReal) :=
    lt_of_le_of_ne le_top
      (DifferentialGeometry.Geometry.Riemannian.Exponential.riemannianEDist_ne_top
        (I := I) x y)
  obtain ⟨p, hp, _hlen⟩ :=
    Manifold.exists_path_isContMDiffWithSittingInstants_of_riemannianEDist_lt
      (I := I) hxy
  let b : ℝ := Real.sqrt tau
  have hb : 0 < b := Real.sqrt_pos.mpr htau
  let alpha : ℝ → M := fun s ↦ p.extend (s / b)
  have halpha : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 alpha := by
    apply hp.contMDiff.comp
    rw [contMDiff_iff_contDiff]
    fun_prop
  refine ⟨lLength S T (squareRootReparametrization alpha) 0 tau, alpha, halpha, ?_, ?_, rfl⟩
  · simp only [alpha, zero_div, Path.extend_zero]
  · change p.extend (b / b) = y
    simp only [div_self hb.ne', Path.extend_one]

omit [I.Boundaryless] in
theorem lCost_upperSemicontinuousWithinAt_of_rm_on_carrier
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (B T : ℝ) (x y : M) (tau : ℝ) (htau : 0 < tau)
    (hcarrier : Icc (T - tau) T ⊆ D.carrier)
    (hRm : ∀ t ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ B) :
    UpperSemicontinuousWithinAt
      (fun r : ℝ ↦ lCost S T x y r) (Ioc 0 tau) tau := by
  rw [upperSemicontinuousWithinAt_iff]
  intro A hA
  obtain ⟨a, ⟨alpha, halpha, hstart, hend, ha⟩, haA⟩ :=
    exists_lt_of_csInf_lt (lCost_competitors_nonempty S T x y tau htau) hA
  have hact : lRegularizedAction S T alpha 0 (Real.sqrt tau) < A := by
    rw [← lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T alpha tau htau.le, ha]
    exact haA
  have hslab : Icc (T - (Real.sqrt tau) ^ 2) T ⊆ D.carrier := by
    simpa only [Real.sq_sqrt htau.le] using hcarrier
  have hdil := lRegAction_dilation_tendsto_on_carrier
    S hS.smoothMetric ⟨hS.scalarCont⟩ T (Real.sqrt tau)
    (Real.sqrt_pos.mpr htau) hslab alpha halpha
  have hsqrt : Tendsto Real.sqrt (𝓝[Ioc (0 : ℝ) tau] tau)
      (𝓝[Ioc (0 : ℝ) (Real.sqrt tau)] (Real.sqrt tau)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨Real.sqrt_pos.mpr hr.1, Real.sqrt_le_sqrt hr.2⟩
  have hnear := (hdil.comp hsqrt).eventually (Iio_mem_nhds hact)
  filter_upwards [hnear, self_mem_nhdsWithin] with r hrA hr
  let beta : ℝ → M := fun s ↦ alpha (Real.sqrt tau * s / Real.sqrt r)
  have hbeta : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 beta := by
    have hclock : ContDiff ℝ 1
        (fun s : ℝ ↦ Real.sqrt tau * s / Real.sqrt r) :=
      (contDiff_const.mul contDiff_id).div_const (Real.sqrt r)
    exact halpha.comp hclock.contMDiff
  have hbstart : beta 0 = x := by
    simpa only [beta, mul_zero, zero_div] using hstart
  have hbend : beta (Real.sqrt r) = y := by
    simpa only [beta, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hr.1).ne'] using hend
  have hback : ∀ s ∈ Icc (0 : ℝ) (Real.sqrt r), T - s ^ 2 ∈ D.carrier := by
    intro s hs
    have hs2 : s ^ 2 ≤ r := by
      simpa only [Real.sq_sqrt hr.1.le] using
        (sq_le_sq₀ hs.1 (Real.sqrt_nonneg r)).mpr hs.2
    exact hcarrier ⟨by linarith only [hs2, hr.2], sub_le_self T (sq_nonneg s)⟩
  have hbound : ∀ t ∈ Icc (T - (Real.sqrt r) ^ 2) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ B := by
    intro t ht z
    rw [Real.sq_sqrt hr.1.le] at ht
    exact hRm t ⟨by linarith only [ht.1, hr.2], ht.2⟩ z
  have hbdd := lCost_competitors_bddBelow_of_rm_on_carrier
    S hS B T (Real.sqrt r) (Real.sqrt_nonneg r) x y hback hbound
  rw [Real.sq_sqrt hr.1.le] at hbdd
  have hcost : lCost S T x y r ≤ lRegularizedAction S T beta 0 (Real.sqrt r) := by
    change sInf _ ≤ _
    apply csInf_le hbdd
    exact ⟨beta, hbeta, hbstart, hbend, lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T beta r hr.1.le⟩
  exact hcost.trans_lt hrA

omit [I.Boundaryless] in
theorem redDensity_lowerSemicontinuousWithinAt_of_rm_on_carrier
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (B T : ℝ) (x y : M) (tau : ℝ) (htau : 0 < tau)
    (hcarrier : Icc (T - tau) T ⊆ D.carrier)
    (hRm : ∀ t ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ B) :
    LowerSemicontinuousWithinAt
      (fun r : ℝ ↦ ENNReal.ofReal (redDensity S T x y r)) (Ioc 0 tau) tau := by
  have hcost := lCost_upperSemicontinuousWithinAt_of_rm_on_carrier
    S hS B T x y tau htau hcarrier hRm
  have hred : UpperSemicontinuousWithinAt
      (fun r : ℝ ↦ redLength S T x y r) (Ioc 0 tau) tau := by
    rw [upperSemicontinuousWithinAt_iff]
    intro A hA
    have hden : 0 < 2 * Real.sqrt tau := mul_pos (by norm_num) (Real.sqrt_pos.mpr htau)
    have hgap : lCost S T x y tau < A * (2 * Real.sqrt tau) :=
      (div_lt_iff₀ hden).mp hA
    obtain ⟨C, hC, hCA⟩ := exists_between hgap
    have hnearCost := (upperSemicontinuousWithinAt_iff.mp hcost) C hC
    have hdenCont : ContinuousAt (fun r : ℝ ↦ A * (2 * Real.sqrt r)) tau :=
      continuousAt_const.mul (continuousAt_const.mul Real.continuous_sqrt.continuousAt)
    have hnearDen : ∀ᶠ r in 𝓝[Ioc (0 : ℝ) tau] tau,
        C < A * (2 * Real.sqrt r) :=
      (hdenCont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hCA)
    filter_upwards [hnearCost, hnearDen, self_mem_nhdsWithin] with r hrC hrDen hr
    change lCost S T x y r / (2 * Real.sqrt r) < A
    exact (div_lt_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hr.1))).mpr
      (hrC.trans hrDen)
  let n : ℝ := Module.finrank ℝ E
  have hlog : ContinuousAt (fun r : ℝ ↦ (n / 2) * Real.log r) tau :=
    continuousAt_const.mul (Real.continuousAt_log htau.ne')
  have hsum : UpperSemicontinuousWithinAt
      (fun r : ℝ ↦ redLength S T x y r +
        (n / 2) * Real.log r + (n / 2) * Real.log (4 * Real.pi))
      (Ioc 0 tau) tau :=
    (hred.add hlog.continuousWithinAt.upperSemicontinuousWithinAt).add
      upperSemicontinuousWithinAt_const
  have houter : Continuous (fun q : ℝ ↦ Real.exp (-q)) :=
    Real.continuous_exp.comp continuous_neg
  have hanti : Antitone (fun q : ℝ ↦ Real.exp (-q)) :=
    fun _ _ hab ↦ Real.exp_le_exp.mpr (neg_le_neg hab)
  have hexp := houter.continuousAt.comp_upperSemicontinuousWithinAt_antitone hsum hanti
  have hof := ENNReal.continuous_ofReal.continuousAt.comp_lowerSemicontinuousWithinAt
    hexp (fun _ _ hab ↦ ENNReal.ofReal_le_ofReal hab)
  have heq : (ENNReal.ofReal ∘ (fun q : ℝ ↦ Real.exp (-q)) ∘
      fun r : ℝ ↦ redLength S T x y r +
        (n / 2) * Real.log r + (n / 2) * Real.log (4 * Real.pi)) =
      fun r : ℝ ↦ ENNReal.ofReal (redDensity S T x y r) := by
    funext r
    apply congrArg ENNReal.ofReal
    apply congrArg Real.exp
    dsimp only [Function.comp_apply, redDensity, n]
    ring
  rw [heq] at hof
  exact hof

variable [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [ConnectedSpace M] in
private theorem original_redDensity_measurable_of_rm
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (B T : ℝ) (hg : RiemannianMetricComplete (I := I) (S.base.metric T))
    (x : M) (tau : ℝ) (htau : 0 < tau)
    (hslab : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ t ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ B) :
    Measurable (fun y : M ↦ ENNReal.ofReal (redDensity S T x y tau)) := by
  have hlocal (p : M) : ContinuousOn (fun y : M ↦ lCost S T x y tau)
      (extChartAt I p).source := by
    have hchart := (lCost_chart_lip_of_rm S hS B T hg x tau htau hslab hRm p).continuousOn
    have hcomp := hchart.comp (continuousOn_extChartAt (I := I) p)
      (fun y hy ↦ (extChartAt I p).map_source hy)
    apply hcomp.congr
    intro y hy
    simp only [Function.comp_apply, (extChartAt I p).left_inv hy]
  have hcost : Continuous (fun y : M ↦ lCost S T x y tau) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hlocal y y (mem_extChartAt_source (I := I) y)).continuousAt
      ((isOpen_extChartAt_source (I := I) y).mem_nhds (mem_extChartAt_source (I := I) y))
  have hred : Continuous (fun y : M ↦ redDensity S T x y tau) := by
    unfold redDensity redLength
    exact Real.continuous_exp.comp
      (((hcost.div_const (2 * Real.sqrt tau)).neg.sub continuous_const).sub continuous_const)
  exact ENNReal.measurable_ofReal.comp hred.measurable

omit [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] in
private theorem original_initial_measure_le_evolved
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (B T : ℝ) (hcarrier : Icc (0 : ℝ) T ⊆ D.carrier)
    (hreg : Ioc (0 : ℝ) T ⊆ D.regular)
    (hRm : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ B)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    riemannianVolumeMeasure (I := I) (M := M) (S.base.metric 0) ≤
      ENNReal.ofReal (Real.exp ((Module.finrank ℝ E : ℝ) ^ 3 * Real.sqrt B * t)) •
        riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t) := by
  let k : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt B
  have hric : ∀ s ∈ Icc (0 : ℝ) T, ∀ z : M, ∀ v : TangentSpace I z,
      |ricciTensor (I := I) (S.base.metric s) z v v| ≤
        k * (S.base.metric s).inner z v v := by
    intro s hs z v
    exact ricci_quadratic_form_bound_of_solution_curvature_bound S z v (hRm s hs z)
  have hequiv := metricEquiv_Icc S.base.metric
    (metricPDE_Icc S hS hcarrier (fun _ ht ↦ hreg ⟨ht.1, ht.2.le⟩)) hric
  have hcomp : ∀ z : M, ∀ v : TangentSpace I z,
      (S.base.metric 0).inner z v v ≤
        Real.exp (2 * k * t) * (S.base.metric t).inner z v v := by
    intro z v
    have hlow := (hequiv t ht z v).1
    simp only [sub_zero] at hlow
    calc
      (S.base.metric 0).inner z v v =
          Real.exp (2 * k * t) *
            (Real.exp (-(2 * k * t)) * (S.base.metric 0).inner z v v) := by
        rw [Real.exp_neg, ← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), one_mul]
      _ ≤ Real.exp (2 * k * t) * (S.base.metric t).inner z v v :=
        mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
  have hmeasure := volumeMeasure_le (I := I) (S.base.metric t) (S.base.metric 0)
    (Real.exp_pos (2 * k * t)) hcomp
  have hpow : (Real.exp (2 * k * t)) ^ Module.finrank ℝ E =
      (Real.exp ((Module.finrank ℝ E : ℝ) ^ 3 * Real.sqrt B * t)) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num
    dsimp only [k]
    ring
  rw [hpow, Real.sqrt_sq (Real.exp_pos _).le] at hmeasure
  exact hmeasure

theorem redVolume_initial_le_liminf_of_rm
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (B T : ℝ) (hT : 0 < T)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T)) (x : M)
    (hcarrier : Icc (0 : ℝ) T ⊆ D.carrier)
    (hreg : Ioc (0 : ℝ) T ⊆ D.regular)
    (hRm : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ B)
    (tau : ℕ → ℝ) (htau : ∀ j, 0 < tau j ∧ tau j < T)
    (hlim : Tendsto tau atTop (𝓝 T)) :
    DifferentialGeometry.PDE.RicciFlow.redVolume S T x T ≤
      liminf (fun j ↦ DifferentialGeometry.PDE.RicciFlow.redVolume S T x (tau j)) atTop := by
  let mu0 := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric 0)
  let F : ℝ → M → ℝ≥0∞ := fun r y ↦ ENNReal.ofReal (redDensity S T x y r)
  let c : ℝ := (Module.finrank ℝ E : ℝ) ^ 3 * Real.sqrt B
  let q : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (Real.exp (c * (T - tau j)))
  let V : ℕ → ℝ≥0∞ := fun j ↦ DifferentialGeometry.PDE.RicciFlow.redVolume S T x (tau j)
  have hmeas (j : ℕ) : Measurable (F (tau j)) := by
    apply original_redDensity_measurable_of_rm S hS B T hg x (tau j) (htau j).1
    · intro t ht
      exact hreg ⟨(sub_pos.mpr (htau j).2).trans_le ht.1, ht.2⟩
    · intro t ht z
      exact hRm t ⟨(sub_pos.mpr (htau j).2).le.trans ht.1, ht.2⟩ z
  have hclock : Tendsto tau atTop (𝓝[Ioc (0 : ℝ) T] T) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hlim, Eventually.of_forall (fun j ↦ ⟨(htau j).1, (htau j).2.le⟩)⟩
  have hpoint (y : M) : F T y ≤ liminf (fun j ↦ F (tau j) y) atTop := by
    have hlsc := redDensity_lowerSemicontinuousWithinAt_of_rm_on_carrier
      S hS B T x y T hT (by simpa only [sub_self] using hcarrier)
      (by simpa only [sub_self] using hRm)
    exact hlsc.le_liminf.trans hclock.liminf_le_liminf_comp
  have hcomparison (j : ℕ) : (∫⁻ y : M, F (tau j) y ∂mu0) ≤ q j * V j := by
    have hmeasure := original_initial_measure_le_evolved S hS B T hcarrier hreg hRm
      (T - tau j) ⟨(sub_pos.mpr (htau j).2).le, sub_le_self T (htau j).1.le⟩
    have hlin := lintegral_mono' hmeasure (le_refl (F (tau j)))
    rw [lintegral_smul_measure, smul_eq_mul] at hlin
    exact hlin
  have hq : Tendsto q atTop (𝓝 (1 : ℝ≥0∞)) := by
    have hc : Continuous (fun r : ℝ ↦ ENNReal.ofReal (Real.exp (c * (T - r)))) :=
      ENNReal.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    simpa only [q, Function.comp_def, sub_self, mul_zero, Real.exp_zero, ENNReal.ofReal_one] using
      hc.continuousAt.tendsto.comp hlim
  have hmul : liminf (q * V) atTop ≤ liminf V atTop := by
    have hmul := ENNReal.liminf_mul_le (u := q) (v := V) (f := atTop)
      (Or.inl (by rw [hq.limsup_eq]; norm_num))
      (Or.inl (by rw [hq.limsup_eq]; norm_num))
    simpa only [hq.limsup_eq, one_mul] using hmul
  calc
    DifferentialGeometry.PDE.RicciFlow.redVolume S T x T = ∫⁻ y : M, F T y ∂mu0 := by
      simp only [DifferentialGeometry.PDE.RicciFlow.redVolume, F, mu0, sub_self]
    _ ≤ ∫⁻ y : M, liminf (fun j ↦ F (tau j) y) atTop ∂mu0 := lintegral_mono hpoint
    _ ≤ liminf (fun j ↦ ∫⁻ y : M, F (tau j) y ∂mu0) atTop := lintegral_liminf_le hmeas
    _ ≤ liminf (q * V) atTop := liminf_le_liminf (Eventually.of_forall hcomparison)
    _ ≤ liminf V atTop := hmul

theorem redVolume_initial_le_of_rm
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (B T : ℝ) (hT : 0 < T)
    (hg : RiemannianMetricComplete (I := I) (S.base.metric T)) (x : M)
    (hcarrier : Icc (0 : ℝ) T ⊆ D.carrier)
    (hreg : Ioc (0 : ℝ) T ⊆ D.regular)
    (hRm : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ B)
    (hRmQual : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ K)
    (tau : ℝ) (htau : 0 < tau) (htauT : tau < T) :
    DifferentialGeometry.PDE.RicciFlow.redVolume S T x T ≤
      DifferentialGeometry.PDE.RicciFlow.redVolume S T x tau := by
  let u : ℕ → ℝ := fun j ↦ T - (T - tau) * (1 / ((j : ℝ) + 1))
  have hu (j : ℕ) : tau ≤ u j ∧ u j < T := by
    have hden : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hfracpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have hfracle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 :=
      (div_le_one hden).mpr (by linarith only [Nat.cast_nonneg (α := ℝ) j])
    have hdiff : 0 < T - tau := sub_pos.mpr htauT
    have hprod := mul_le_mul_of_nonneg_left hfracle hdiff.le
    have hprodpos := mul_pos hdiff hfracpos
    constructor <;> dsimp only [u] <;> nlinarith
  have hup (j : ℕ) : 0 < u j ∧ u j < T := ⟨htau.trans_le (hu j).1, (hu j).2⟩
  have hulim : Tendsto u atTop (𝓝 T) := by
    simpa only [u, mul_zero, sub_zero] using
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))
  have hanti (j : ℕ) : DifferentialGeometry.PDE.RicciFlow.redVolume S T x (u j) ≤
      DifferentialGeometry.PDE.RicciFlow.redVolume S T x tau := by
    apply redVolume_anti_of_rm S hS T hg x hRmQual htau (hu j).1
    intro t ht
    exact hreg ⟨(sub_pos.mpr (hu j).2).trans_le ht.1, ht.2⟩
  exact (redVolume_initial_le_liminf_of_rm S hS B T hT hg x hcarrier hreg hRm
    u hup hulim).trans
      (liminf_le_of_frequently_le (Eventually.of_forall hanti).frequently)

theorem redVolume_initial_le_of_bounded_rm_on_nonnegative_carrier
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (hg : RiemannianMetricComplete (I := I) (S.base.metric T)) (x : M)
    (hnonneg : D.carrier ⊆ Ici (0 : ℝ))
    (hcarrier : Icc (0 : ℝ) T ⊆ D.carrier)
    (hreg : Ioc (0 : ℝ) T ⊆ D.regular)
    (hRm : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ B)
    (tau : ℝ) (htau : 0 < tau) (htauT : tau < T) :
    DifferentialGeometry.PDE.RicciFlow.redVolume S T x T ≤
      DifferentialGeometry.PDE.RicciFlow.redVolume S T x tau := by
  obtain ⟨B, hB⟩ := hRm
  apply redVolume_initial_le_of_rm S hS B T (htau.trans htauT) hg x hcarrier hreg hB
    ?_ tau htau htauT
  intro sigma _hsigma hslab
  refine ⟨B, ?_⟩
  intro t ht z
  exact hB t ⟨hnonneg (D.regular_subset (hslab ht)), ht.2⟩ z

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InitialVolumeEndpoint.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/OriginalVolumeSplit.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Filter Function MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow

def reducedSourceGaussianTail (n : ℕ) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ y : EuclideanSpace ℝ (Fin n) in {y | R < ‖y‖},
    ENNReal.ofReal (((Real.pi : ℝ) ^ ((n : ℝ) / 2))⁻¹ *
      Real.exp (-‖y‖ ^ 2)) ∂volume

theorem reducedSourceGaussianTail_small (n : ℕ) [NeZero n]
    (eta : ℝ≥0∞) (heta : 0 < eta) :
    ∃ eps₀ : ℝ, 0 < eps₀ ∧ eps₀ < 1 ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ eps₀ →
        reducedSourceGaussianTail n (1 / (10 * Real.sqrt eps)) ≤ eta := by
  obtain ⟨R, hR, htail⟩ := gaussianPosDef_uniform_tail (n := Fin n) eta heta
  have hstd : reducedSourceGaussianTail n R ≤ eta := by
    have hh := htail (1 : Matrix (Fin n) (Fin n) ℝ) Matrix.PosDef.one
    rw [gaussSPDTail_eq _ Matrix.PosDef.one R] at hh
    simpa only [reducedSourceGaussianTail, Fintype.card_fin] using hh
  let d : ℝ := 1 / (10 * (R + 1))
  have hRone : 0 < R + 1 := by linarith
  have hd : 0 < d := one_div_pos.mpr (mul_pos (by norm_num) hRone)
  let eps₀ : ℝ := min (1 / 2) (d ^ 2)
  refine ⟨eps₀, lt_min (by norm_num) (sq_pos_of_pos hd), ?_, ?_⟩
  · exact (min_le_left (1 / 2 : ℝ) (d ^ 2)).trans_lt (by norm_num)
  intro eps heps hsmall
  have hsqrt : Real.sqrt eps ≤ d :=
    (Real.sqrt_le_iff).mpr ⟨hd.le, hsmall.trans (min_le_right _ _)⟩
  have hcut : R ≤ 1 / (10 * Real.sqrt eps) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr heps))).mpr
    calc
      R * (10 * Real.sqrt eps) ≤ (R + 1) * (10 * Real.sqrt eps) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (R + 1) * (10 * d) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hRone.le
      _ = 1 := by dsimp only [d]; field_simp [hRone.ne']
  exact (MeasureTheory.lintegral_mono_set
    (fun y hy ↦ lt_of_le_of_lt hcut hy)).trans hstd

section Geometry

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
theorem lSourceGaussian_tail_eq_reducedSourceGaussianTail
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (x : M) (R : ℝ) :
    (∫⁻ Z : E in {Z | R < Real.sqrt ((S.base.metric T).inner x Z Z)},
      ENNReal.ofReal (lSourceGaussian S T x Z) ∂modelHaar (E := E)) =
        reducedSourceGaussianTail (Module.finrank ℝ E) R := by
  rw [lSourceGaussian_tail_eq_spd S T x R]
  simpa only [reducedSourceGaussianTail, Fintype.card_fin] using
    gaussSPDTail_eq (lSourceGram S T x) (lSourceGram_posDef S T x) R

omit [NeZero (Module.finrank ℝ E)] in
private theorem original_min_and_nonconj
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K)
    {tau : ℝ} (htau : 0 < tau) {Z : E}
    (hZ : Z ∈ lInjDomain S T x tau) :
    (Z, tau) ∈ lMinDomain S T x ∧ ¬ IsLConjugate S T x Z tau := by
  obtain ⟨sigma, hlt, hmin⟩ := hZ
  have hsigma : 0 < sigma := lMinDomain_pos S T x Z sigma hmin
  have hdom : (Z, sigma) ∈ lExpPosDom S T x :=
    ((mem_lMinDomain S T x Z sigma).mp hmin).1
  have hreg : Icc (T - sigma) T ⊆ D.regular := by
    intro t ht
    have hnonneg : 0 ≤ T - t := sub_nonneg.mpr ht.2
    have hback : T - t ≤ sigma := by linarith only [ht.1]
    have hclock := lExpPosDom_regularity S T x Z hdom
      ⟨Real.sqrt_nonneg (T - t), Real.sqrt_le_sqrt hback⟩
    have heq : T - (Real.sqrt (T - t)) ^ 2 = t := by
      rw [Real.sq_sqrt hnonneg]; ring
    simpa only [heq] using hclock
  obtain ⟨K, hK⟩ := hRm sigma hsigma hreg
  exact ⟨lMinDomain_down_of_rm S hS K T x Z hmin htau hlt.le hK,
    lMinVec_nconj_lt_of_rm S hS K T x hmin hlt hK⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem original_ray_redLength_lower_of_fixed_set_rm
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (x : M) (r : ℝ) (hr : 0 < r) {U : Set M}
    (hRmQual : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K)
    (hRm : ∀ t ∈ Icc (T - r ^ 2) T, ∀ y ∈ U,
      r ^ 4 * normSq0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) ≤ 1)
    {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1) {Z : E}
    (hZ : Z ∈ lInjDomain S T x (eps * r ^ 2))
    (hcontain : ∀ s ∈ Icc (0 : ℝ) (Real.sqrt (eps * r ^ 2)),
      lRegularizedCurve S T x Z s ∈ U) :
    -((Module.finrank ℝ E : ℝ) ^ 2 * eps) ≤
      redLength S T x (lExp S T x Z (eps * r ^ 2)) (eps * r ^ 2) := by
  let tau : ℝ := eps * r ^ 2
  let b : ℝ := Real.sqrt tau
  let n : ℝ := Module.finrank ℝ E
  let K : ℝ := n ^ 2 * Real.sqrt (1 / r ^ 4)
  let alpha : ℝ → M := lRegularizedCurve S T x Z
  have htau : 0 < tau := mul_pos heps (sq_pos_of_pos hr)
  have hb : 0 < b := Real.sqrt_pos.mpr htau
  have hbSq : b ^ 2 = tau := Real.sq_sqrt htau.le
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg n) (Real.sqrt_nonneg _)
  have hmin := (original_min_and_nonconj S hS T x hRmQual htau hZ).1
  have hdom : (Z, tau) ∈ lExpPosDom S T x :=
    ((mem_lMinDomain S T x Z tau).mp hmin).1
  have hbdom : b ∈ lRegularizedDomain S T x Z :=
    ((mem_lExpPosDom S T x Z tau).mp hdom).2.2
  have halpha : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 alpha (Icc 0 b) :=
    lRegularizedCurve_c1On S hS T x Z hbdom
  have hregRay : ∀ s ∈ Icc (0 : ℝ) b, T - s ^ 2 ∈ D.regular :=
    fun s hs ↦ lRegularizedDomain_regularity S T x Z
      (lRegularizedDomain_segment S T x Z hbdom hs.1 hs.2)
  have hLagInt : IntervalIntegrable (lRegularizedLagrangian S T alpha) volume 0 b :=
    intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one S hS.smoothMetric ⟨hS.scalarCont⟩ T 0 b hb.le alpha halpha hregRay
  have hLagLower : ∀ s ∈ Icc (0 : ℝ) b,
      -2 * b ^ 2 * K ≤ lRegularizedLagrangian S T alpha s := by
    intro s hs
    have hsSq : s ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hs.1 hb.le).mpr hs.2
    have hbRad : b ^ 2 ≤ r ^ 2 := by
      rw [hbSq]; dsimp only [tau]; nlinarith [sq_nonneg r]
    have htime : T - s ^ 2 ∈ Icc (T - r ^ 2) T :=
      ⟨by linarith, by nlinarith [sq_nonneg s]⟩
    have hcurv : normSq0S (I := I) (S.base.metric (T - s ^ 2)) (alpha s) 4
        (S.base.rm04 (T - s ^ 2) (alpha s)) ≤ 1 / r ^ 4 := by
      apply (le_div_iff₀ (pow_pos hr 4)).mpr
      simpa only [mul_comm] using hRm (T - s ^ 2) htime (alpha s) (hcontain s hs)
    have hsc0 := scalar_abs_le_rm (I := I) (S.base.metric (T - s ^ 2)) (alpha s)
    have hsc1 : |S.scalar (T - s ^ 2) (alpha s)| ≤
        n ^ 2 * Real.sqrt (normSq0S (I := I)
          (S.base.metric (T - s ^ 2)) (alpha s) 4
          (S.base.rm04 (T - s ^ 2) (alpha s))) := by
      simpa only [n, SolutionOn.scalar, SolutionFamily.scalar, SolutionFamily.rm04,
        metricRm04_apply,
        show Module.finrank ℝ (TangentSpace I (alpha s)) = Module.finrank ℝ E from rfl]
        using hsc0
    have hsc : -K ≤ S.scalar (T - s ^ 2) (alpha s) := by
      have habs : |S.scalar (T - s ^ 2) (alpha s)| ≤ K :=
        hsc1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcurv) (sq_nonneg n))
      exact (neg_le_neg habs).trans (neg_abs_le _)
    have hkin : 0 ≤ (1 / 2 : ℝ) *
        (S.base.metric (T - s ^ 2)).inner (alpha s)
          (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s) := by
      apply mul_nonneg (by norm_num)
      by_cases hv : lVelocity (I := I) alpha s = 0
      · rw [hv, ((S.base.metric (T - s ^ 2)).inner (alpha s)).map_zero, zero_apply]
      · exact ((S.base.metric (T - s ^ 2)).pos (alpha s)
          (lVelocity (I := I) alpha s) hv).le
    have hscalar : -2 * b ^ 2 * K ≤ 2 * s ^ 2 * S.scalar (T - s ^ 2) (alpha s) := by
      have h₁ : -2 * b ^ 2 * K ≤ -2 * s ^ 2 * K := by nlinarith
      have h₂ : -2 * s ^ 2 * K ≤ 2 * s ^ 2 * S.scalar (T - s ^ 2) (alpha s) := by
        nlinarith [sq_nonneg s]
      exact h₁.trans h₂
    dsimp only [lRegularizedLagrangian]
    linarith
  have haction : -2 * b ^ 2 * K * b ≤ lRegularizedAction S T alpha 0 b := by
    have hm := intervalIntegral.integral_mono_on hb.le
      (show IntervalIntegrable (fun _ : ℝ ↦ -2 * b ^ 2 * K) volume 0 b from
        intervalIntegrable_const) hLagInt hLagLower
    change -2 * b ^ 2 * K * b ≤ ∫ s in 0..b, lRegularizedLagrangian S T alpha s
    calc
      -2 * b ^ 2 * K * b = b * (-2 * b ^ 2 * K) := by ring
      _ ≤ ∫ s in 0..b, lRegularizedLagrangian S T alpha s := by
        simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using hm
  have hcost : lCost S T x (lExp S T x Z tau) tau = lRegularizedAction S T alpha 0 b := by
    have hlen : lLength S T (fun q : ℝ ↦ lExp S T x Z q) 0 tau =
        lRegularizedAction S T alpha 0 b := by
      change lLength S T (squareRootReparametrization alpha) 0 tau = lRegularizedAction S T alpha 0 b
      exact lLength_squareRootReparametrization_eq_lRegularizedAction S T alpha tau htau.le
    exact (((mem_lMinDomain S T x Z tau).mp hmin).2.symm).trans hlen
  have hscale : r ^ 2 * K = n ^ 2 := by
    dsimp only [K]
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring,
      show 1 / (r ^ 2) ^ 2 = (1 / r ^ 2) ^ 2 by field_simp,
      Real.sqrt_sq (one_div_pos.mpr (sq_pos_of_pos hr)).le]
    field_simp [hr.ne']
  have hbK : b ^ 2 * K = n ^ 2 * eps := by
    rw [hbSq]
    change eps * r ^ 2 * K = n ^ 2 * eps
    calc
      eps * r ^ 2 * K = eps * (r ^ 2 * K) := by ring
      _ = n ^ 2 * eps := by rw [hscale]; ring
  change -(n ^ 2 * eps) ≤ redLength S T x (lExp S T x Z tau) tau
  rw [redLength, hcost]
  apply (le_div_iff₀ (mul_pos (by norm_num) hb)).mpr
  calc
    -(n ^ 2 * eps) * (2 * Real.sqrt tau) = -2 * b ^ 2 * K * b := by
      change -(n ^ 2 * eps) * (2 * b) = -2 * b ^ 2 * K * b
      rw [← hbK]
      ring
    _ ≤ lRegularizedAction S T alpha 0 b := haction

variable [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

theorem redVolume_fixed_terminal_ball_split
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (time : RealTimeInterval.FlowTime D)
    (hgT : RiemannianMetricComplete (I := I) (S.base.metric (time : ℝ)))
    (B : FlowMetricBall S time)
    (hRmQual : ∀ sigma : ℝ, 0 < sigma → Icc ((time : ℝ) - sigma) (time : ℝ) ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc ((time : ℝ) - sigma) (time : ℝ), ∀ y : M,
        normSq0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K)
    (hslab : Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ D.carrier)
    (hreg : Ioc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ D.regular)
    (hRm : ∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ), ∀ y ∈ B.set,
      B.radius ^ 4 * normSq0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) ≤ 1)
    {eps : ℝ} (heps : 0 < eps) (heps1 : eps < 1)
    (hcontain : ∀ Z : E,
      Z ∈ lInjDomain S (time : ℝ) B.center (eps * B.radius ^ 2) →
      Real.sqrt ((S.base.metric (time : ℝ)).inner B.center Z Z) ≤
          1 / (10 * Real.sqrt eps) →
      ∀ s ∈ Icc (0 : ℝ) (Real.sqrt (eps * B.radius ^ 2)),
        lRegularizedCurve S (time : ℝ) B.center Z s ∈ B.set) :
    DifferentialGeometry.PDE.RicciFlow.redVolume
        S (time : ℝ) B.center (eps * B.radius ^ 2) ≤
      ENNReal.ofReal (Real.exp
        ((((Module.finrank ℝ E : ℝ) ^ 2 + (Module.finrank ℝ E : ℝ) ^ 3) * eps) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (eps * B.radius ^ 2) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))) * B.volume +
        reducedSourceGaussianTail (Module.finrank ℝ E) (1 / (10 * Real.sqrt eps)) := by
  let T : ℝ := time
  let n : ℝ := Module.finrank ℝ E
  let tau : ℝ := eps * B.radius ^ 2
  let R : ℝ := 1 / (10 * Real.sqrt eps)
  let c : ℝ := Real.exp
    (n ^ 2 * eps - (n / 2) * Real.log tau - (n / 2) * Real.log (4 * Real.pi))
  let v : ℝ := Real.exp (n ^ 3 * eps)
  let U : Set E := lInjDomain S T B.center tau
  let A : Set E := U ∩ {Z | Real.sqrt ((S.base.metric T).inner B.center Z Z) ≤ R}
  let C : Set E := U ∩ {Z | R < Real.sqrt ((S.base.metric T).inner B.center Z Z)}
  let f : E → ℝ≥0∞ := fun Z ↦
    ENNReal.ofReal (lReducedJacobian S T B.center Z tau * lSourceDensity S T B.center)
  have htau : 0 < tau := mul_pos heps (sq_pos_of_pos B.radius_pos)
  have hshort : Icc (T - tau) T ⊆ D.regular := by
    have hh : tau < B.radius ^ 2 := by
      simpa only [tau, one_mul] using
        mul_lt_mul_of_pos_right heps1 (sq_pos_of_pos B.radius_pos)
    intro t ht
    apply hreg
    exact ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨Φ, hsource, _himage, hmap⟩ :=
    exists_lExpPartial_of_rm S hS T hgT B.center hRmQual tau htau
  let Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1 :=
    { toPartialEquiv := Φ.toPartialEquiv
      open_source := Φ.open_source
      open_target := Φ.open_target
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.of_le (by norm_num)
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.of_le (by norm_num) }
  have hΨsource : Ψ.source = U := hsource
  have hΨmap : Set.EqOn Ψ (fun Z : E ↦ lExp S T B.center Z tau) Ψ.source := by
    intro Z hZ
    apply hmap
    change Z ∈ U
    rwa [← hΨsource]
  have hUmeas : MeasurableSet U := by rw [← hΨsource]; exact Ψ.open_source.measurableSet
  have hAmeas : MeasurableSet A := by
    apply hUmeas.inter
    apply measurableSet_le <;> fun_prop
  have hCmeas : MeasurableSet C := by
    apply hUmeas.inter
    apply measurableSet_lt <;> fun_prop
  have hAsource : A ⊆ Ψ.source := by rw [hΨsource]; exact inter_subset_left
  have hImageMeas : MeasurableSet (Ψ '' A) :=
    measurableSet_image_param_global (I := I) Ψ hAmeas hAsource
  have hImageBall : Ψ '' A ⊆ B.set := by
    rintro y ⟨Z, hZA, rfl⟩
    rw [hΨmap (hAsource hZA)]
    change lRegularizedCurve S T B.center Z (Real.sqrt tau) ∈ B.set
    exact hcontain Z hZA.1 hZA.2 (Real.sqrt tau) ⟨Real.sqrt_nonneg _, le_rfl⟩
  have hImageDen : ∀ y ∈ Ψ '' A, ENNReal.ofReal (redDensity S T B.center y tau) ≤
      ENNReal.ofReal c := by
    rintro y ⟨Z, hZA, rfl⟩
    rw [hΨmap (hAsource hZA)]
    apply ENNReal.ofReal_le_ofReal
    have hlen := original_ray_redLength_lower_of_fixed_set_rm
      S hS T B.center B.radius B.radius_pos hRmQual hRm heps heps1.le hZA.1
        (hcontain Z hZA.1 hZA.2)
    change -(n ^ 2 * eps) ≤ redLength S T B.center (lExp S T B.center Z tau) tau at hlen
    dsimp only [redDensity, c]
    apply Real.exp_le_exp.mpr
    linarith
  have hsmallEq : (∫⁻ Z in A, f Z ∂modelHaar (E := E)) =
      ∫⁻ y in Ψ '' A, ENNReal.ofReal (redDensity S T B.center y tau)
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric (T - tau)) := by
    rw [riemVol_param_lint (I := I) (S.base.metric (T - tau)) Ψ
      (fun y ↦ ENNReal.ofReal (redDensity S T B.center y tau)) hAmeas hAsource]
    refine MeasureTheory.setLIntegral_congr_fun hAmeas ?_
    intro Z hZA
    have hZsrc := hAsource hZA
    obtain ⟨hmin, hnconj⟩ := original_min_and_nonconj S hS T B.center hRmQual htau hZA.1
    have hdom := ((mem_lMinDomain S T B.center Z tau).mp hmin).1
    dsimp only [f]
    rw [paramDensity_eq_lExpDensity_of_eqOn S T B.center tau Ψ hΨmap Z hZsrc,
      hΨmap hZsrc]
    rw [← ENNReal.ofReal_mul (lExpDensity_pos_of_nonconj S T B.center Z tau hdom hnconj).le]
    exact congrArg ENNReal.ofReal
      (lRedJac_mul_src_of_nonconj S T B.center Z tau hdom hnconj)
  have hsmall : (∫⁻ Z in A, f Z ∂modelHaar (E := E)) ≤
      ENNReal.ofReal c *
        riemannianVolumeMeasure (I := I) (M := M) (S.base.metric (T - tau)) B.set := by
    rw [hsmallEq]
    calc
      _ ≤ ∫⁻ _y in Ψ '' A, ENNReal.ofReal c
          ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric (T - tau)) :=
        MeasureTheory.setLIntegral_mono' hImageMeas hImageDen
      _ ≤ ∫⁻ _y in B.set, ENNReal.ofReal c
          ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric (T - tau)) :=
        MeasureTheory.lintegral_mono_set hImageBall
      _ = _ := by rw [MeasureTheory.setLIntegral_const]
  have hopen : IsOpen B.set := by
    have hd : Continuous (fun y : M ↦
        riemannianEDistOf (I := I) (S.base.metric T) B.center y) := by
      simpa only [riemannianEDistOf] using
        DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist
          (S.base.metric T) B.center
    exact isOpen_lt hd continuous_const
  have hmove : riemannianVolumeMeasure (I := I) (M := M)
        (S.base.metric (T - tau)) B.set ≤ ENNReal.ofReal v * B.volume := by
    exact (fixed_set_volume_comparison_of_rm S hS T B.radius hopen.measurableSet
      B.radius_pos hslab hreg hRm heps heps1).2
  have hsmallFinal : (∫⁻ Z in A, f Z ∂modelHaar (E := E)) ≤
      ENNReal.ofReal (Real.exp
        ((n ^ 2 + n ^ 3) * eps - (n / 2) * Real.log tau -
          (n / 2) * Real.log (4 * Real.pi))) * B.volume := by
    calc
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal v * B.volume) :=
        hsmall.trans (mul_le_mul le_rfl hmove (by positivity) (by positivity))
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        have hcv : c * v = Real.exp
            ((n ^ 2 + n ^ 3) * eps - (n / 2) * Real.log tau -
              (n / 2) * Real.log (4 * Real.pi)) := by
          dsimp only [c, v]
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hcv]
  have htail : (∫⁻ Z in C, f Z ∂modelHaar (E := E)) ≤
      reducedSourceGaussianTail (Module.finrank ℝ E) R := by
    calc
      _ ≤ ∫⁻ Z : E in {Z | R < Real.sqrt ((S.base.metric T).inner B.center Z Z)},
          ENNReal.ofReal (lSourceGaussian S T B.center Z) ∂modelHaar (E := E) :=
        lRedJac_tail_le_of_rm S hS T B.center hRmQual tau R htau
      _ = _ := lSourceGaussian_tail_eq_reducedSourceGaussianTail S T B.center R
  have hunion : A ∪ C = U := by
    ext Z
    simp only [A, C, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hZ
      exact (le_or_gt (Real.sqrt ((S.base.metric T).inner B.center Z Z)) R).elim
        (fun h ↦ Or.inl ⟨hZ, h⟩) (fun h ↦ Or.inr ⟨hZ, h⟩)
  have hdisj : Disjoint A C := by
    rw [Set.disjoint_left]
    intro Z hZA hZC
    have hle : Real.sqrt ((S.base.metric T).inner B.center Z Z) ≤ R := hZA.2
    have hlt : R < Real.sqrt ((S.base.metric T).inner B.center Z Z) := hZC.2
    exact (not_lt_of_ge hle) hlt
  rw [redVolume_lint_of_rm S hS T hgT B.center hRmQual tau htau hshort]
  change (∫⁻ Z in U, f Z ∂modelHaar (E := E)) ≤ _
  calc
    _ = (∫⁻ Z in A, f Z ∂modelHaar (E := E)) +
        ∫⁻ Z in C, f Z ∂modelHaar (E := E) := by
      rw [← hunion]
      exact MeasureTheory.lintegral_union hCmeas hdisj
    _ ≤ _ := add_le_add hsmallFinal htail

end Geometry
end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/OriginalVolumeSplit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/GaussianTailRate.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open scoped ENNReal Topology

namespace DifferentialGeometry.PDE.RicciFlow

def reducedSourceGaussianTailRate (n : ℕ) : ℝ :=
  100 * (1 + ∫ y : EuclideanSpace ℝ (Fin n),
    ‖y‖ ^ 2 * (((Real.pi : ℝ) ^ ((n : ℝ) / 2))⁻¹ * Real.exp (-‖y‖ ^ 2)))

theorem reducedSourceGaussianTailRate_pos (n : ℕ) :
    0 < reducedSourceGaussianTailRate n := by
  have hmoment : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin n),
      ‖y‖ ^ 2 * (((Real.pi : ℝ) ^ ((n : ℝ) / 2))⁻¹ * Real.exp (-‖y‖ ^ 2)) :=
    integral_nonneg (fun y ↦ mul_nonneg (sq_nonneg ‖y‖)
      (mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg Real.pi_pos.le _))
        (Real.exp_pos _).le))
  unfold reducedSourceGaussianTailRate
  linarith only [hmoment]

private theorem reducedSourceGaussian_secondMoment_integrable (n : ℕ) [NeZero n] :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖y‖ ^ 2 * (((Real.pi : ℝ) ^ ((n : ℝ) / 2))⁻¹ * Real.exp (-‖y‖ ^ 2))) := by
  have h := gaussMoment_int (V := EuclideanSpace ℝ (Fin n)) 2 (a := 1) zero_lt_one
  apply (h.const_mul (((Real.pi : ℝ) ^ ((n : ℝ) / 2))⁻¹)).congr
  filter_upwards [] with y
  simp only [neg_one_mul]
  ring

theorem reducedSourceGaussianTail_le_rate_mul (n : ℕ) [NeZero n]
    (eps : ℝ) (heps : 0 < eps) :
    reducedSourceGaussianTail n (1 / (10 * Real.sqrt eps)) ≤
      ENNReal.ofReal (reducedSourceGaussianTailRate n * eps) := by
  let V := EuclideanSpace ℝ (Fin n)
  let d : V → ℝ := fun y ↦
    ((Real.pi : ℝ) ^ ((n : ℝ) / 2))⁻¹ * Real.exp (-‖y‖ ^ 2)
  let f : V → ℝ := fun y ↦ ‖y‖ ^ 2 * d y
  let A : Set V := {y | 1 / (10 * Real.sqrt eps) < ‖y‖}
  have hd : ∀ y : V, 0 ≤ d y := fun y ↦
    mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg Real.pi_pos.le _))
      (Real.exp_pos _).le
  have hf : ∀ y : V, 0 ≤ f y := fun y ↦ mul_nonneg (sq_nonneg ‖y‖) (hd y)
  have hfint : Integrable f := reducedSourceGaussian_secondMoment_integrable n
  have hscaled : Integrable (fun y : V ↦ (100 * eps) * f y) :=
    hfint.const_mul (100 * eps)
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hpoint : ∀ y ∈ A, d y ≤ (100 * eps) * f y := by
    intro y hy
    have hden : 0 < 10 * Real.sqrt eps := by positivity
    have hprod : 1 < ‖y‖ * (10 * Real.sqrt eps) := (div_lt_iff₀ hden).mp hy
    have hunit : 1 ≤ 100 * eps * ‖y‖ ^ 2 := by
      calc
        1 ≤ (‖y‖ * (10 * Real.sqrt eps)) ^ 2 := by
          simpa only [one_pow] using
            (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1)
              (mul_nonneg (norm_nonneg y) hden.le)).mpr hprod.le
        _ = 100 * eps * ‖y‖ ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt heps.le]
          ring
    calc
      d y = 1 * d y := (one_mul _).symm
      _ ≤ (100 * eps * ‖y‖ ^ 2) * d y := mul_le_mul_of_nonneg_right hunit (hd y)
      _ = (100 * eps) * f y := by dsimp only [f]; ring
  have htail : reducedSourceGaussianTail n (1 / (10 * Real.sqrt eps)) ≤
      ENNReal.ofReal ((100 * eps) * ∫ y : V, f y) := by
    calc
      reducedSourceGaussianTail n (1 / (10 * Real.sqrt eps)) =
          ∫⁻ y : V in A, ENNReal.ofReal (d y) := rfl
      _ ≤ ∫⁻ y : V in A, ENNReal.ofReal ((100 * eps) * f y) :=
        setLIntegral_mono' hA (fun y hy ↦ ENNReal.ofReal_le_ofReal (hpoint y hy))
      _ ≤ ∫⁻ y : V, ENNReal.ofReal ((100 * eps) * f y) := by
        simpa using lintegral_mono_set (subset_univ A)
      _ = ENNReal.ofReal (∫ y : V, (100 * eps) * f y) :=
        (ofReal_integral_eq_lintegral_ofReal hscaled
          (ae_of_all _ (fun y ↦ mul_nonneg (by positivity) (hf y)))).symm
      _ = ENNReal.ofReal ((100 * eps) * ∫ y : V, f y) := by
        rw [integral_const_mul]
  apply htail.trans
  apply ENNReal.ofReal_le_ofReal
  change (100 * eps) * (∫ y : V, f y) ≤
    (100 * (1 + ∫ y : V, f y)) * eps
  nlinarith only [heps]

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/GaussianTailRate.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ConnectedNoncollapse.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Riemannian
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow

def boundedGeometryNoncollapseEpsilon (n : ℕ) (H K c : ℝ) : ℝ :=
  min (originalRayLocalizationEpsilon n / 2)
    (min (1 / 2)
      (initialReducedVolumeLowerCoeff n H K c / (2 * reducedSourceGaussianTailRate n)))

def boundedGeometryNoncollapseCoeff (n : ℕ) (H K c : ℝ) : ℝ :=
  initialReducedVolumeLowerCoeff n H K c *
      boundedGeometryNoncollapseEpsilon n H K c ^ ((n : ℝ) / 2) /
    (2 * Real.exp ((n : ℝ) ^ 2 + (n : ℝ) ^ 3) *
      (4 * Real.pi) ^ (-(n : ℝ) / 2))

private theorem noncollapseEpsilon_bounds (n : ℕ) (H K c : ℝ)
    (hH : 0 < H) (hK : 0 < K) (hc : 0 < c) :
    0 < boundedGeometryNoncollapseEpsilon n H K c ∧
      boundedGeometryNoncollapseEpsilon n H K c ≤ originalRayLocalizationEpsilon n ∧
      boundedGeometryNoncollapseEpsilon n H K c < 1 ∧
      reducedSourceGaussianTailRate n * boundedGeometryNoncollapseEpsilon n H K c ≤
        initialReducedVolumeLowerCoeff n H K c / 2 := by
  let eps := boundedGeometryNoncollapseEpsilon n H K c
  have hloc := originalRayLocalizationEpsilon_pos n
  have hnu := initialReducedVolumeLowerCoeff_pos n H K c hH hK hc
  have hrate := reducedSourceGaussianTailRate_pos n
  have heps : 0 < eps :=
    lt_min (half_pos hloc)
      (lt_min (by norm_num) (div_pos hnu (mul_pos (by norm_num) hrate)))
  have hlocHalf : eps ≤ originalRayLocalizationEpsilon n / 2 := min_le_left _ _
  have hhalf : eps ≤ (1 / 2 : ℝ) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hratio : eps ≤ initialReducedVolumeLowerCoeff n H K c /
      (2 * reducedSourceGaussianTailRate n) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hprod := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hrate)).mp hratio
  exact ⟨heps, by linarith only [hlocHalf, hloc], by linarith only [hhalf],
    by nlinarith only [hprod]⟩

theorem boundedGeometryNoncollapseCoeff_pos (n : ℕ) (H K c : ℝ)
    (hH : 0 < H) (hK : 0 < K) (hc : 0 < c) :
    0 < boundedGeometryNoncollapseCoeff n H K c := by
  have heps := (noncollapseEpsilon_bounds n H K c hH hK hc).1
  unfold boundedGeometryNoncollapseCoeff
  exact div_pos
    (mul_pos (initialReducedVolumeLowerCoeff_pos n H K c hH hK hc)
      (Real.rpow_pos_of_pos heps _))
    (mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
      (Real.rpow_pos_of_pos (by positivity) _))

theorem boundedGeometryNoncollapseCoeff_antitoneOn (n : ℕ) (K c : ℝ)
    (hK : 0 < K) (hc : 0 < c) :
    AntitoneOn (fun H : ℝ ↦ boundedGeometryNoncollapseCoeff n H K c) (Ioi 0) := by
  intro H₁ hH₁ H₂ hH₂ hH
  have hnu := initialReducedVolumeLowerCoeff_antitoneOn n K c hK hc hH₁ hH₂ hH
  have hnu₁ := initialReducedVolumeLowerCoeff_pos n H₁ K c hH₁ hK hc
  have heps₂ := (noncollapseEpsilon_bounds n H₂ K c hH₂ hK hc).1
  have heps : boundedGeometryNoncollapseEpsilon n H₂ K c ≤
      boundedGeometryNoncollapseEpsilon n H₁ K c := by
    unfold boundedGeometryNoncollapseEpsilon
    exact min_le_min le_rfl (min_le_min le_rfl
      (div_le_div_of_nonneg_right hnu
        (mul_pos (by norm_num) (reducedSourceGaussianTailRate_pos n)).le))
  unfold boundedGeometryNoncollapseCoeff
  apply div_le_div_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul hnu
    (Real.rpow_le_rpow heps₂.le heps (by positivity))
    (Real.rpow_nonneg heps₂.le _) hnu₁.le

private theorem originalSplit_factor_le (n : ℕ) (eps r : ℝ)
    (heps : 0 < eps) (heps1 : eps < 1) (hr : 0 < r) :
    Real.exp (((n : ℝ) ^ 2 + (n : ℝ) ^ 3) * eps -
        ((n : ℝ) / 2) * Real.log (eps * r ^ 2) -
        ((n : ℝ) / 2) * Real.log (4 * Real.pi)) ≤
      (Real.exp ((n : ℝ) ^ 2 + (n : ℝ) ^ 3) *
          (4 * Real.pi) ^ (-(n : ℝ) / 2)) /
        (eps ^ ((n : ℝ) / 2) * r ^ n) := by
  have htau : 0 < eps * r ^ 2 := mul_pos heps (sq_pos_of_pos hr)
  have hpi : 0 < 4 * Real.pi := by positivity
  have htauPow : (eps * r ^ 2) ^ ((n : ℝ) / 2) =
      eps ^ ((n : ℝ) / 2) * r ^ n := by
    rw [Real.mul_rpow heps.le (sq_nonneg r)]
    congr 1
    calc
      (r ^ 2) ^ ((n : ℝ) / 2) = r ^ ((2 : ℝ) * ((n : ℝ) / 2)) := by
        rw [Real.rpow_mul hr.le, Real.rpow_two]
      _ = r ^ (n : ℝ) := by congr 1; ring
      _ = r ^ n := Real.rpow_natCast r n
  have hlogTau : Real.exp (((n : ℝ) / 2) * Real.log (eps * r ^ 2)) =
      eps ^ ((n : ℝ) / 2) * r ^ n := by
    rw [mul_comm, ← Real.rpow_def_of_pos htau]
    exact htauPow
  have hlogPi : Real.exp (((n : ℝ) / 2) * Real.log (4 * Real.pi)) =
      (4 * Real.pi) ^ ((n : ℝ) / 2) := by
    rw [mul_comm, ← Real.rpow_def_of_pos hpi]
  have hexp : Real.exp (((n : ℝ) ^ 2 + (n : ℝ) ^ 3) * eps) ≤
      Real.exp ((n : ℝ) ^ 2 + (n : ℝ) ^ 3) := by
    apply Real.exp_le_exp.mpr
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left heps1.le
        (by positivity : 0 ≤ (n : ℝ) ^ 2 + (n : ℝ) ^ 3)
  calc
    _ = Real.exp (((n : ℝ) ^ 2 + (n : ℝ) ^ 3) * eps) /
        (eps ^ ((n : ℝ) / 2) * r ^ n) / (4 * Real.pi) ^ ((n : ℝ) / 2) := by
      rw [Real.exp_sub, Real.exp_sub, hlogTau, hlogPi]
    _ ≤ Real.exp ((n : ℝ) ^ 2 + (n : ℝ) ^ 3) /
        (eps ^ ((n : ℝ) / 2) * r ^ n) / (4 * Real.pi) ^ ((n : ℝ) / 2) :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hexp (by positivity)) (by positivity)
    _ = _ := by
      rw [show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg hpi.le]
      ring

variable {E F M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace F] {I : ModelWithCorners ℝ E F} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace F M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M] {D : RealTimeInterval}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem fixed_terminal_ball_noncollapsed_connected
    (H K c : ℝ) (hH : 0 < H) (hK : 0 < K) (hc : 0 < c)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (time : RealTimeInterval.FlowTime D) (hT : 0 < (time : ℝ)) (hTH : (time : ℝ) ≤ H)
    (hnonneg : D.carrier ⊆ Ici (0 : ℝ))
    (hcarrier : Icc (0 : ℝ) (time : ℝ) ⊆ D.carrier)
    (hregular : Ioc (0 : ℝ) (time : ℝ) ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc (0 : ℝ) (time : ℝ),
      RiemannianMetricComplete (I := I) (S.base.metric t))
    (hbounded : ∃ Q : ℝ, ∀ t ∈ Icc (0 : ℝ) (time : ℝ), ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ Q)
    (hinit : ∀ z : M,
      Real.sqrt (normSq0S (I := I) (S.base.metric 0) z 4 (S.base.rm04 0 z)) ≤ K)
    (hInj : ∀ p : M, ENNReal.ofReal c ≤
      intrinsicInjectivityRadiusOf (I := I) (S.base.metric 0)
        (hcomplete 0 ⟨le_rfl, hT.le⟩) p)
    (B : FlowMetricBall S time)
    (hballSlab : Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ D.carrier)
    (hRm : ∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ), ∀ z ∈ B.set,
      B.radius ^ 4 * FlowMetricBall.rmNormSq S t z ≤ 1) :
    B.IsKappaNoncollapsed
      (boundedGeometryNoncollapseCoeff (Module.finrank ℝ E) H K c) := by
  let n := Module.finrank ℝ E
  let T : ℝ := time
  let r := B.radius
  let nu := initialReducedVolumeLowerCoeff n H K c
  let eps := boundedGeometryNoncollapseEpsilon n H K c
  let tau := eps * r ^ 2
  have hr : 0 < r := B.radius_pos
  have hnu : 0 < nu := initialReducedVolumeLowerCoeff_pos n H K c hH hK hc
  obtain ⟨heps, hepsLoc, heps1, hrate⟩ := noncollapseEpsilon_bounds n H K c hH hK hc
  have hleft : 0 ≤ T - r ^ 2 :=
    hnonneg (hballSlab ⟨le_rfl, sub_le_self _ (sq_nonneg _)⟩)
  have hrT : r ^ 2 ≤ T := by linarith only [hleft]
  have htau : 0 < tau := mul_pos heps (sq_pos_of_pos hr)
  have htauT : tau < T := by
    have hshort : tau < r ^ 2 := by
      simpa only [tau, one_mul] using mul_lt_mul_of_pos_right heps1 (sq_pos_of_pos hr)
    exact hshort.trans_le hrT
  have hballTimes : Icc (T - r ^ 2) T ⊆ Icc (0 : ℝ) T :=
    fun _ ht ↦ ⟨hleft.trans ht.1, ht.2⟩
  have hballReg : Ioc (T - r ^ 2) T ⊆ D.regular :=
    fun _ ht ↦ hregular ⟨hleft.trans_lt ht.1, ht.2⟩
  have hballComplete : ∀ t ∈ Icc (T - r ^ 2) T,
      RiemannianMetricComplete (I := I) (S.base.metric t) :=
    fun t ht ↦ hcomplete t (hballTimes ht)
  have hgT := hcomplete T ⟨hT.le, le_rfl⟩
  have hg0 := hcomplete 0 ⟨le_rfl, hT.le⟩
  obtain ⟨Q, hQ⟩ := hbounded
  have hqual : ∃ Q' : ℝ, 0 ≤ Q' ∧ ∀ t ∈ Icc (T - r ^ 2) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ Q' :=
    ⟨max Q 0, le_max_right _ _, fun t ht z ↦ (hQ t (hballTimes ht) z).trans (le_max_left _ _)⟩
  have hRmQual : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ Q' : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ Q' := by
    intro sigma _hsigma hslab
    exact ⟨Q, fun t ht z ↦ hQ t
      ⟨hnonneg (D.regular_subset (hslab ht)), ht.2⟩ z⟩
  have hcontain : ∀ Z : E, Z ∈ lInjDomain S T B.center tau →
      Real.sqrt ((S.base.metric T).inner B.center Z Z) ≤ 1 / (10 * Real.sqrt eps) →
      ∀ s ∈ Icc (0 : ℝ) (Real.sqrt tau), lRegularizedCurve S T B.center Z s ∈ B.set := by
    intro Z hZ hnorm s hs
    have hloc := lRegCurve_mem_terminal_third_ball_of_fixed_rm S hS B
      hballSlab hballReg hRm hballComplete hqual eps heps hepsLoc Z hnorm hZ s hs
    change riemannianEDistOf (I := I) (S.base.metric T) B.center
      (lRegularizedCurve S T B.center Z s) < ENNReal.ofReal r
    exact hloc.2.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [hr] : r / 3 ≤ r))
  have hinitial : ENNReal.ofReal nu ≤ DifferentialGeometry.PDE.RicciFlow.redVolume S T B.center T :=
    initial_reducedVolume_lower_connected H K c hH hK hc S hS T hT hTH
      hg0 hcarrier hregular ⟨Q, hQ⟩ hinit hInj B.center
  have htransfer : DifferentialGeometry.PDE.RicciFlow.redVolume S T B.center T ≤
      DifferentialGeometry.PDE.RicciFlow.redVolume S T B.center tau :=
    redVolume_initial_le_of_bounded_rm_on_nonnegative_carrier S hS T hgT B.center
      hnonneg hcarrier hregular ⟨Q, hQ⟩ tau htau htauT
  have hsplit := redVolume_fixed_terminal_ball_split S hS time hgT B
    hRmQual hballSlab hballReg hRm heps heps1 hcontain
  have htail : reducedSourceGaussianTail n (1 / (10 * Real.sqrt eps)) ≤
      ENNReal.ofReal (nu / 2) :=
    (reducedSourceGaussianTail_le_rate_mul n eps heps).trans
      (ENNReal.ofReal_le_ofReal hrate)
  let A := Real.exp (((n : ℝ) ^ 2 + (n : ℝ) ^ 3) * eps -
    ((n : ℝ) / 2) * Real.log tau - ((n : ℝ) / 2) * Real.log (4 * Real.pi))
  have hcombined : ENNReal.ofReal nu ≤ ENNReal.ofReal A * B.volume + ENNReal.ofReal (nu / 2) :=
    ((hinitial.trans htransfer).trans hsplit).trans (add_le_add le_rfl htail)
  have hkappa := boundedGeometryNoncollapseCoeff_pos n H K c hH hK hc
  refine ⟨hkappa, ?_⟩
  by_cases htop : B.volume = ⊤
  · rw [htop]
    exact le_top
  have hA : 0 < A := Real.exp_pos _
  have hreal := ENNReal.toReal_le_add hcombined
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hnu.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hA.le, ENNReal.toReal_ofReal (half_pos hnu).le] at hreal
  let d := Real.exp ((n : ℝ) ^ 2 + (n : ℝ) ^ 3) * (4 * Real.pi) ^ (-(n : ℝ) / 2)
  let u := eps ^ ((n : ℝ) / 2)
  let a := d / (u * r ^ n)
  have hd : 0 < d := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _)
  have hu : 0 < u := Real.rpow_pos_of_pos heps _
  have hrpow : 0 < r ^ n := pow_pos hr n
  have ha : 0 < a := div_pos hd (mul_pos hu hrpow)
  have hfactor : A ≤ a := originalSplit_factor_le n eps r heps heps1 hr
  have hhalf : nu / 2 ≤ a * B.volume.toReal := by
    have hmul : A * B.volume.toReal ≤ a * B.volume.toReal :=
      mul_le_mul_of_nonneg_right hfactor ENNReal.toReal_nonneg
    linarith only [hreal, hmul]
  have hkappaEq : boundedGeometryNoncollapseCoeff n H K c = nu * u / (2 * d) := by
    change nu * u /
        (2 * Real.exp ((n : ℝ) ^ 2 + (n : ℝ) ^ 3) *
          (4 * Real.pi) ^ (-(n : ℝ) / 2)) =
      nu * u / (2 * (Real.exp ((n : ℝ) ^ 2 + (n : ℝ) ^ 3) *
          (4 * Real.pi) ^ (-(n : ℝ) / 2)))
    rw [mul_assoc]
  have hproduct : a * (boundedGeometryNoncollapseCoeff n H K c * r ^ n) = nu / 2 := by
    rw [hkappaEq]
    change (d / (u * r ^ n)) * ((nu * u / (2 * d)) * r ^ n) = nu / 2
    field_simp [hd.ne', hu.ne', hrpow.ne']
  have hmass : boundedGeometryNoncollapseCoeff n H K c * r ^ n ≤ B.volume.toReal := by
    apply (mul_le_mul_iff_right₀ ha).mp
    rw [hproduct]
    exact hhalf
  calc
    ENNReal.ofReal (boundedGeometryNoncollapseCoeff n H K c) * ENNReal.ofReal r ^ n =
        ENNReal.ofReal (boundedGeometryNoncollapseCoeff n H K c * r ^ n) := by
      rw [ENNReal.ofReal_mul hkappa.le, ENNReal.ofReal_pow hr.le]
    _ ≤ ENNReal.ofReal B.volume.toReal := ENNReal.ofReal_le_ofReal hmass
    _ ≤ B.volume := ENNReal.ofReal_toReal_le

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ConnectedNoncollapse.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CompleteNoncollapse.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E F M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace F] {I : ModelWithCorners ℝ E F} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace F M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem fixed_terminal_ball_noncollapsed_complete
    (H K c : ℝ) (hH : 0 < H) (hK : 0 < K) (hc : 0 < c)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (time : RealTimeInterval.FlowTime D) (hT : 0 < (time : ℝ)) (hTH : (time : ℝ) ≤ H)
    (hnonneg : D.carrier ⊆ Ici (0 : ℝ))
    (hcarrier : Icc (0 : ℝ) (time : ℝ) ⊆ D.carrier)
    (hregular : Ioc (0 : ℝ) (time : ℝ) ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc (0 : ℝ) (time : ℝ),
      RiemannianMetricComplete (I := I) (S.base.metric t))
    (hbounded : ∃ Q : ℝ, ∀ t ∈ Icc (0 : ℝ) (time : ℝ), ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ Q)
    (hinit : ∀ z : M,
      Real.sqrt (normSq0S (I := I) (S.base.metric 0) z 4 (S.base.rm04 0 z)) ≤ K)
    (hInj : ∀ p : M, ENNReal.ofReal c ≤
      intrinsicInjectivityRadiusOf (I := I) (S.base.metric 0)
        (hcomplete 0 ⟨le_rfl, hT.le⟩) p)
    (B : FlowMetricBall S time)
    (hballSlab : Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ D.carrier)
    (hRm : ∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ), ∀ z ∈ B.set,
      B.radius ^ 4 * FlowMetricBall.rmNormSq S t z ≤ 1) :
    B.IsKappaNoncollapsed
      (boundedGeometryNoncollapseCoeff (Module.finrank ℝ E) H K c) := by
  let C := connectedComponentOpen (I := I) B.center
  let : SigmaCompactSpace C :=
    (isClosed_connectedComponent (x := B.center)).sigmaCompactSpace
  let : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := I) B.center
  let : T2Space (TangentBundle I C) := inferInstance
  let SC : SolutionOn (I := I) (M := C) D := solutionOnRestrictOpen (I := I) S C
  let BC : FlowMetricBall SC time := FlowMetricBall.onConnectedComponent B
  have hSC : IsSolutionOn SC := isSolutionOn_restrict_connCompOpen S hS B.center
  have hcompleteC : ∀ t ∈ Icc (0 : ℝ) (time : ℝ),
      RiemannianMetricComplete (I := I) (SC.base.metric t) := by
    intro t ht
    exact riemannianMetricComplete_restrictOpen_connCompOpen
      (I := I) (S.base.metric t) B.center (hcomplete t ht)
  have hnormC (t : ℝ) (x : C) :
      FlowMetricBall.rmNormSq SC t x = FlowMetricBall.rmNormSq S t (x : M) :=
    rmNormSq_restrict_connCompOpen S B.center t x
  have hboundedC : ∃ Q : ℝ, ∀ t ∈ Icc (0 : ℝ) (time : ℝ), ∀ z : C,
      normSq0S (I := I) (SC.base.metric t) z 4 (SC.base.rm04 t z) ≤ Q := by
    obtain ⟨Q, hQ⟩ := hbounded
    refine ⟨Q, ?_⟩
    intro t ht z
    change FlowMetricBall.rmNormSq SC t z ≤ Q
    rw [hnormC]
    exact hQ t ht (z : M)
  have hinitC : ∀ z : C,
      Real.sqrt (normSq0S (I := I) (SC.base.metric 0) z 4 (SC.base.rm04 0 z)) ≤ K := by
    intro z
    change Real.sqrt (FlowMetricBall.rmNormSq SC 0 z) ≤ K
    rw [hnormC]
    exact hinit (z : M)
  have hInjC : ∀ p : C, ENNReal.ofReal c ≤
      intrinsicInjectivityRadiusOf (I := I) (SC.base.metric 0)
        (hcompleteC 0 ⟨le_rfl, hT.le⟩) p := by
    intro p
    exact (hInj (p : M)).trans
      (intrinsicInjectivityRadiusOf_le_restrictOpen_connCompOpen (I := I)
        (S.base.metric 0) (hcomplete 0 ⟨le_rfl, hT.le⟩) B.center p)
  obtain ⟨hballSlabC, hRmC⟩ :=
    FlowMetricBall.fixed_terminal_rm_control_onConnectedComponent B hballSlab hRm
  have hBC : BC.IsKappaNoncollapsed
      (boundedGeometryNoncollapseCoeff (Module.finrank ℝ E) H K c) :=
    fixed_terminal_ball_noncollapsed_connected H K c hH hK hc SC hSC time hT hTH
      hnonneg hcarrier hregular hcompleteC hboundedC hinitC hInjC BC hballSlabC hRmC
  exact (FlowMetricBall.onConnectedComponent_noncollapsed_iff B
    (boundedGeometryNoncollapseCoeff (Module.finrank ℝ E) H K c)).mp hBC

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CompleteNoncollapse.lean ======
