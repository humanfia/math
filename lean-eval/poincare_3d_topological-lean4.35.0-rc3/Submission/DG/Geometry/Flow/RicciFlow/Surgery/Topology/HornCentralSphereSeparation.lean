-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HornNeckImprovement.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NeckRegionAxialArms.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NeckChainAxialArms.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HornCentralSphereSeparation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.UniformKappaCanonicalThreshold
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointArmBounds
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedNeckLimit
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckLocalTransport
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CylinderAxialDistance
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CylinderBallCapture
import Submission.DG.Geometry.Comparison.MetricDistanceTransfer
import Submission.DG.Geometry.Comparison.Toponogov.ComparisonAngle
import Submission.DG.Geometry.Geodesic.MinimizingArm
import Submission.DG.Geometry.Metric.ConnectedComponentDistance
import Submission.DG.Geometry.Metric.Comparison.DistanceScaling
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBall
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransverseCrossingPath
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.HornNeckEssentiality
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.HornEndpointRadius
import Submission.DG.Geometry.Metric.Distance.CompactMinimizer

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HornNeckImprovement.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private theorem hornCurvatureOperatorLowerBoundAt_mono {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    (g : SmoothRiemannianMetric I3 M) (x : M)
    (A : algebraicCurvatureTensorSubmodule (I := I3) (M := M) x) {K K' : ℝ}
    (h : curvatureOperatorLowerBoundAt (I := I3) g x A K) (hK : K ≤ K') :
    curvatureOperatorLowerBoundAt (I := I3) g x A K' := by
  intro n c v w
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I3) g x hdim
  have h1 := h n c v w
  have h2 := DimensionThree.algebraicCurvatureIdentityQuadraticEval_nonneg (I := I3) g x c v w
    basis horth
  have h3 := mul_le_mul_of_nonneg_right hK h2
  linarith

private theorem hornRescalePinchingFunction_antitone {Phi : ℝ → ℝ}
    (hPhi : Perelman.AdmissiblePinchingFunction Phi) {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hA : A₀ ≤ A) (v : ℝ) :
    Perelman.rescalePinchingFunction A Phi v ≤ Perelman.rescalePinchingFunction A₀ Phi v := by
  have hApos : 0 < A := hA₀.trans_le hA
  unfold Perelman.rescalePinchingFunction
  rcases le_or_gt v 0 with hv | hv
  · have h1 : Phi (A * v) ≤ Phi (A₀ * v) := hPhi.mono (by nlinarith)
    have h2 : A⁻¹ ≤ A₀⁻¹ := inv_anti₀ hA₀ hA
    have h3 := hPhi.pos (A * v)
    calc A⁻¹ * Phi (A * v) ≤ A₀⁻¹ * Phi (A * v) := mul_le_mul_of_nonneg_right h2 h3.le
      _ ≤ A₀⁻¹ * Phi (A₀ * v) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hA₀.le)
  · have hq := hPhi.quotientAntitoneOn (show A₀ * v ∈ Ioi 0 from mul_pos hA₀ hv)
      (show A * v ∈ Ioi 0 from mul_pos hApos hv) (mul_le_mul_of_nonneg_right hA hv.le)
    have e1 : A⁻¹ * Phi (A * v) = v * (Phi (A * v) / (A * v)) := by
      field_simp
    have e2 : A₀⁻¹ * Phi (A₀ * v) = v * (Phi (A₀ * v) / (A₀ * v)) := by
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hq hv.le

theorem exists_uniform_orientedWitness_of_parabolically_noncollapsed
    {delta : ℝ} (hd : 0 < delta) (hd1 : delta < 1) {kappa : ℝ} (hkappa : 0 < kappa)
    {rho : ℝ} (hrho : 0 < rho) {Phi : ℝ → ℝ} (hPhi : Perelman.AdmissiblePinchingFunction Phi) :
    ∃ Q₀ theta : ℝ, 0 < Q₀ ∧ 0 < theta ∧
      ∀ (P : OrientedThreeStage.{u}) (a s : ℝ) (G : P.IncomingSlab a s)
        (x : P.Carrier) (t : ℝ), t < s → Q₀ ≤ G.flow.scalar t x →
        a ≤ t - theta / G.flow.scalar t x →
        Perelman.PhiAlmostNonnegative G.flow (Icc (t - theta / G.flow.scalar t x) t) Phi →
        (∀ (τ : (RealTimeInterval.closedOpen a s G.lt).FlowTime)
          (B : Perelman.FlowMetricBall G.flow τ),
          t - theta / G.flow.scalar t x ≤ τ → (τ : ℝ) ≤ t → B.radius ≤ rho →
            B.IsParabolicallyRmControlled → B.IsKappaNoncollapsed kappa) →
        OrientedWitness G.flow P.orientation delta (kappa / modelNoncollapseFactor) x t := by
  have hA₀ : 0 < (rho ^ 2)⁻¹ := by positivity
  set kappa' := kappa / modelNoncollapseFactor
  have hkappa' : 0 < kappa' := div_pos hkappa modelNoncollapseFactor_pos
  have hkeq : modelNoncollapseFactor * kappa' = kappa :=
    mul_div_cancel₀ _ modelNoncollapseFactor_pos.ne'
  obtain ⟨r, hr, -, hmodel⟩ := abstract_model_theorem.{u} (eps := delta) (kappa := kappa')
    (sigma := 1) (Phi := Perelman.rescalePinchingFunction (rho ^ 2)⁻¹ Phi) hd hd1 hkappa'
    one_pos (hPhi.rescale hA₀)
  refine ⟨(rho ^ 2)⁻¹ * (r ^ 2)⁻¹, (r ^ 2)⁻¹, by positivity, by positivity, ?_⟩
  intro P a s G x t hts hQ hwin hpinch hnc
  have hR : 0 < G.flow.scalar t x := lt_of_lt_of_le (by positivity) hQ
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = r ^ 2 * G.flow.scalar t x := ⟨_, rfl⟩
  have hA : 0 < A := by rw [hAdef]; positivity
  have hAinv : A⁻¹ = (r ^ 2)⁻¹ / G.flow.scalar t x := by
    rw [hAdef, mul_inv, div_eq_mul_inv]
  have hA0A : (rho ^ 2)⁻¹ ≤ A := by
    have h1 := mul_le_mul_of_nonneg_left hQ (sq_nonneg r)
    have e : r ^ 2 * ((rho ^ 2)⁻¹ * (r ^ 2)⁻¹) = (rho ^ 2)⁻¹ := by
      field_simp
    rw [hAdef]
    linarith
  have hAi : 0 < A⁻¹ := inv_pos.mpr hA
  have hwin' : a ≤ t - A⁻¹ := by rw [hAinv]; exact hwin
  have htime : parabolicTime (t - a - A⁻¹) A 1 + a = t := by
    simp only [parabolicTime, one_div]
    ring
  let c := ConnectedComponents.mk x
  let U := P.componentOpen c
  let _ : CompactSpace U := P.component_compact c
  let _ : ConnectedSpace U := P.component_connected c
  let xU : U := ⟨x, rfl⟩
  have hτ0 : 0 ≤ t - a - A⁻¹ := by linarith
  have hτle : t - a - A⁻¹ ≤ t - a := by linarith
  let W : RealTimeInterval := RealTimeInterval.closed (t - a - A⁻¹) (t - a) hτle
  have hWcar : W.carrier ⊆
      (RealTimeInterval.closedOpen 0 (s - a) (sub_pos.mpr G.lt)).carrier := by
    intro v hv
    change v ∈ Icc (t - a - A⁻¹) (t - a) at hv
    change v ∈ Ico 0 (s - a)
    exact ⟨hτ0.trans hv.1, by linarith [hv.2]⟩
  have hWreg : W.regular ⊆
      (RealTimeInterval.closedOpen 0 (s - a) (sub_pos.mpr G.lt)).regular := by
    intro v hv
    change v ∈ Ioo (t - a - A⁻¹) (t - a) at hv
    change v ∈ Ioo 0 (s - a)
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  let S1 := G.componentTimeShift c
  have hS1 : IsSolutionOn S1 := G.isSolutionOn_componentTimeShift c
  let Sw := S1.timeRestrict W
  have hSw : IsSolutionOn Sw := isSolutionOn_timeRestrict hS1 hWcar hWreg
  have hτW : t - a - A⁻¹ ∈ W.carrier := ⟨le_rfl, hτle⟩
  let S2 := parabolicSolution Sw (t - a - A⁻¹) A hA hτW
  have hS2 : IsSolutionOn S2 := parabolicSolution_isSolutionOn Sw hSw _ A hA hτW
  let D3 : RealTimeInterval := RealTimeInterval.closed 0 1 zero_le_one
  have h3car : D3.carrier ⊆ (parabolicInterval W (t - a - A⁻¹) A hτW).carrier := by
    intro v hv
    change v ∈ Icc 0 1 at hv
    change t - a - A⁻¹ + v / A ∈ Icc (t - a - A⁻¹) (t - a)
    have h1 : 0 ≤ v / A := div_nonneg hv.1 hA.le
    have h2 : v / A ≤ A⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left hAi.le hv.2
    constructor <;> linarith
  have h3reg : D3.regular ⊆ (parabolicInterval W (t - a - A⁻¹) A hτW).regular := by
    intro v hv
    change v ∈ Ioo 0 1 at hv
    change t - a - A⁻¹ + v / A ∈ Ioo (t - a - A⁻¹) (t - a)
    have h1 : 0 < v / A := div_pos hv.1 hA
    have h2 : v / A < A⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_lt_of_lt_one_left hAi hv.2
    constructor <;> linarith
  let S3 := S2.timeRestrict D3
  have hS3 : IsSolutionOn S3 := isSolutionOn_timeRestrict hS2 h3car h3reg
  have hpinW : Perelman.PhiAlmostNonnegative Sw W.carrier Phi := by
    intro v hv y
    change v ∈ Icc (t - a - A⁻¹) (t - a) at hv
    have hv' : v + a ∈ Icc (t - (r ^ 2)⁻¹ / G.flow.scalar t x) t := by
      rw [← hAinv]
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hG := hpinch (v + a) hv' y.val
    change curvatureOperatorLowerBoundAt ((G.flow.base.metric (v + a)).restrictOpen U) y
      (metricAlgebraicCurvatureTensorAt ((G.flow.base.metric (v + a)).restrictOpen U) y)
      (Phi (metricScalarAt ((G.flow.base.metric (v + a)).restrictOpen U) y))
    rw [← DifferentialGeometry.localPullMetric_subtype_val, metricScalarAt_localPull,
      curvatureOperatorLowerBoundAt_localPullMetric_iff]
    exact hG
  have hpin2 := Perelman.phiAlmostNonnegative_paraSolution Sw hA hτW hpinW
  have hpin3 : Perelman.PhiAlmostNonnegative S3 D3.carrier
      (Perelman.rescalePinchingFunction (rho ^ 2)⁻¹ Phi) := by
    intro v hv y
    exact hornCurvatureOperatorLowerBoundAt_mono _ _ _ (hpin2 v (h3car hv) y)
      (hornRescalePinchingFunction_antitone hPhi hA₀ hA0A _)
  have hncAux : Perelman.ParabolicallyKappaNoncollapsedBelowScale
      ((G.flow.timeShift a).timeRestrict W) kappa rho := by
    refine ⟨hrho, ?_⟩
    intro v B hB hctrl
    have hv : (v : ℝ) ∈ Icc (t - a - A⁻¹) (t - a) := v.2
    have hva : (v : ℝ) + a ∈ (RealTimeInterval.closedOpen a s G.lt).carrier := by
      change (v : ℝ) + a ∈ Ico a s
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hlo : t - (r ^ 2)⁻¹ / G.flow.scalar t x ≤ (v : ℝ) + a := by
      rw [← hAinv]
      linarith [hv.1]
    let B' : Perelman.FlowMetricBall G.flow ⟨(v : ℝ) + a, hva⟩ :=
      ⟨B.center, B.radius, B.radius_pos⟩
    have hctrl' : B'.IsParabolicallyRmControlled := by
      refine ⟨fun q hq => ?_, fun q hq y hy => ?_⟩
      · have hq' : q - a ∈ W.carrier :=
          hctrl.1 ⟨by linarith [hq.1], by linarith [hq.2]⟩
        change q - a ∈ Icc (t - a - A⁻¹) (t - a) at hq'
        change q ∈ Ico a s
        exact ⟨by linarith [hq'.1], by linarith [hq'.2]⟩
      · have h := hctrl.2 (q - a) ⟨by linarith [hq.1], by linarith [hq.2]⟩ y hy
        change B.radius ^ 4 * Perelman.FlowMetricBall.rmNormSq G.flow (q - a + a) y ≤ 1 at h
        rwa [sub_add_cancel] at h
    exact hnc ⟨(v : ℝ) + a, hva⟩ B' hlo (by linarith [hv.2]) hB hctrl'
  have hncW : Perelman.ParabolicallyKappaNoncollapsedBelowScale Sw kappa rho :=
    parabolicallyKappaNoncollapsedBelowScale_restrictOpen_of_isClosed hncAux U
      (P.componentOpen_isClosed c)
  have hnc2 := Perelman.parabolicallyKappaNoncollapsedBelowScale_parabolicSolution Sw
    (t - a - A⁻¹) A hA hτW kappa rho hncW
  have hle : 1 ≤ Real.sqrt A * rho := by
    have h1 : Real.sqrt ((rho ^ 2)⁻¹) = rho⁻¹ := by
      rw [Real.sqrt_inv, Real.sqrt_sq hrho.le]
    have h2 : rho⁻¹ ≤ Real.sqrt A := h1 ▸ Real.sqrt_le_sqrt hA0A
    calc (1 : ℝ) = rho⁻¹ * rho := (inv_mul_cancel₀ hrho.ne').symm
      _ ≤ Real.sqrt A * rho := mul_le_mul_of_nonneg_right h2 hrho.le
  have hnc3 : Perelman.ParabolicallyKappaNoncollapsedBelowScale S3
      (modelNoncollapseFactor * kappa') 1 := by
    have hres := parabolicallyKappaNoncollapsedBelowScale_timeRestrict (S := S2) (D' := D3) h3car
      hnc2
    rw [hkeq]
    exact ⟨one_pos, fun v B hB => hres.2 v B (le_trans hB hle)⟩
  have hcurv : ∀ a' b' : ℝ, a' ≤ b' → Icc a' b' ⊆ D3.carrier → ∃ K : ℝ,
      ∀ v ∈ Icc a' b', ∀ y, Perelman.FlowMetricBall.rmNormSq S3 v y ≤ K := by
    intro a' b' _ hsub
    obtain ⟨K, _, hK⟩ := exists_curvature_bound_on_carrier_interval_of_isSolutionOn
      (I := I3) (M := U) S3 hS3 hsub
    refine ⟨K, fun v hv y => ?_⟩
    have h := hK v hv y
    simpa only [Perelman.FlowMetricBall.rmNormSq, SolutionFamily.rm04, metricRm04_apply,
      SolutionOn.family_metric] using h
  have hhyp : ClosedModelHypotheses S3 kappa' 1
      (Perelman.rescalePinchingFunction (rho ^ 2)⁻¹ Phi) :=
    { isSolution := hS3
      complete := fun v _ => RiemannianMetricComplete.of_compact (I := I3) (M := U)
        (S3.base.metric v)
      curvature := hcurv
      pinching := hpin3
      noncollapse := hnc3 }
  have hthr : r⁻¹ ^ 2 ≤ S3.scalar 1 xU := by
    have h1 : S3.scalar 1 xU =
        A⁻¹ * S1.scalar (parabolicTime (t - a - A⁻¹) A 1) xU := by
      rw [show S3.scalar = S2.scalar from rfl, parabolicSolution_scalar]
      rfl
    have h2 : A⁻¹ * G.flow.scalar t x = r⁻¹ ^ 2 := by
      rw [hAdef]
      field_simp
    rw [h1, G.componentTimeShift_scalar c, htime]
    exact h2.ge
  have hw3 : OrientedWitness S3 (P.componentOrientation c) delta kappa' xU 1 :=
    hmodel U (P.componentOrientation c) 1 le_rfl S3 hhyp xU 1 ⟨le_rfl, le_rfl⟩ hthr
  have hw2 : OrientedWitness S2 (P.componentOrientation c) delta kappa' xU 1 :=
    orientedWitness_of_timeRestrict h3car hw3
  have hwW : OrientedWitness Sw (P.componentOrientation c) delta kappa' xU
      (parabolicTime (t - a - A⁻¹) A 1) :=
    (orientedWitness_paraSolution_iff Sw (P.componentOrientation c) hA hτW 1 xU
      delta kappa').mp hw2
  have hw1 : OrientedWitness S1 (P.componentOrientation c) delta kappa' xU
      (parabolicTime (t - a - A⁻¹) A 1) :=
    orientedWitness_of_timeRestrict hWcar hwW
  have hwG : OrientedWitness G.flow P.orientation delta kappa' x
      (parabolicTime (t - a - A⁻¹) A 1 + a) :=
    hw1.ofComponentTimeShift
  rw [htime] at hwG
  exact hwG

theorem exists_strongNeck_threshold_of_minimizing_arms
    {delta : ℝ} (hdelta : 0 < delta) (hdelta1 : delta < 1 / 11) {angle : ℝ} (hangle : 0 < angle)
    {kappa : ℝ} (hkappa : 0 < kappa) {rho : ℝ} (hrho : 0 < rho) {Phi : ℝ → ℝ}
    (hPhi : Perelman.AdmissiblePinchingFunction Phi) :
    ∃ D Q₀ theta : ℝ, 0 < D ∧ 0 < Q₀ ∧ 0 < theta ∧
      ∀ (P : OrientedThreeStage.{u}) (a s : ℝ) (G : P.IncomingSlab a s)
        (x : P.Carrier) (t : ℝ), t < s → Q₀ ≤ G.flow.scalar t x →
        a ≤ t - theta / G.flow.scalar t x →
        Perelman.PhiAlmostNonnegative G.flow (Icc (t - theta / G.flow.scalar t x) t) Phi →
        (∀ (τ : (RealTimeInterval.closedOpen a s G.lt).FlowTime)
          (B : Perelman.FlowMetricBall G.flow τ),
          t - theta / G.flow.scalar t x ≤ τ → (τ : ℝ) ≤ t → B.radius ≤ rho →
            B.IsParabolicallyRmControlled → B.IsKappaNoncollapsed kappa) →
        ∀ (arms : Fin 2 → MinimizingArm (G.flow.base.metric t) x) (ell : Fin 2 → ℝ),
          (∀ j, ell j ∈ Ioc 0 (arms j).length) →
          (∀ j, Real.sqrt (G.flow.scalar t x) * ell j ∈ Icc D (2 * D)) →
          angle ≤ comparisonAngle (ell 0) (ell 1)
            (metricDistance (G.flow.base.metric t) ((arms 0).point (ell 0))
              ((arms 1).point (ell 1))) →
          Nonempty (StrongNeck G.flow delta x t) := by
  classical
  obtain ⟨dseq, hdpos, hdzero, hlimit⟩ :=
    exists_windowed_tolerances_for_original_arm_cylinder_limit.{u}
  let eps : ℕ → ℝ := fun i => min (dseq i) (1 / 2)
  have heps : ∀ i, 0 < eps i := fun i => lt_min (hdpos i) (by norm_num)
  have heps1 : ∀ i, eps i < 1 := fun i => (min_le_right _ _).trans_lt (by norm_num)
  have hthr := fun i => exists_uniform_orientedWitness_of_parabolically_noncollapsed.{u}
    (heps i) (heps1 i) hkappa hrho hPhi
  choose Q th hQ hth hW using hthr
  by_contra hno
  have key : ∀ i : ℕ, ∃ (P : OrientedThreeStage.{u}) (a s : ℝ) (G : P.IncomingSlab a s)
      (x : P.Carrier) (t : ℝ) (arms : Fin 2 → MinimizingArm (G.flow.base.metric t) x)
      (ell : Fin 2 → ℝ),
      OrientedWitness G.flow P.orientation (eps i) (kappa / modelNoncollapseFactor) x t ∧
      (∀ j, ell j ∈ Ioc 0 (arms j).length) ∧
      (∀ j, Real.sqrt (G.flow.scalar t x) * ell j ∈ Icc ((i : ℝ) + 1) (2 * ((i : ℝ) + 1))) ∧
      angle ≤ comparisonAngle (ell 0) (ell 1)
        (metricDistance (G.flow.base.metric t) ((arms 0).point (ell 0))
          ((arms 1).point (ell 1))) ∧
      IsEmpty (StrongNeck G.flow delta x t) := by
    intro i
    by_contra hi
    apply hno
    refine ⟨(i : ℝ) + 1, Q i, th i, by positivity, hQ i, hth i, ?_⟩
    intro P a s G x t hts hQx hwin hpinch hnc arms ell hell hlen hang
    by_contra hn
    exact hi ⟨P, a, s, G, x, t, arms, ell, hW i P a s G x t hts hQx hwin hpinch hnc,
      hell, hlen, hang, not_nonempty_iff.mp hn⟩
  choose P a s G x t arms ell hOW hell hlen hang hempty using key
  let W := fun i => (hOW i).choose
  have hregular : ∀ i, Ioo (t i - (eps i * (G i).flow.scalar (t i) (x i))⁻¹) (t i) ⊆
      (RealTimeInterval.closedOpen (a i) (s i) (G i).lt).regular := by
    intro i
    simpa only [RealTimeInterval.closedOpen, interior_Icc, interior_Ico] using
      interior_mono (W i).window_mem
  obtain ⟨L, phi, hphi, hL, _hbase, F, hcmp, _p, _e, _hmark, _hmetric, hnecks, _⟩ :=
    hlimit (fun i => (P i).Carrier) (fun i => RealTimeInterval.closedOpen (a i) (s i) (G i).lt)
      (fun i => (G i).flow) (fun i => (G i).equation) (fun i => (P i).orientation)
      (kappa / modelNoncollapseFactor) x t eps W (fun i => min_le_left _ _) hregular
      arms ell hell hlen angle hangle (Eventually.of_forall hang)
  have hepsZero : Tendsto eps atTop (𝓝 0) :=
    squeeze_zero (fun i => (heps i).le) (fun i => min_le_left _ _) hdzero
  have htol : 0 < neckModelTolerance (delta / 2) := neckModelTolerance_pos (half_pos hdelta)
  let beta := min (neckModelTolerance (delta / 2) / 2) (1 / 22)
  have hbeta : 0 < beta := lt_min (half_pos htol) (by norm_num)
  have hbeta1 : beta < 1 / 11 := (min_le_right _ _).trans_lt (by norm_num)
  have hbetaTol : beta < neckModelTolerance (delta / 2) :=
    (min_le_left _ _).trans_lt (half_lt_self htol)
  obtain ⟨nk, _⟩ := hnecks beta hbeta hbeta1
  let _ : ConnectedSpace L.M := hL.connected
  have hcomplete : MetricComplete (L.atTime 0) := hL.complete 0 (by simp)
  have hev := StrongNeck.eventually_transport_of_windowed_models (fun i => (G i).equation) W
    hepsZero hregular L hcomplete hphi.tendsto_atTop F hcmp nk (half_pos hdelta)
    (by linarith) hbetaTol
  obtain ⟨i, nk', _⟩ := hev.exists
  have hpt : (W (phi i)).embedding (F.map i L.basepoint) = x (phi i) := by
    rw [show F.map i L.basepoint = (W (phi i)).model.basepoint from F.basepoint_map i]
    exact (W (phi i)).base_map
  have h2 : 2 * (delta / 2) = delta := by ring
  rw [hpt, h2] at nk'
  exact (hempty (phi i)).false nk'

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HornNeckImprovement.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NeckRegionAxialArms.lean ======
section


noncomputable section

open Set
open DifferentialGeometry.Geometry.Comparison.Toponogov
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem exists_minimizingArm_of_edist_ne_top (g : SmoothRiemannianMetric I3 M)
    (hg : RiemannianMetricComplete g) {x y : M} (hxy : x ≠ y)
    (hfin : riemannianEDistOf g x y ≠ ⊤) :
    ∃ a : MinimizingArm g x, a.length = metricDistance g x y ∧ a.point a.length = y := by
  let C := connectedComponentOpen (I := I3) x
  have hyC : y ∈ (C : Set M) := by
    apply Geometry.Metric.edistOf_ball_subset_connCompOpen g x
      ((riemannianEDistOf g x y).toReal + 1)
    change riemannianEDistOf g x y < ENNReal.ofReal _
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hfin,
      ENNReal.ofReal_one]
    exact ENNReal.lt_add_right hfin one_ne_zero
  let _ : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := I3) x
  let _ : SigmaCompactSpace C := (isClosed_connectedComponent (x := x)).sigmaCompactSpace
  have hC := Geometry.Metric.riemannianMetricComplete_restrictOpen_connCompOpen g x hg
  let xC : C := ⟨x, mem_connectedComponent⟩
  let yC : C := ⟨y, hyC⟩
  have hne : xC ≠ yC := fun h => hxy (congrArg Subtype.val h)
  obtain ⟨a, hlen, hend⟩ := exists_minimizingArm_of_complete (g.restrictOpen C) hC xC yC hne
  have hdist : ∀ p q : C, metricDistance (g.restrictOpen C) p q = metricDistance g p q := by
    intro p q
    unfold metricDistance
    rw [Geometry.Metric.edistOf_restrictOpen_connCompOpen]
  refine ⟨{ length := a.length
            length_pos := a.length_pos
            point := fun s => (a.point s : M)
            start := by rw [a.start]
            minimizing := fun s hs t ht => by rw [← hdist]; exact a.minimizing s hs t ht },
    ?_, ?_⟩
  · change a.length = _
    rw [hlen, hdist]
  · change ((a.point a.length : C) : M) = y
    rw [hend]

private theorem toReal_bounds_of_ofReal_mul {E : ℝ≥0∞} {c lo hi : ℝ} (hc : 0 < c)
    (hhi : 0 ≤ hi) (h1 : ENNReal.ofReal lo ≤ ENNReal.ofReal c * E)
    (h2 : ENNReal.ofReal c * E ≤ ENNReal.ofReal hi) :
    E ≠ ⊤ ∧ lo ≤ c * E.toReal ∧ c * E.toReal ≤ hi := by
  have hfin : ENNReal.ofReal c * E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
  have e : (ENNReal.ofReal c * E).toReal = c * E.toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  refine ⟨fun hE => ?_, ?_, ?_⟩
  · rw [hE, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hfin
    exact hfin rfl
  · rw [← e]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h1
  · rw [← e]
    exact ENNReal.toReal_le_of_le_ofReal hhi h2

omit [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem SpatialNeck.axial_metricDistance_bounds {g : SmoothRiemannianMetric I3 M} {eps : ℝ}
    {x : M} (nk : SpatialNeck g eps x) (z : Sphere 2) {H : ℝ} (hH : 0 < H)
    (hHeps : 6 * H < eps⁻¹) {a b : ℝ} (ha : |a| ≤ H) (hb : |b| ≤ H) :
    riemannianEDistOf g (nk.map (z, a)) (nk.map (z, b)) ≠ ⊤ ∧
      Real.sqrt (1 - eps) * |a - b| ≤
        Real.sqrt (metricScalarAt g x) * metricDistance g (nk.map (z, a)) (nk.map (z, b)) ∧
      Real.sqrt (metricScalarAt g x) * metricDistance g (nk.map (z, a)) (nk.map (z, b)) ≤
        Real.sqrt (1 + eps) * |a - b| := by
  have heps0 : 0 ≤ eps := nk.eps_pos.le
  have heps1 : eps < 1 := by linarith [nk.eps_small]
  have hR : 0 < 6 * H := by linarith
  have hslab : riemannianClosedBallOf (nk.cylinder.metric 0) ((z, 0) : Cylinder) (6 * H) ⊆
      (univ : Set (Sphere 2)) ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    intro y hy
    have h1 := (nk.cylinder.closedBall_subset_slab ((z, 0) : Cylinder) hR.le hy).2
    have h2 : ((z, 0) : Cylinder).2 = 0 := rfl
    exact ⟨mem_univ _, by constructor <;> linarith [h1.1, h1.2]⟩
  have hequiv : ∀ y ∈ riemannianClosedBallOf (nk.cylinder.metric 0) ((z, 0) : Cylinder) (6 * H),
      ∀ v : TangentSpace IC y,
      (1 - eps) * (nk.cylinder.metric 0).inner y v v ≤
          (DifferentialGeometry.scaleMetric (metricScalarAt g x) nk.Q_pos g).inner (nk.map y)
            (mfderiv IC I3 (nk.map : Cylinder → M) y v)
            (mfderiv IC I3 (nk.map : Cylinder → M) y v) ∧
        (DifferentialGeometry.scaleMetric (metricScalarAt g x) nk.Q_pos g).inner (nk.map y)
            (mfderiv IC I3 (nk.map : Cylinder → M) y v)
            (mfderiv IC I3 (nk.map : Cylinder → M) y v) ≤
          (1 + eps) * (nk.cylinder.metric 0).inner y v v := by
    intro y hy v
    have hyU := hslab hy
    have heq := nk.comparison.pullback_eq 0 y hyU (fun _ => v)
    have hcmp := nk.comparison.equivalence 0 rfl y hyU v
    refine ⟨?_, ?_⟩
    · have h1 := hcmp.1
      rwa [heq] at h1
    · have h2 := hcmp.2
      rwa [heq] at h2
  have hroom : Real.sqrt (1 + eps) * (3 * H) < Real.sqrt (1 - eps) * (6 * H) := by
    have hp := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + eps by linarith)
    have hm := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - eps by linarith)
    have hs : Real.sqrt (1 + eps) < 2 * Real.sqrt (1 - eps) := by
      nlinarith [Real.sqrt_nonneg (1 + eps), Real.sqrt_nonneg (1 - eps), nk.eps_small]
    nlinarith
  have hball : ∀ c : ℝ, |c| ≤ H →
      ((z, c) : Cylinder) ∈
        riemannianClosedBallOf (nk.cylinder.metric 0) ((z, 0) : Cylinder) H := by
    intro c hc
    change riemannianEDistOf (nk.cylinder.metric 0) ((z, 0) : Cylinder) (z, c) ≤ ENNReal.ofReal H
    refine (nk.cylinder.axial_edist_le z 0 c).trans (ENNReal.ofReal_le_ofReal ?_)
    simpa only [zero_sub, abs_neg] using hc
  obtain ⟨hlo, hhi⟩ := crossModel_edist_transfer (nk.cylinder.metric 0)
    (DifferentialGeometry.scaleMetric (metricScalarAt g x) nk.Q_pos g) nk.map ((z, 0) : Cylinder)
    hR heps0 heps1 hH.le (nk.cylinder.isCompact_closedBall _ hR.le) (hslab.trans nk.domain)
    hequiv hroom (z, a) (hball a ha) (z, b) (hball b hb)
  have hcyl : riemannianEDistOf (nk.cylinder.metric 0) ((z, a) : Cylinder) (z, b) =
      ENNReal.ofReal |a - b| :=
    le_antisymm (nk.cylinder.axial_edist_le z a b) (nk.cylinder.height_edist_le (z, a) (z, b))
  rw [hcyl, edistOf_scale, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hlo
  rw [hcyl, edistOf_scale, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hhi
  exact toReal_bounds_of_ofReal_mul (Real.sqrt_pos.mpr nk.Q_pos) (by positivity) hlo hhi

private theorem pi_div_two_le_arccos_neck_cosine {eps : ℝ} (heps0 : 0 ≤ eps)
    (heps : eps ≤ 1 / 3) :
    Real.pi / 2 ≤ Real.arccos ((3 * eps - 1) / (1 + eps)) := by
  refine le_of_not_gt fun hlt => ?_
  have hpos := Real.arccos_lt_pi_div_two.mp hlt
  have hnonpos : (3 * eps - 1) / (1 + eps) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

theorem SpatialNeck.exists_axial_minimizingArms {g : SmoothRiemannianMetric I3 M}
    (hg : RiemannianMetricComplete g) {eps : ℝ} {x : M} (nk : SpatialNeck g eps x)
    {D : ℝ} (hD : 0 < D) (hDeps : 9 * D < eps⁻¹) :
    ∃ (arms : Fin 2 → MinimizingArm g x) (ell : Fin 2 → ℝ),
      (∀ j, ell j ∈ Ioc 0 (arms j).length) ∧
      (∀ j, Real.sqrt (metricScalarAt g x) * ell j ∈ Icc D (2 * D)) ∧
      Real.arccos ((3 * eps - 1) / (1 + eps)) ≤ comparisonAngle (ell 0) (ell 1)
        (metricDistance g ((arms 0).point (ell 0)) ((arms 1).point (ell 1))) := by
  have heps0 : 0 < eps := nk.eps_pos
  have heps1 : eps < 1 / 11 := nk.eps_small
  have hH : 0 < 3 * D / 2 := by positivity
  have hHeps : 6 * (3 * D / 2) < eps⁻¹ := by linarith
  have hsQ : 0 < Real.sqrt (metricScalarAt g x) := Real.sqrt_pos.mpr nk.Q_pos
  have hsm2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - eps by linarith)
  have hsp2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + eps by linarith)
  have hsm0 := Real.sqrt_nonneg (1 - eps)
  have hsp0 := Real.sqrt_nonneg (1 + eps)
  have hsmlo : 2 / 3 ≤ Real.sqrt (1 - eps) := by nlinarith
  have hsphi : Real.sqrt (1 + eps) ≤ 4 / 3 := by nlinarith
  let hgt : Fin 2 → ℝ := ![3 * D / 2, -(3 * D / 2)]
  have habs : ∀ j, |hgt j| = 3 * D / 2 := by
    intro j
    fin_cases j <;> simp [hgt, abs_of_pos hH]
  have habs0 : ∀ j, |0 - hgt j| = 3 * D / 2 := by
    intro j
    rw [zero_sub, abs_neg, habs]
  have hne : ∀ j, hgt j ≠ 0 := by
    intro j h
    have := habs j
    rw [h, abs_zero] at this
    linarith
  have hbd := fun a b (ha : |a| ≤ 3 * D / 2) (hb : |b| ≤ 3 * D / 2) =>
    nk.axial_metricDistance_bounds nk.center hH hHeps ha hb
  have hsrc : ∀ c : ℝ, |c| ≤ 3 * D / 2 → ((nk.center, c) : Cylinder) ∈ nk.map.source := by
    intro c hc
    refine nk.domain ⟨mem_univ _, abs_lt.mp (lt_of_le_of_lt hc ?_)⟩
    linarith
  have hzero : |(0 : ℝ)| ≤ 3 * D / 2 := by rw [abs_zero]; exact hH.le
  have harm : ∀ j, ∃ a : MinimizingArm g x,
      a.length = metricDistance g x (nk.map (nk.center, hgt j)) ∧
        a.point a.length = nk.map (nk.center, hgt j) := by
    intro j
    have hxy : x ≠ nk.map (nk.center, hgt j) := by
      intro h
      have h0 : nk.map (nk.center, 0) = nk.map (nk.center, hgt j) := nk.center_eq.trans h
      have h1 := nk.map.left_inv' (hsrc 0 hzero)
      have h2 := nk.map.left_inv' (hsrc (hgt j) (habs j).le)
      rw [h0] at h1
      have h3 := h1.symm.trans h2
      exact hne j (congrArg Prod.snd h3).symm
    have hfin := (hbd 0 (hgt j) hzero (habs j).le).1
    rw [nk.center_eq] at hfin
    exact exists_minimizingArm_of_edist_ne_top g hg hxy hfin
  choose arms hlen hend using harm
  refine ⟨arms, fun j => (arms j).length, fun j => ⟨(arms j).length_pos, le_rfl⟩, ?_, ?_⟩
  · intro j
    obtain ⟨-, hlo, hhi⟩ := hbd 0 (hgt j) hzero (habs j).le
    rw [nk.center_eq, habs0] at hlo hhi
    change Real.sqrt (metricScalarAt g x) * (arms j).length ∈ Icc D (2 * D)
    rw [hlen j]
    constructor <;> nlinarith
  · change Real.arccos ((3 * eps - 1) / (1 + eps)) ≤ comparisonAngle (arms 0).length
      (arms 1).length (metricDistance g ((arms 0).point (arms 0).length)
        ((arms 1).point (arms 1).length))
    rw [hend 0, hend 1, ← comparisonAngle_scale _ _ _ hsQ]
    obtain ⟨-, hlo0, hhi0⟩ := hbd 0 (hgt 0) hzero (habs 0).le
    obtain ⟨-, hlo1, hhi1⟩ := hbd 0 (hgt 1) hzero (habs 1).le
    obtain ⟨-, hlo2, -⟩ := hbd (hgt 0) (hgt 1) (habs 0).le (habs 1).le
    rw [nk.center_eq, habs0] at hlo0 hhi0 hlo1 hhi1
    rw [← hlen 0] at hlo0 hhi0
    rw [← hlen 1] at hlo1 hhi1
    have h01 : |hgt 0 - hgt 1| = 2 * (3 * D / 2) := by
      simp only [hgt, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [sub_neg_eq_add, abs_of_pos (by positivity)]
      ring
    rw [h01] at hlo2
    set u0 := Real.sqrt (metricScalarAt g x) * (arms 0).length
    set u1 := Real.sqrt (metricScalarAt g x) * (arms 1).length
    set w := Real.sqrt (metricScalarAt g x) *
      metricDistance g (nk.map (nk.center, hgt 0)) (nk.map (nk.center, hgt 1))
    set H := 3 * D / 2
    unfold comparisonAngle comparisonCosine
    apply Real.arccos_le_arccos
    have hu0 : 0 < u0 := by nlinarith
    have hu1 : 0 < u1 := by nlinarith
    have ep : Real.sqrt (1 + eps) * H * (Real.sqrt (1 + eps) * H) = (1 + eps) * H ^ 2 := by
      rw [show Real.sqrt (1 + eps) * H * (Real.sqrt (1 + eps) * H) =
        Real.sqrt (1 + eps) ^ 2 * H ^ 2 by ring, hsp2]
    have em : Real.sqrt (1 - eps) * (2 * H) * (Real.sqrt (1 - eps) * (2 * H)) =
        4 * (1 - eps) * H ^ 2 := by
      rw [show Real.sqrt (1 - eps) * (2 * H) * (Real.sqrt (1 - eps) * (2 * H)) =
        4 * Real.sqrt (1 - eps) ^ 2 * H ^ 2 by ring, hsm2]
    have hu0sq : u0 ^ 2 ≤ (1 + eps) * H ^ 2 := by
      have h := mul_self_le_mul_self hu0.le hhi0
      nlinarith
    have hu1sq : u1 ^ 2 ≤ (1 + eps) * H ^ 2 := by
      have h := mul_self_le_mul_self hu1.le hhi1
      nlinarith
    have hwsq : 4 * (1 - eps) * H ^ 2 ≤ w ^ 2 := by
      have h := mul_self_le_mul_self (by positivity) hlo2
      nlinarith
    have hprod : u0 * u1 ≤ (1 + eps) * H ^ 2 := by
      have h := mul_le_mul hhi0 hhi1 hu1.le (by positivity)
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have hA : (u0 ^ 2 + u1 ^ 2 - w ^ 2) * (1 + eps) ≤
        (2 * (1 + eps) * H ^ 2 - 4 * (1 - eps) * H ^ 2) * (1 + eps) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hB : (3 * eps - 1) * (2 * ((1 + eps) * H ^ 2)) ≤ (3 * eps - 1) * (2 * (u0 * u1)) :=
      mul_le_mul_of_nonpos_left (by linarith) (by linarith)
    calc (u0 ^ 2 + u1 ^ 2 - w ^ 2) * (1 + eps)
        ≤ (2 * (1 + eps) * H ^ 2 - 4 * (1 - eps) * H ^ 2) * (1 + eps) := hA
      _ = (3 * eps - 1) * (2 * ((1 + eps) * H ^ 2)) := by ring
      _ ≤ (3 * eps - 1) * (2 * (u0 * u1)) := hB
      _ = (3 * eps - 1) * (2 * u0 * u1) := by ring

theorem StrongNeck.exists_axial_minimizingArms {J : RealTimeInterval}
    {S : SolutionOn (I := I3) (M := M) J} {eps : ℝ} {x : M} {t : ℝ} (nk : StrongNeck S eps x t)
    (hg : RiemannianMetricComplete (S.base.metric t)) {D : ℝ} (hD : 0 < D)
    (hDeps : 9 * D < eps⁻¹) :
    ∃ (arms : Fin 2 → MinimizingArm (S.base.metric t) x) (ell : Fin 2 → ℝ),
      (∀ j, ell j ∈ Ioc 0 (arms j).length) ∧
      (∀ j, Real.sqrt (S.scalar t x) * ell j ∈ Icc D (2 * D)) ∧
      Real.arccos ((3 * eps - 1) / (1 + eps)) ≤ comparisonAngle (ell 0) (ell 1)
        (metricDistance (S.base.metric t) ((arms 0).point (ell 0)) ((arms 1).point (ell 1))) :=
  nk.toSpatialNeck.exists_axial_minimizingArms hg hD hDeps

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

theorem exists_strongNeck_threshold_of_spatialNeck
    {delta : ℝ} (hdelta : 0 < delta) (hdelta1 : delta < 1 / 11)
    {kappa : ℝ} (hkappa : 0 < kappa) {rho : ℝ} (hrho : 0 < rho) {Phi : ℝ → ℝ}
    (hPhi : Perelman.AdmissiblePinchingFunction Phi) :
    ∃ eps Q₀ theta : ℝ, 0 < eps ∧ 0 < Q₀ ∧ 0 < theta ∧
      ∀ (P : OrientedThreeStage.{u}) (a s : ℝ) (G : P.IncomingSlab a s)
        (x : P.Carrier) (t : ℝ), t < s → Q₀ ≤ G.flow.scalar t x →
        a ≤ t - theta / G.flow.scalar t x →
        Perelman.PhiAlmostNonnegative G.flow (Icc (t - theta / G.flow.scalar t x) t) Phi →
        (∀ (τ : (RealTimeInterval.closedOpen a s G.lt).FlowTime)
          (B : Perelman.FlowMetricBall G.flow τ),
          t - theta / G.flow.scalar t x ≤ τ → (τ : ℝ) ≤ t → B.radius ≤ rho →
            B.IsParabolicallyRmControlled → B.IsKappaNoncollapsed kappa) →
        SpatialNeck (G.flow.base.metric t) eps x →
        Nonempty (StrongNeck G.flow delta x t) := by
  obtain ⟨D, Q₀, theta, hD, hQ₀, htheta, hthr⟩ :=
    exists_strongNeck_threshold_of_minimizing_arms.{u} hdelta hdelta1 Real.pi_div_two_pos
      hkappa hrho hPhi
  refine ⟨(9 * D + 11)⁻¹, Q₀, theta, by positivity, hQ₀, htheta, ?_⟩
  intro P a s G x t hts hQ hwin hpinch hnc nk
  have hDeps : 9 * D < ((9 * D + 11)⁻¹)⁻¹ := by
    rw [inv_inv]
    linarith
  obtain ⟨arms, ell, hell, hlen, hang⟩ :=
    nk.exists_axial_minimizingArms (RiemannianMetricComplete.of_compact _) hD hDeps
  exact hthr P a s G x t hts hQ hwin hpinch hnc arms ell hell hlen
    ((pi_div_two_le_arccos_neck_cosine nk.eps_pos.le (by linarith [nk.eps_small])).trans hang)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NeckRegionAxialArms.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NeckChainAxialArms.lean ======
section


noncomputable section

open Set
open DifferentialGeometry.Geometry.Comparison.Toponogov
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem exists_chain_minimizingArm (g : SmoothRiemannianMetric I3 M)
    (hg : RiemannianMetricComplete g) {x y : M} (hxy : x ≠ y)
    (hfin : riemannianEDistOf g x y ≠ ⊤) :
    ∃ a : MinimizingArm g x, a.length = metricDistance g x y ∧ a.point a.length = y := by
  let C := connectedComponentOpen (I := I3) x
  have hyC : y ∈ (C : Set M) := by
    apply Geometry.Metric.edistOf_ball_subset_connCompOpen g x
      ((riemannianEDistOf g x y).toReal + 1)
    change riemannianEDistOf g x y < ENNReal.ofReal _
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hfin,
      ENNReal.ofReal_one]
    exact ENNReal.lt_add_right hfin one_ne_zero
  let _ : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := I3) x
  let _ : SigmaCompactSpace C := (isClosed_connectedComponent (x := x)).sigmaCompactSpace
  have hC := Geometry.Metric.riemannianMetricComplete_restrictOpen_connCompOpen g x hg
  let xC : C := ⟨x, mem_connectedComponent⟩
  let yC : C := ⟨y, hyC⟩
  have hne : xC ≠ yC := fun h => hxy (congrArg Subtype.val h)
  obtain ⟨a, hlen, hend⟩ := exists_minimizingArm_of_complete (g.restrictOpen C) hC xC yC hne
  have hdist : ∀ p q : C, metricDistance (g.restrictOpen C) p q = metricDistance g p q := by
    intro p q
    unfold metricDistance
    rw [Geometry.Metric.edistOf_restrictOpen_connCompOpen]
  refine ⟨{ length := a.length
            length_pos := a.length_pos
            point := fun s => (a.point s : M)
            start := by rw [a.start]
            minimizing := fun s hs t ht => by rw [← hdist]; exact a.minimizing s hs t ht },
    ?_, ?_⟩
  · change a.length = _
    rw [hlen, hdist]
  · change ((a.point a.length : C) : M) = y
    rw [hend]

omit [SigmaCompactSpace M] [T2Space M] in
private theorem chain_dist_triangle (g : SmoothRiemannianMetric I3 M) {x y z : M}
    (hxy : riemannianEDistOf g x y ≠ ⊤) (hyz : riemannianEDistOf g y z ≠ ⊤) :
    metricDistance g x z ≤ metricDistance g x y + metricDistance g y z :=
  DifferentialGeometry.riemannianEDistOf_toReal_triangle g x y z hxy hyz

omit [SigmaCompactSpace M] [T2Space M] in
private theorem chain_dist_comm (g : SmoothRiemannianMetric I3 M) (x y : M) :
    metricDistance g x y = metricDistance g y x := by
  unfold metricDistance
  rw [DifferentialGeometry.riemannianEDistOf_comm]

omit [SigmaCompactSpace M] [T2Space M] in
private theorem chain_edist_comm_ne_top (g : SmoothRiemannianMetric I3 M) {x y : M}
    (h : riemannianEDistOf g x y ≠ ⊤) : riemannianEDistOf g y x ≠ ⊤ := by
  rwa [DifferentialGeometry.riemannianEDistOf_comm]

omit [SigmaCompactSpace M] [T2Space M] in
private theorem chain_edist_ne_top_trans (g : SmoothRiemannianMetric I3 M) {x y z : M}
    (hxy : riemannianEDistOf g x y ≠ ⊤) (hyz : riemannianEDistOf g y z ≠ ⊤) :
    riemannianEDistOf g x z ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hxy, hyz⟩)
    (DifferentialGeometry.riemannianEDistOf_triangle g x y z)

omit [SigmaCompactSpace M] [T2Space M] in
private theorem chain_dist_self (g : SmoothRiemannianMetric I3 M) (x : M) :
    metricDistance g x x = 0 := by
  unfold metricDistance
  rw [DifferentialGeometry.riemannianEDistOf_self, ENNReal.toReal_zero]

private theorem exists_slice_point_on_minimizer {g : SmoothRiemannianMetric I3 M}
    (hg : RiemannianMetricComplete g) {p y : M} {S : Set M}
    (hfin : riemannianEDistOf g p y ≠ ⊤)
    (hsep : y ∉ connectedComponentIn Sᶜ p) :
    ∃ z ∈ S, riemannianEDistOf g p z ≠ ⊤ ∧ riemannianEDistOf g z y ≠ ⊤ ∧
      metricDistance g p y = metricDistance g p z + metricDistance g z y := by
  by_cases hp : p ∈ S
  · refine ⟨p, hp, ?_, hfin, by rw [chain_dist_self, zero_add]⟩
    rw [DifferentialGeometry.riemannianEDistOf_self]
    exact ENNReal.zero_ne_top
  by_cases hpy : p = y
  · exact absurd (hpy ▸ mem_connectedComponentIn hp) hsep
  obtain ⟨a, hlen, hend⟩ := exists_chain_minimizingArm g hg hpy hfin
  have hmeet : ∃ s ∈ Icc 0 a.length, a.point s ∈ S := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hsub : a.point '' Icc 0 a.length ⊆ Sᶜ := by
      rintro _ ⟨s, hs, rfl⟩
      exact hno s hs
    have hpre : IsPreconnected (a.point '' Icc 0 a.length) :=
      isPreconnected_Icc.image _ a.continuousOn_point
    have h0 : p ∈ a.point '' Icc 0 a.length := ⟨0, ⟨le_rfl, a.length_pos.le⟩, a.start⟩
    have hL : y ∈ a.point '' Icc 0 a.length := ⟨a.length, ⟨a.length_pos.le, le_rfl⟩, hend⟩
    exact hsep (hpre.subset_connectedComponentIn h0 hsub hL)
  obtain ⟨s, hs, hsS⟩ := hmeet
  have h0 : (0 : ℝ) ∈ Icc 0 a.length := ⟨le_rfl, a.length_pos.le⟩
  have hL : a.length ∈ Icc 0 a.length := ⟨a.length_pos.le, le_rfl⟩
  have e1 := a.edistOf_eq h0 hs
  have e2 := a.edistOf_eq hs hL
  rw [a.start] at e1
  rw [hend] at e2
  have d1 := a.minimizing 0 h0 s hs
  have d2 := a.minimizing s hs a.length hL
  rw [a.start] at d1
  rw [hend] at d2
  refine ⟨a.point s, hsS, by rw [e1]; exact ENNReal.ofReal_ne_top,
    by rw [e2]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [d1, d2, ← hlen, zero_sub, abs_neg, abs_of_nonneg hs.1,
    abs_of_nonpos (by linarith [hs.2])]
  ring

theorem metricDistance_ge_of_separating_slices {g : SmoothRiemannianMetric I3 M}
    (hg : RiemannianMetricComplete g) (c : ℕ → M) (slice : ℕ → Set M) (e : ℕ → ℝ)
    {i m : ℕ} (him : i < m) (he : ∀ k, 0 ≤ e k)
    (hmem : ∀ k, i < k → k ≤ m → c k ∈ slice k)
    (hnear : ∀ k, i < k → k ≤ m → ∀ y ∈ slice k,
      riemannianEDistOf g (c k) y ≤ ENNReal.ofReal (e k))
    (hstep : ∀ k, i ≤ k → k < m → riemannianEDistOf g (c k) (c (k + 1)) ≠ ⊤)
    (hsep : ∀ k, i < k → k < m →
      Disjoint (slice (k + 1)) (connectedComponentIn (slice k)ᶜ (c i))) :
    ∑ j ∈ Finset.Ico i m, metricDistance g (c j) (c (j + 1)) -
        2 * ∑ j ∈ Finset.Ico (i + 1) m, e j ≤ metricDistance g (c i) (c m) := by
  have hnear' : ∀ k, i < k → k ≤ m → ∀ y ∈ slice k,
      riemannianEDistOf g (c k) y ≠ ⊤ ∧ metricDistance g (c k) y ≤ e k :=
    fun k h1 h2 y hy =>
    ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hnear k h1 h2 y hy),
      ENNReal.toReal_le_of_le_ofReal (he k) (hnear k h1 h2 y hy)⟩
  have key : ∀ k, i + 1 ≤ k → k ≤ m → ∀ y ∈ slice k,
      riemannianEDistOf g (c i) y ≠ ⊤ ∧
      ∑ j ∈ Finset.Ico i k, metricDistance g (c j) (c (j + 1)) -
        2 * ∑ j ∈ Finset.Ico (i + 1) k, e j - metricDistance g (c k) y ≤
        metricDistance g (c i) y := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro hm y hy
      have h1 := hstep i le_rfl (by omega)
      obtain ⟨h2, -⟩ := hnear' (i + 1) (by omega) hm y hy
      have hiy := chain_edist_ne_top_trans g h1 h2
      refine ⟨hiy, ?_⟩
      have htri := chain_dist_triangle g hiy (chain_edist_comm_ne_top g h2)
      rw [chain_dist_comm g y] at htri
      rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, Finset.Ico_self,
        Finset.sum_empty]
      linarith
    | succ k hk ih =>
      intro hm y hy
      have hk' : i < k := by omega
      obtain ⟨hik, -⟩ := ih (by omega) (c k) (hmem k hk' (by omega))
      have hstepk := hstep k (by omega) (by omega)
      obtain ⟨hy1, hy2⟩ := hnear' (k + 1) (by omega) hm y hy
      have hiy : riemannianEDistOf g (c i) y ≠ ⊤ :=
        chain_edist_ne_top_trans g (chain_edist_ne_top_trans g hik hstepk) hy1
      have hnot : y ∉ connectedComponentIn (slice k)ᶜ (c i) := fun h =>
        Set.disjoint_left.mp (hsep k hk' (by omega)) hy h
      obtain ⟨z, hzS, hiz, hzy, hsplit⟩ := exists_slice_point_on_minimizer hg hiy hnot
      obtain ⟨-, hih⟩ := ih (by omega) z hzS
      obtain ⟨hkz, hkze⟩ := hnear' k hk' (by omega) z hzS
      have t1 := chain_dist_triangle g hkz hzy
      have t2 := chain_dist_triangle g (chain_edist_ne_top_trans g hkz hzy)
        (chain_edist_comm_ne_top g hy1)
      rw [chain_dist_comm g y (c (k + 1))] at t2
      refine ⟨hiy, ?_⟩
      rw [Finset.sum_Ico_succ_top (by omega : i ≤ k),
        Finset.sum_Ico_succ_top (by omega : i + 1 ≤ k)]
      linarith
  obtain ⟨-, h⟩ := key m (by omega) le_rfl (c m) (hmem m him le_rfl)
  rw [chain_dist_self, sub_zero] at h
  exact h


omit [SigmaCompactSpace M] in
theorem SpatialNeck.metricDistance_center_axial_bounds {g : SmoothRiemannianMetric I3 M}
    {eps : ℝ} {x : M} (nk : SpatialNeck g eps x) {L : ℝ} (hL : 0 < L) (hLeps : L < eps⁻¹) :
    riemannianEDistOf g x (nk.map (nk.center, L)) ≠ ⊤ ∧
      Real.sqrt (1 - eps) * L / Real.sqrt (metricScalarAt g x) ≤
        metricDistance g x (nk.map (nk.center, L)) ∧
      metricDistance g x (nk.map (nk.center, L)) ≤
        Real.sqrt (1 + eps) * L / Real.sqrt (metricScalarAt g x) := by
  have hi : 0 < eps⁻¹ := inv_pos.mpr nk.eps_pos
  have h0 : (0 : ℝ) ∈ Ioo (-eps⁻¹) eps⁻¹ := ⟨by linarith, hi⟩
  have hLm : L ∈ Ioo (-eps⁻¹) eps⁻¹ := ⟨by linarith, hLeps⟩
  have hup := nk.edist_same_fiber_le nk.center h0 hLm
  rw [nk.center_eq, zero_sub, abs_neg, abs_of_pos hL] at hup
  have hfin : riemannianEDistOf g x (nk.map (nk.center, L)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  refine ⟨hfin, ?_, ENNReal.toReal_le_of_le_ofReal (by positivity) hup⟩
  have hsQ : 0 < Real.sqrt (metricScalarAt g x) := Real.sqrt_pos.mpr nk.Q_pos
  have hm : 0 < Real.sqrt (1 - eps) := Real.sqrt_pos.mpr (by linarith [nk.eps_small])
  by_contra hlt
  rw [not_le] at hlt
  have hd0 : 0 ≤ metricDistance g x (nk.map (nk.center, L)) := ENNReal.toReal_nonneg
  set d := metricDistance g x (nk.map (nk.center, L)) with hd
  set sQ := Real.sqrt (metricScalarAt g x)
  set sm := Real.sqrt (1 - eps)
  have hdsm : d * sQ < sm * L := by
    have := (lt_div_iff₀ hsQ).mp hlt
    linarith
  set r := (d * sQ / sm + L) / 2 with hr
  have hq : d * sQ / sm < L := by
    rw [div_lt_iff₀ hm]
    linarith
  have hq0 : 0 ≤ d * sQ / sm := by positivity
  have hrL : r < L := by linarith
  have hr0 : 0 < r := by linarith
  have hdr : d < r * sm / sQ := by
    rw [lt_div_iff₀ hsQ]
    have h1 : d * sQ / sm < r := by linarith
    have h2 := (div_lt_iff₀ hm).mp h1
    linarith
  have hmem : nk.map (nk.center, L) ∈ riemannianBallOf g x (r * sm / sQ) := by
    change riemannianEDistOf g x _ < ENNReal.ofReal _
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hdr
  obtain ⟨⟨w, h⟩, ⟨-, hh⟩, heq⟩ := nk.ball_subset_image_slab hr0 (hrL.trans hLeps) hmem
  have hsrc1 : ((w, h) : Cylinder) ∈ nk.map.source :=
    nk.domain ⟨mem_univ _, by constructor <;> linarith [hh.1, hh.2]⟩
  have hsrc2 : ((nk.center, L) : Cylinder) ∈ nk.map.source := nk.domain ⟨mem_univ _, hLm⟩
  have hpair := (nk.map.left_inv' hsrc1).symm.trans
    ((congrArg nk.map.symm heq).trans (nk.map.left_inv' hsrc2))
  have hhL : h = L := congrArg Prod.snd hpair
  linarith [hh.2]

private theorem necklace_angle_cosine {u v w δ : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u ≤ 2 * v) (hvu : v ≤ 2 * u) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hw : (1 - δ) * (u + v) ≤ w) :
    Real.arccos (9 / 2 * δ - 1) ≤ comparisonAngle u v w := by
  unfold comparisonAngle comparisonCosine
  apply Real.arccos_le_arccos
  rw [div_le_iff₀ (by positivity)]
  have hs : 0 ≤ (1 - δ) * (u + v) := mul_nonneg (by linarith) (by linarith)
  have hw2 := mul_self_le_mul_self hs hw
  have hsq : (1 - 2 * δ) * (u + v) ^ 2 ≤ ((1 - δ) * (u + v)) * ((1 - δ) * (u + v)) := by
    nlinarith [sq_nonneg δ, sq_nonneg (u + v)]
  have hprod : 0 ≤ δ * ((2 * u - v) * (2 * v - u)) :=
    mul_nonneg hδ0 (mul_nonneg (by linarith) (by linarith))
  nlinarith

theorem exists_minimizingArms_of_neckNecklace {g : SmoothRiemannianMetric I3 M}
    (hg : RiemannianMetricComplete g) {eps L D : ℝ} (hL : 0 < L) (hLeps : L < eps⁻¹)
    (hLD : 3 * L ≤ D) (c : ℕ → M) (nk : ∀ k, SpatialNeck g eps (c k)) {i₀ m : ℕ}
    (hi₀ : i₀ ≤ m) (hstep : ∀ k < m, c (k + 1) = (nk k).map ((nk k).center, L))
    (hscalar : ∀ k ≤ m, metricScalarAt g (c i₀) ≤ 4 * metricScalarAt g (c k))
    (hsep : ∀ i k, i < k → k < m →
      Disjoint ((nk (k + 1)).map '' (univ ×ˢ ({0} : Set ℝ)))
        (connectedComponentIn ((nk k).map '' (univ ×ˢ ({0} : Set ℝ)))ᶜ (c i)))
    (hlow : D ≤ Real.sqrt (metricScalarAt g (c i₀)) * metricDistance g (c i₀) (c 0))
    (hhigh : D ≤ Real.sqrt (metricScalarAt g (c i₀)) * metricDistance g (c i₀) (c m)) :
    ∃ (arms : Fin 2 → MinimizingArm g (c i₀)) (ell : Fin 2 → ℝ),
      (∀ j, ell j ∈ Ioc 0 (arms j).length) ∧
      (∀ j, Real.sqrt (metricScalarAt g (c i₀)) * ell j ∈ Icc D (2 * D)) ∧
      Real.arccos (9 / 2 * (14 / (Real.sqrt (1 - eps) * L)) - 1) ≤
        comparisonAngle (ell 0) (ell 1)
          (metricDistance g ((arms 0).point (ell 0)) ((arms 1).point (ell 1))) := by
  classical
  have heps0 : 0 < eps := (nk 0).eps_pos
  have heps1 : eps < 1 / 11 := (nk 0).eps_small
  set sQ := Real.sqrt (metricScalarAt g (c i₀)) with hsQdef
  have hsQ : 0 < sQ := Real.sqrt_pos.mpr (nk i₀).Q_pos
  have hsm : 0 < Real.sqrt (1 - eps) := Real.sqrt_pos.mpr (by linarith)
  have hsp : Real.sqrt (1 + eps) ≤ 3 / 2 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + eps by linarith)
    nlinarith [Real.sqrt_nonneg (1 + eps)]
  have hD : 0 < D := by linarith
  set δ := 14 / (Real.sqrt (1 - eps) * L) with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  let ell' : ℕ → ℝ := fun k => metricDistance g (c k) (c (k + 1))
  let e : ℕ → ℝ := fun k => 7 / Real.sqrt (metricScalarAt g (c k))
  have he : ∀ k, 0 ≤ e k := fun k => div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hstepb : ∀ k < m, riemannianEDistOf g (c k) (c (k + 1)) ≠ ⊤ ∧
      Real.sqrt (1 - eps) * L / Real.sqrt (metricScalarAt g (c k)) ≤ ell' k ∧
      ell' k ≤ Real.sqrt (1 + eps) * L / Real.sqrt (metricScalarAt g (c k)) := by
    intro k hk
    simp only [ell']
    rw [hstep k hk]
    exact (nk k).metricDistance_center_axial_bounds hL hLeps
  have hell0 : ∀ k < m, 0 ≤ ell' k := fun k _ => ENNReal.toReal_nonneg
  have heδ : ∀ k < m, 2 * e k ≤ δ * ell' k := by
    intro k hk
    have hQk := Real.sqrt_pos.mpr (nk k).Q_pos
    have h1 : δ * (Real.sqrt (1 - eps) * L / Real.sqrt (metricScalarAt g (c k))) =
        2 * e k := by
      simp only [δ, e]
      field_simp
      ring
    rw [← h1]
    exact mul_le_mul_of_nonneg_left (hstepb k hk).2.1 hδ0
  have hbig : ∀ k < m, sQ * ell' k ≤ D := by
    intro k hk
    have hQk := Real.sqrt_pos.mpr (nk k).Q_pos
    have hle : sQ ≤ 2 * Real.sqrt (metricScalarAt g (c k)) := by
      have h := Real.sqrt_le_sqrt (hscalar k hk.le)
      rwa [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    have h2 := (hstepb k hk).2.2
    have h3 : sQ * ell' k ≤ 2 * Real.sqrt (metricScalarAt g (c k)) *
        (Real.sqrt (1 + eps) * L / Real.sqrt (metricScalarAt g (c k))) :=
      mul_le_mul hle h2 (hell0 k hk) (by linarith)
    have h4 : 2 * Real.sqrt (metricScalarAt g (c k)) *
        (Real.sqrt (1 + eps) * L / Real.sqrt (metricScalarAt g (c k))) =
        2 * Real.sqrt (1 + eps) * L := by
      field_simp
    nlinarith
  have hfin0 : ∀ k ≤ m, riemannianEDistOf g (c 0) (c k) ≠ ⊤ := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [DifferentialGeometry.riemannianEDistOf_self]
      exact ENNReal.zero_ne_top
    | succ k ih =>
      intro hk
      exact chain_edist_ne_top_trans g (ih (by omega)) (hstepb k (by omega)).1
  have hfin : ∀ a b, a ≤ m → b ≤ m → riemannianEDistOf g (c a) (c b) ≠ ⊤ :=
    fun a b ha hb => chain_edist_ne_top_trans g (chain_edist_comm_ne_top g (hfin0 a ha))
      (hfin0 b hb)
  have hup : ∀ a b, a ≤ b → b ≤ m →
      metricDistance g (c a) (c b) ≤ ∑ j ∈ Finset.Ico a b, ell' j := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base =>
      intro _
      rw [chain_dist_self, Finset.Ico_self, Finset.sum_empty]
    | succ b hab ih =>
      intro hb
      rw [Finset.sum_Ico_succ_top hab]
      have ht := chain_dist_triangle g (hfin a b (by omega) (by omega))
        (hstepb b (by omega)).1
      have := ih (by omega)
      linarith
  have hexp : ∃ k, i₀ ≤ k ∧ k ≤ m ∧ D ≤ sQ * metricDistance g (c i₀) (c k) :=
    ⟨m, hi₀, le_rfl, hhigh⟩
  obtain ⟨kp, ⟨hkp1, hkp2, hkp3⟩, hkpmin⟩ :
      ∃ k, (i₀ ≤ k ∧ k ≤ m ∧ D ≤ sQ * metricDistance g (c i₀) (c k)) ∧
        ∀ k' < k, ¬ (i₀ ≤ k' ∧ k' ≤ m ∧ D ≤ sQ * metricDistance g (c i₀) (c k')) :=
    ⟨Nat.find hexp, Nat.find_spec hexp, fun k' hk' => Nat.find_min hexp hk'⟩
  have hkp0 : i₀ < kp := by
    rcases eq_or_lt_of_le hkp1 with h | h
    · rw [← h, chain_dist_self, mul_zero] at hkp3
      linarith
    · exact h
  obtain ⟨q, rfl⟩ : ∃ q, kp = q + 1 := ⟨kp - 1, by omega⟩
  have hq : sQ * metricDistance g (c i₀) (c q) < D := by
    have h := hkpmin q (by omega)
    simp only [not_and, not_le] at h
    exact h (by omega) (by omega)
  have hkpup : sQ * metricDistance g (c i₀) (c (q + 1)) ≤ 2 * D := by
    have ht := chain_dist_triangle g (hfin i₀ q hi₀ (by omega)) (hstepb q (by omega)).1
    have := hbig q (by omega)
    nlinarith
  have hexm : ∃ j, j ≤ i₀ ∧ D ≤ sQ * metricDistance g (c i₀) (c (i₀ - j)) :=
    ⟨i₀, le_rfl, by rw [Nat.sub_self]; exact hlow⟩
  obtain ⟨jm, ⟨hjm1, hjm2⟩, hjmmin⟩ :
      ∃ j, (j ≤ i₀ ∧ D ≤ sQ * metricDistance g (c i₀) (c (i₀ - j))) ∧
        ∀ j' < j, ¬ (j' ≤ i₀ ∧ D ≤ sQ * metricDistance g (c i₀) (c (i₀ - j'))) :=
    ⟨Nat.find hexm, Nat.find_spec hexm, fun j' hj' => Nat.find_min hexm hj'⟩
  have hjm0 : jm ≠ 0 := by
    rintro rfl
    rw [Nat.sub_zero, chain_dist_self, mul_zero] at hjm2
    linarith
  obtain ⟨q', rfl⟩ : ∃ q', jm = q' + 1 := ⟨jm - 1, by omega⟩
  set km := i₀ - (q' + 1) with hkm
  have hkm1 : i₀ - q' = km + 1 := by omega
  have hq' : sQ * metricDistance g (c i₀) (c (km + 1)) < D := by
    have h := hjmmin q' (by omega)
    simp only [not_and, not_le] at h
    rw [← hkm1]
    exact h (by omega)
  have hkmup : sQ * metricDistance g (c i₀) (c km) ≤ 2 * D := by
    have ht := chain_dist_triangle g (hfin i₀ (km + 1) hi₀ (by omega))
      (chain_edist_comm_ne_top g (hstepb km (by omega)).1)
    rw [chain_dist_comm g (c (km + 1))] at ht
    have := hbig km (by omega)
    nlinarith
  have hne_p : c i₀ ≠ c (q + 1) := by
    intro h
    rw [← h, chain_dist_self, mul_zero] at hkp3
    linarith
  have hne_m : c i₀ ≠ c km := by
    intro h
    rw [← h, chain_dist_self, mul_zero] at hjm2
    linarith
  obtain ⟨ap, hlenp, hendp⟩ :=
    exists_chain_minimizingArm g hg hne_p (hfin i₀ (q + 1) hi₀ hkp2)
  obtain ⟨am, hlenm, hendm⟩ :=
    exists_chain_minimizingArm g hg hne_m (hfin i₀ km hi₀ (by omega))
  have hlow' := metricDistance_ge_of_separating_slices hg c
    (fun k => (nk k).map '' (univ ×ˢ ({0} : Set ℝ))) e (i := km) (m := q + 1)
    (by omega) he
    (fun k _ _ => ⟨((nk k).center, 0), ⟨mem_univ _, mem_singleton 0⟩, (nk k).center_eq⟩)
    (fun k _ _ y hy => (nk k).central_sphere_subset_closedBall hy)
    (fun k _ hk => (hstepb k (by omega)).1)
    (fun k hk1 hk2 => hsep km k hk1 (by omega))
  have hsube : 2 * ∑ j ∈ Finset.Ico (km + 1) (q + 1), e j ≤
      δ * ∑ j ∈ Finset.Ico km (q + 1), ell' j := by
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ j ∈ Finset.Ico (km + 1) (q + 1), 2 * e j
        ≤ ∑ j ∈ Finset.Ico km (q + 1), 2 * e j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega))
            (fun j _ _ => by linarith [he j])
      _ ≤ ∑ j ∈ Finset.Ico km (q + 1), δ * ell' j :=
          Finset.sum_le_sum fun j hj => heδ j (by
            have := (Finset.mem_Ico.mp hj).2
            omega)
  have hsplit := Finset.sum_Ico_consecutive ell' (show km ≤ i₀ by omega)
    (show i₀ ≤ q + 1 by omega)
  have hupm := hup km i₀ (by omega) hi₀
  have hupp := hup i₀ (q + 1) (by omega) hkp2
  rw [chain_dist_comm g (c km)] at hupm
  set u := metricDistance g (c i₀) (c (q + 1)) with hu
  set v := metricDistance g (c i₀) (c km) with hv
  set w := metricDistance g (c km) (c (q + 1)) with hw
  have hT : (1 - δ) * ∑ j ∈ Finset.Ico km (q + 1), ell' j ≤ w := by linarith
  have hupos : 0 < u := by
    by_contra h
    have : u = 0 := le_antisymm (not_lt.mp h) ENNReal.toReal_nonneg
    rw [this, mul_zero] at hkp3
    linarith
  have hvpos : 0 < v := by
    by_contra h
    have : v = 0 := le_antisymm (not_lt.mp h) ENNReal.toReal_nonneg
    rw [this, mul_zero] at hjm2
    linarith
  refine ⟨![ap, am], ![ap.length, am.length], ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨ap.length_pos, le_rfl⟩
    · exact ⟨am.length_pos, le_rfl⟩
  · intro j
    fin_cases j
    · change sQ * ap.length ∈ Icc D (2 * D)
      rw [hlenp]
      exact ⟨hkp3, hkpup⟩
    · change sQ * am.length ∈ Icc D (2 * D)
      rw [hlenm]
      exact ⟨hjm2, hkmup⟩
  · change Real.arccos (9 / 2 * δ - 1) ≤ comparisonAngle ap.length am.length
      (metricDistance g (ap.point ap.length) (am.point am.length))
    rw [hendp, hendm, hlenp, hlenm, chain_dist_comm g (c (q + 1))]
    rcases le_or_gt δ 1 with hδ1 | hδ1
    · have hum : u ≤ 2 * v := by
        have : sQ * u ≤ sQ * (2 * v) := by nlinarith
        exact le_of_mul_le_mul_left this hsQ
      have hvm : v ≤ 2 * u := by
        have : sQ * v ≤ sQ * (2 * u) := by nlinarith
        exact le_of_mul_le_mul_left this hsQ
      refine necklace_angle_cosine hupos hvpos hum hvm hδ0 hδ1 ?_
      have h1 : (1 - δ) * (u + v) ≤ (1 - δ) * ∑ j ∈ Finset.Ico km (q + 1), ell' j :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    · rw [Real.arccos_eq_zero.mpr (by linarith)]
      exact Real.arccos_nonneg _

theorem exists_minimizingArms_of_strongNeckNecklace {J : RealTimeInterval}
    {S : SolutionOn (I := I3) (M := M) J} {eps L D t : ℝ}
    (hg : RiemannianMetricComplete (S.base.metric t)) (hL : 0 < L) (hLeps : L < eps⁻¹)
    (hLD : 3 * L ≤ D) (c : ℕ → M) (nk : ∀ k, StrongNeck S eps (c k) t) {i₀ m : ℕ}
    (hi₀ : i₀ ≤ m) (hstep : ∀ k < m, c (k + 1) = (nk k).map ((nk k).center, L))
    (hscalar : ∀ k ≤ m, S.scalar t (c i₀) ≤ 4 * S.scalar t (c k))
    (hsep : ∀ i k, i < k → k < m →
      Disjoint ((nk (k + 1)).map '' (univ ×ˢ ({0} : Set ℝ)))
        (connectedComponentIn ((nk k).map '' (univ ×ˢ ({0} : Set ℝ)))ᶜ (c i)))
    (hlow : D ≤ Real.sqrt (S.scalar t (c i₀)) *
      metricDistance (S.base.metric t) (c i₀) (c 0))
    (hhigh : D ≤ Real.sqrt (S.scalar t (c i₀)) *
      metricDistance (S.base.metric t) (c i₀) (c m)) :
    ∃ (arms : Fin 2 → MinimizingArm (S.base.metric t) (c i₀)) (ell : Fin 2 → ℝ),
      (∀ j, ell j ∈ Ioc 0 (arms j).length) ∧
      (∀ j, Real.sqrt (S.scalar t (c i₀)) * ell j ∈ Icc D (2 * D)) ∧
      Real.arccos (9 / 2 * (14 / (Real.sqrt (1 - eps) * L)) - 1) ≤
        comparisonAngle (ell 0) (ell 1)
          (metricDistance (S.base.metric t) ((arms 0).point (ell 0)) ((arms 1).point (ell 1))) :=
  exists_minimizingArms_of_neckNecklace hg hL hLeps hLD c (fun k => (nk k).toSpatialNeck) hi₀
    hstep hscalar hsep hlow hhigh

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

private theorem pi_div_two_le_arccos_of_nonpos {z : ℝ} (hz : z ≤ 0) :
    Real.pi / 2 ≤ Real.arccos z := by
  refine le_of_not_gt fun hlt => ?_
  have hpos := Real.arccos_lt_pi_div_two.mp hlt
  linarith

theorem exists_strongNeck_threshold_of_neckNecklace
    {delta : ℝ} (hdelta : 0 < delta) (hdelta1 : delta < 1 / 11)
    {kappa : ℝ} (hkappa : 0 < kappa) {rho : ℝ} (hrho : 0 < rho) {Phi : ℝ → ℝ}
    (hPhi : Perelman.AdmissiblePinchingFunction Phi) :
    ∃ D Q₀ theta : ℝ, 0 < D ∧ 0 < Q₀ ∧ 0 < theta ∧
      ∀ (P : OrientedThreeStage.{u}) (a s : ℝ) (G : P.IncomingSlab a s) (t : ℝ)
        (c : ℕ → P.Carrier) (nk : ∀ k, SpatialNeck (G.flow.base.metric t) (3000)⁻¹ (c k))
        (i₀ m : ℕ), i₀ ≤ m →
        (∀ k < m, c (k + 1) = (nk k).map ((nk k).center, 100)) →
        (∀ k ≤ m, G.flow.scalar t (c i₀) ≤ 4 * G.flow.scalar t (c k)) →
        (∀ i k, i < k → k < m →
          Disjoint ((nk (k + 1)).map '' (Set.univ ×ˢ ({0} : Set ℝ)))
            (connectedComponentIn ((nk k).map '' (Set.univ ×ˢ ({0} : Set ℝ)))ᶜ (c i))) →
        D ≤ Real.sqrt (G.flow.scalar t (c i₀)) *
          metricDistance (G.flow.base.metric t) (c i₀) (c 0) →
        D ≤ Real.sqrt (G.flow.scalar t (c i₀)) *
          metricDistance (G.flow.base.metric t) (c i₀) (c m) →
        t < s → Q₀ ≤ G.flow.scalar t (c i₀) →
        a ≤ t - theta / G.flow.scalar t (c i₀) →
        Perelman.PhiAlmostNonnegative G.flow
          (Set.Icc (t - theta / G.flow.scalar t (c i₀)) t) Phi →
        (∀ (τ : (RealTimeInterval.closedOpen a s G.lt).FlowTime)
          (B : Perelman.FlowMetricBall G.flow τ),
          t - theta / G.flow.scalar t (c i₀) ≤ τ → (τ : ℝ) ≤ t → B.radius ≤ rho →
            B.IsParabolicallyRmControlled → B.IsKappaNoncollapsed kappa) →
        Nonempty (StrongNeck G.flow delta (c i₀) t) := by
  obtain ⟨D, Q₀, theta, hD, hQ₀, htheta, hthr⟩ :=
    exists_strongNeck_threshold_of_minimizing_arms.{u} hdelta hdelta1 Real.pi_div_two_pos
      hkappa hrho hPhi
  refine ⟨D, Q₀, theta, hD, hQ₀, htheta, ?_⟩
  intro P a s G t c nk i₀ m hi₀ hstep hscalar hsep hlow hhigh hts hQ hwin hpinch hnc
  have hcomplete := RiemannianMetricComplete.of_compact (G.flow.base.metric t)
  rcases lt_or_ge (9 * D) ((3000 : ℝ)⁻¹)⁻¹ with hsmall | hlarge
  · obtain ⟨arms, ell, hell, hlen, hang⟩ :=
      (nk i₀).exists_axial_minimizingArms hcomplete hD hsmall
    refine hthr P a s G (c i₀) t hts hQ hwin hpinch hnc arms ell hell hlen
      ((pi_div_two_le_arccos_of_nonpos ?_).trans hang)
    apply div_nonpos_of_nonpos_of_nonneg <;> norm_num
  · have hLD : 3 * (100 : ℝ) ≤ D := by
      rw [inv_inv] at hlarge
      linarith
    obtain ⟨arms, ell, hell, hlen, hang⟩ :=
      exists_minimizingArms_of_neckNecklace hcomplete (by norm_num : (0 : ℝ) < 100)
        (by norm_num : (100 : ℝ) < ((3000 : ℝ)⁻¹)⁻¹) hLD c nk hi₀ hstep hscalar hsep hlow
        hhigh
    refine hthr P a s G (c i₀) t hts hQ hwin hpinch hnc arms ell hell hlen
      ((pi_div_two_le_arccos_of_nonpos ?_).trans hang)
    have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - (3000 : ℝ)⁻¹ by norm_num)
    have hs0 := Real.sqrt_nonneg (1 - (3000 : ℝ)⁻¹)
    have hs : (63 : ℝ) / 100 ≤ Real.sqrt (1 - (3000 : ℝ)⁻¹) := by nlinarith
    have hpos : 0 < Real.sqrt (1 - (3000 : ℝ)⁻¹) * 100 := by positivity
    have hle : 14 / (Real.sqrt (1 - (3000 : ℝ)⁻¹) * 100) ≤ 2 / 9 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]
      nlinarith
    linarith

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NeckChainAxialArms.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HornCentralSphereSeparation.lean ======
section


set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Comparison.Toponogov
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Riemannian

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
private theorem isClosed_riemannianClosedBallOf (g : SmoothRiemannianMetric I3 M) (x : M)
    (r : ℝ) : IsClosed (riemannianClosedBallOf g x r) := by
  have hdist : Continuous (fun z => riemannianEDistOf g x z) := continuous_riemannianEDist g x
  exact isClosed_le hdist continuous_const

private theorem ofReal_le_of_le_add {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ENNReal.ofReal a ≤ ENNReal.ofReal b + ENNReal.ofReal c) : a ≤ b + c := by
  rw [← ENNReal.ofReal_add hb hc] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hb hc)).mp h

private theorem exists_minimizingArm_of_isCompact_closedBall (g : SmoothRiemannianMetric I3 M)
    {x y : M} {ell r : ℝ} (hell : 0 < ell) (hy : ENNReal.ofReal ell ≤ riemannianEDistOf g x y)
    (hy' : riemannianEDistOf g x y < ENNReal.ofReal r)
    (hK : IsCompact (riemannianClosedBallOf g x r)) :
    ∃ a : MinimizingArm g x, ell ≤ a.length ∧ a.point a.length = y ∧
      riemannianEDistOf g x y = ENNReal.ofReal a.length ∧
      ∀ s ∈ Icc 0 a.length, riemannianEDistOf g x (a.point s) = ENNReal.ofReal s := by
  obtain ⟨γ, h0, h1, _, hmin⟩ :=
    exists_distance_parametrized_minimizer_of_isCompact_riemannianClosedBall g x y hy' hK
  have hfin : riemannianEDistOf g x y ≠ ⊤ := ne_top_of_lt hy'
  set L := (riemannianEDistOf g x y).toReal with hL
  have hellL : ell ≤ L := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hy
  have hLpos : 0 < L := hell.trans_le hellL
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hLpos.le⟩
  refine ⟨{ length := L
            length_pos := hLpos
            point := γ
            start := h0
            minimizing := fun s hs t ht => by
              unfold metricDistance
              rw [hmin s hs t ht, ENNReal.toReal_ofReal (abs_nonneg _)] },
    hellL, h1, (ENNReal.ofReal_toReal hfin).symm, ?_⟩
  intro s hs
  have h := hmin 0 h0L s hs
  rw [h0, zero_sub, abs_neg, abs_of_nonneg hs.1] at h
  exact h

private theorem exists_arm_point_mem_side {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {x : M}
    (nk : SpatialNeck g eps x) {D r : ℝ} (hD : 7 < D)
    (hK : IsCompact (riemannianClosedBallOf g x r)) {W W' : Set M} (hW : IsOpen W)
    (hW' : IsOpen W') (hWW' : Disjoint W W')
    (hcover : riemannianBallOf g x r \ nk.map '' (univ ×ˢ ({0} : Set ℝ)) ⊆ W ∪ W')
    {y : M} (hyW : y ∈ W)
    (hy : ENNReal.ofReal (D / Real.sqrt (metricScalarAt g x)) ≤ riemannianEDistOf g x y)
    (hy' : riemannianEDistOf g x y < ENNReal.ofReal r) :
    ∃ a : MinimizingArm g x, D / Real.sqrt (metricScalarAt g x) ≤ a.length ∧
      a.point (D / Real.sqrt (metricScalarAt g x)) ∈ W ∧
      riemannianEDistOf g x (a.point (D / Real.sqrt (metricScalarAt g x))) =
        ENNReal.ofReal (D / Real.sqrt (metricScalarAt g x)) := by
  set sQ := Real.sqrt (metricScalarAt g x) with hsQdef
  have hsQ : 0 < sQ := Real.sqrt_pos.mpr nk.Q_pos
  set ell := D / sQ with hell
  have hellpos : 0 < ell := div_pos (by linarith) hsQ
  obtain ⟨a, hla, hend, hlen, hdist⟩ :=
    exists_minimizingArm_of_isCompact_closedBall g hellpos hy hy' hK
  have hsub : a.point '' Icc ell a.length ⊆ W ∪ W' := by
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : s ∈ Icc (0 : ℝ) a.length := ⟨hellpos.le.trans hs.1, hs.2⟩
    have hds := hdist s hs0
    refine hcover ⟨?_, ?_⟩
    · change riemannianEDistOf g x (a.point s) < ENNReal.ofReal r
      rw [hds]
      exact (ENNReal.ofReal_le_ofReal hs.2).trans_lt (hlen ▸ hy')
    · intro hS
      have hb := nk.central_sphere_subset_closedBall hS
      change riemannianEDistOf g x (a.point s) ≤ ENNReal.ofReal (7 / sQ) at hb
      rw [hds] at hb
      have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
      have h7 : 7 / sQ < ell := div_lt_div_of_pos_right hD hsQ
      linarith [hs.1]
  have hpre : IsPreconnected (a.point '' Icc ell a.length) :=
    isPreconnected_Icc.image _ (a.continuousOn_point.mono (Icc_subset_Icc_left hellpos.le))
  have hyT : y ∈ a.point '' Icc ell a.length := ⟨a.length, ⟨hla, le_rfl⟩, hend⟩
  have hpT : a.point ell ∈ a.point '' Icc ell a.length := ⟨ell, ⟨le_rfl, hla⟩, rfl⟩
  rcases hpre.subset_or_subset hW hW' hWW' hsub with hT | hT
  · exact ⟨a, hla, hT hpT, hdist ell ⟨hellpos.le, hla⟩⟩
  · exact absurd (hT hyT) (disjoint_left.mp hWW' hyW)

theorem SpatialNeck.exists_minimizingArms_of_locally_separating_centralSphere
    {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {x : M} (nk : SpatialNeck g eps x)
    {D r : ℝ} (hD : 28 ≤ D) (hr : 3 * (D / Real.sqrt (metricScalarAt g x)) < r)
    (hK : IsCompact (riemannianClosedBallOf g x r)) {U V : Set M} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V)
    (hcover : riemannianBallOf g x r \ nk.map '' (univ ×ˢ ({0} : Set ℝ)) ⊆ U ∪ V)
    {y z : M} (hyU : y ∈ U) (hzV : z ∈ V)
    (hy : ENNReal.ofReal (D / Real.sqrt (metricScalarAt g x)) ≤ riemannianEDistOf g x y)
    (hy' : riemannianEDistOf g x y < ENNReal.ofReal r)
    (hz : ENNReal.ofReal (D / Real.sqrt (metricScalarAt g x)) ≤ riemannianEDistOf g x z)
    (hz' : riemannianEDistOf g x z < ENNReal.ofReal r) :
    ∃ (arms : Fin 2 → MinimizingArm g x) (ell : Fin 2 → ℝ),
      (∀ j, ell j ∈ Ioc 0 (arms j).length) ∧
      (∀ j, Real.sqrt (metricScalarAt g x) * ell j ∈ Icc D (2 * D)) ∧
      Real.pi / 2 ≤ comparisonAngle (ell 0) (ell 1)
        (metricDistance g ((arms 0).point (ell 0)) ((arms 1).point (ell 1))) := by
  set S := nk.map '' (univ ×ˢ ({0} : Set ℝ)) with hSdef
  set sQ := Real.sqrt (metricScalarAt g x) with hsQdef
  have hsQ : 0 < sQ := Real.sqrt_pos.mpr nk.Q_pos
  set ell := D / sQ with hell
  have hellpos : 0 < ell := div_pos (by linarith) hsQ
  obtain ⟨a, ha, hpU, hpx⟩ :=
    exists_arm_point_mem_side nk (by linarith) hK hU hV hUV hcover hyU hy hy'
  obtain ⟨b, hb, hqV, hqx⟩ :=
    exists_arm_point_mem_side nk (by linarith) hK hV hU hUV.symm
      (by rw [union_comm]; exact hcover) hzV hz hz'
  set p := a.point ell with hp
  set q := b.point ell with hq
  have hpq : riemannianEDistOf g p q ≤ ENNReal.ofReal (2 * ell) := by
    calc riemannianEDistOf g p q ≤ riemannianEDistOf g p x + riemannianEDistOf g x q :=
          riemannianEDistOf_triangle g p x q
      _ = ENNReal.ofReal ell + ENNReal.ofReal ell := by
          rw [riemannianEDistOf_comm g p x, hpx, hqx]
      _ = ENNReal.ofReal (2 * ell) := by
          rw [← ENNReal.ofReal_add hellpos.le hellpos.le]
          ring_nf
  have hrl : 0 < r - ell := by linarith
  have hKp : IsCompact (riemannianClosedBallOf g p (r - ell)) := by
    refine hK.of_isClosed_subset (isClosed_riemannianClosedBallOf g p _) ?_
    intro w hw
    change riemannianEDistOf g p w ≤ ENNReal.ofReal (r - ell) at hw
    change riemannianEDistOf g x w ≤ ENNReal.ofReal r
    calc riemannianEDistOf g x w ≤ riemannianEDistOf g x p + riemannianEDistOf g p w :=
          riemannianEDistOf_triangle g x p w
      _ ≤ ENNReal.ofReal ell + ENNReal.ofReal (r - ell) := by rw [hpx]; gcongr
      _ = ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_add hellpos.le hrl.le]
          ring_nf
  have hpq' : riemannianEDistOf g p q < ENNReal.ofReal (r - ell) :=
    hpq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hrl).mpr (by linarith))
  obtain ⟨γ, hγ0, hγ1, hγs, hγmin⟩ :=
    exists_distance_parametrized_minimizer_of_isCompact_riemannianClosedBall g p q hpq' hKp
  have hfin : riemannianEDistOf g p q ≠ ⊤ := ne_top_of_lt hpq'
  set L := (riemannianEDistOf g p q).toReal with hLdef
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hL2 : L ≤ 2 * ell := ENNReal.toReal_le_of_le_ofReal (by positivity) hpq
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL0⟩
  have hLL : L ∈ Icc 0 L := ⟨hL0, le_rfl⟩
  have hcross : ∃ s ∈ Icc 0 L, γ s ∈ S := by
    by_contra hno
    have hnone : ∀ s ∈ Icc 0 L, γ s ∉ S := fun s hs h => hno ⟨s, hs, h⟩
    have hsub : γ '' Icc 0 L ⊆ U ∪ V := by
      rintro _ ⟨s, hs, rfl⟩
      refine hcover ⟨?_, hnone s hs⟩
      change riemannianEDistOf g x (γ s) < ENNReal.ofReal r
      have hps := hγmin 0 h0L s hs
      rw [hγ0, zero_sub, abs_neg, abs_of_nonneg hs.1] at hps
      calc riemannianEDistOf g x (γ s) ≤ riemannianEDistOf g x p + riemannianEDistOf g p (γ s) :=
            riemannianEDistOf_triangle g x p (γ s)
        _ = ENNReal.ofReal (ell + s) := by
            rw [hpx, hps, ENNReal.ofReal_add hellpos.le hs.1]
        _ < ENNReal.ofReal r :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith [hs.2])
    have hpre : IsPreconnected (γ '' Icc 0 L) := isPreconnected_Icc.image _ hγs.continuousOn
    rcases hpre.subset_or_subset hU hV hUV hsub with hT | hT
    · exact disjoint_left.mp hUV (hT ⟨L, hLL, hγ1⟩) hqV
    · exact disjoint_left.mp hUV hpU (hT ⟨0, h0L, hγ0⟩)
  obtain ⟨s, hs, hsS⟩ := hcross
  have hwx : riemannianEDistOf g x (γ s) ≤ ENNReal.ofReal (7 / sQ) :=
    nk.central_sphere_subset_closedBall hsS
  have hws : riemannianEDistOf g (γ s) p = ENNReal.ofReal s := by
    have h := hγmin s hs 0 h0L
    rw [hγ0, sub_zero, abs_of_nonneg hs.1] at h
    exact h
  have hwq : riemannianEDistOf g (γ s) q = ENNReal.ofReal (L - s) := by
    have h := hγmin s hs L hLL
    rw [hγ1, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])] at h
    exact h
  have h7 : (0 : ℝ) ≤ 7 / sQ := by positivity
  have hle1 : ell ≤ 7 / sQ + s := by
    apply ofReal_le_of_le_add h7 hs.1
    calc ENNReal.ofReal ell = riemannianEDistOf g x p := hpx.symm
      _ ≤ riemannianEDistOf g x (γ s) + riemannianEDistOf g (γ s) p :=
          riemannianEDistOf_triangle g x (γ s) p
      _ ≤ ENNReal.ofReal (7 / sQ) + ENNReal.ofReal s := by rw [hws]; gcongr
  have hle2 : ell ≤ 7 / sQ + (L - s) := by
    apply ofReal_le_of_le_add h7 (by linarith [hs.2])
    calc ENNReal.ofReal ell = riemannianEDistOf g x q := hqx.symm
      _ ≤ riemannianEDistOf g x (γ s) + riemannianEDistOf g (γ s) q :=
          riemannianEDistOf_triangle g x (γ s) q
      _ ≤ ENNReal.ofReal (7 / sQ) + ENNReal.ofReal (L - s) := by rw [hwq]; gcongr
  have h14 : 2 * (7 / sQ) ≤ ell / 2 := by
    rw [hell, div_div, mul_div_assoc', div_le_div_iff₀ hsQ (by positivity)]
    nlinarith
  have hdpq : metricDistance g p q = L := rfl
  have hw : 3 / 2 * ell ≤ metricDistance g p q := by rw [hdpq]; linarith
  refine ⟨![a, b], fun _ => ell, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨hellpos, ha⟩
    · exact ⟨hellpos, hb⟩
  · intro j
    have hmul : sQ * ell = D := by
      rw [hell]
      field_simp
    change sQ * ell ∈ Icc D (2 * D)
    rw [hmul]
    exact ⟨le_rfl, by linarith⟩
  · change Real.pi / 2 ≤ comparisonAngle ell ell (metricDistance g p q)
    refine le_of_not_gt fun hlt => ?_
    have hpos := Real.arccos_lt_pi_div_two.mp hlt
    have hnum : ell ^ 2 + ell ^ 2 - metricDistance g p q ^ 2 ≤ 0 := by
      have h1 : 0 ≤ 3 / 2 * ell := by positivity
      have h2 := mul_self_le_mul_self h1 hw
      nlinarith
    have hden : 0 ≤ 2 * ell * ell := by positivity
    have hnp := div_nonpos_of_nonpos_of_nonneg hnum hden
    linarith

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

theorem exists_strongNeck_threshold_of_locally_separating_centralSphere
    {delta : ℝ} (hdelta : 0 < delta) (hdelta1 : delta < 1 / 11)
    {kappa : ℝ} (hkappa : 0 < kappa) {rho : ℝ} (hrho : 0 < rho) {Phi : ℝ → ℝ}
    (hPhi : Perelman.AdmissiblePinchingFunction Phi) :
    ∃ D Q₀ theta : ℝ, 0 < D ∧ 0 < Q₀ ∧ 0 < theta ∧
      ∀ (P : OrientedThreeStage.{u}) (a s : ℝ) (G : P.IncomingSlab a s)
        (x : P.Carrier) (t : ℝ), t < s → Q₀ ≤ G.flow.scalar t x →
        a ≤ t - theta / G.flow.scalar t x →
        Perelman.PhiAlmostNonnegative G.flow (Icc (t - theta / G.flow.scalar t x) t) Phi →
        (∀ (τ : (RealTimeInterval.closedOpen a s G.lt).FlowTime)
          (B : Perelman.FlowMetricBall G.flow τ),
          t - theta / G.flow.scalar t x ≤ τ → (τ : ℝ) ≤ t → B.radius ≤ rho →
            B.IsParabolicallyRmControlled → B.IsKappaNoncollapsed kappa) →
        ∀ {eps : ℝ} (nk : SpatialNeck (G.flow.base.metric t) eps x), eps ≤ 1 / 252 →
        ∀ U V : Set P.Carrier, IsOpen U → IsOpen V → Disjoint U V →
          riemannianBallOf (G.flow.base.metric t) x (4 * D / Real.sqrt (G.flow.scalar t x)) \
            nk.map '' (univ ×ˢ ({0} : Set ℝ)) ⊆ U ∪ V →
        ∀ y z : P.Carrier, y ∈ U → z ∈ V →
          ENNReal.ofReal (D / Real.sqrt (G.flow.scalar t x)) ≤
            riemannianEDistOf (G.flow.base.metric t) x y →
          riemannianEDistOf (G.flow.base.metric t) x y <
            ENNReal.ofReal (4 * D / Real.sqrt (G.flow.scalar t x)) →
          ENNReal.ofReal (D / Real.sqrt (G.flow.scalar t x)) ≤
            riemannianEDistOf (G.flow.base.metric t) x z →
          riemannianEDistOf (G.flow.base.metric t) x z <
            ENNReal.ofReal (4 * D / Real.sqrt (G.flow.scalar t x)) →
          Nonempty (StrongNeck G.flow delta x t) := by
  obtain ⟨D, Q₀, theta, hD, hQ₀, htheta, hthr⟩ :=
    exists_strongNeck_threshold_of_minimizing_arms.{u} hdelta hdelta1 Real.pi_div_two_pos
      hkappa hrho hPhi
  refine ⟨D, Q₀, theta, hD, hQ₀, htheta, ?_⟩
  intro P a s G x t hts hQ hwin hpinch hnc eps nk heps U V hU hV hUV hcover y z hyU hzV
    hy hy' hz hz'
  have heps0 := nk.eps_pos
  have hg : RiemannianMetricComplete (G.flow.base.metric t) := RiemannianMetricComplete.of_compact _
  rcases lt_or_ge (9 * D) eps⁻¹ with hsmall | hlarge
  · obtain ⟨arms, ell, hell, hlen, hang⟩ := nk.exists_axial_minimizingArms hg hD hsmall
    refine hthr P a s G x t hts hQ hwin hpinch hnc arms ell hell hlen (le_trans ?_ hang)
    refine le_of_not_gt fun hlt => ?_
    have hpos := Real.arccos_lt_pi_div_two.mp hlt
    have hnp : (3 * eps - 1) / (1 + eps) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  · have hinv : (252 : ℝ) ≤ eps⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) heps0, ← one_div]
      exact heps
    have hsQ : 0 < Real.sqrt (G.flow.scalar t x) := Real.sqrt_pos.mpr nk.Q_pos
    have hr : 3 * (D / Real.sqrt (G.flow.scalar t x)) < 4 * D / Real.sqrt (G.flow.scalar t x) := by
      rw [mul_div_assoc']
      exact div_lt_div_of_pos_right (by linarith) hsQ
    have hK : IsCompact (riemannianClosedBallOf (G.flow.base.metric t) x
        (4 * D / Real.sqrt (G.flow.scalar t x))) :=
      (isClosed_le (continuous_riemannianEDist (G.flow.base.metric t) x)
        continuous_const).isCompact
    obtain ⟨arms, ell, hell, hlen, hang⟩ :=
      nk.exists_minimizingArms_of_locally_separating_centralSphere (by linarith) hr hK hU hV hUV
        hcover hyU hzV hy hy' hz hz'
    exact hthr P a s G x t hts hQ hwin hpinch hnc arms ell hell hlen hang

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TerminalCorePresentation

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Topology.SphereSeparation

universe u

private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s} :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)

variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

theorem closure_positiveHornMap_image_subset (c : ConnectedComponents D.slab.terminalRegularOpen)
    (e : P.hornIndex c) {A : Set positiveHornDomain} {a : ℝ} (ha : 0 < a)
    (hA : ∀ q ∈ A, a ≤ q.val.2) :
    closure (P.positiveHornMap c e '' A) ⊆ P.positiveHornMap c e '' closure A := by
  let ι : positiveHornDomain → HalfNeckCylinder := fun q => ⟨q.val, q.property.2.le⟩
  let F : HalfNeckCylinder → D.slab.terminalRegularOpen := fun p => P.horn c e p.1
  have hF : IsClosedMap F := (P.horn_proper c e).isClosedMap
  have hιc : Continuous ι := continuous_subtype_val.subtype_mk _
  have hind : Topology.IsInducing ι :=
    Topology.IsInducing.of_comp hιc continuous_subtype_val Topology.IsInducing.subtypeVal
  have himg : P.positiveHornMap c e '' A = F '' (ι '' A) := by
    rw [image_image]
    rfl
  have hcl : closure (F '' (ι '' A)) ⊆ F '' closure (ι '' A) :=
    closure_minimal (image_mono subset_closure) (hF _ isClosed_closure)
  rw [himg]
  intro w hw
  obtain ⟨h, hh, rfl⟩ := hcl hw
  have hclosed : IsClosed {h : HalfNeckCylinder | a ≤ h.1.2} :=
    isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val)
  have hge : a ≤ h.1.2 := by
    refine closure_minimal ?_ hclosed hh
    rintro _ ⟨q, hq, rfl⟩
    exact hA q hq
  let q : positiveHornDomain := ⟨h.1, mem_univ _, ha.trans_le hge⟩
  have hq : ι q = h := rfl
  have hqA : q ∈ closure A := by
    rw [hind.closure_eq_preimage_closure_image]
    change ι q ∈ closure (ι '' A)
    rw [hq]
    exact hh
  exact ⟨q, hqA, rfl⟩

private theorem horn_sides_of_complementPair (c : ConnectedComponents D.slab.terminalRegularOpen)
    (e : P.hornIndex c) {S : Set positiveHornDomain} (p : ComplementPair S)
    (hclr : closure p.right = p.right ∪ S) {R : ℝ}
    (hlo : ∀ q : positiveHornDomain, q.val.2 < Real.exp (-R) → q ∈ p.left) :
    IsOpen (P.positiveHornMap c e '' p.right) ∧
    closure (P.positiveHornMap c e '' p.right) ⊆
      P.positiveHornMap c e '' p.right ∪ P.positiveHornMap c e '' S ∧
    Disjoint (P.positiveHornMap c e '' p.left) (closure (P.positiveHornMap c e '' p.right)) ∧
    Disjoint (P.positiveHornMap c e '' S) (P.positiveHornMap c e '' p.right) ∧
    Disjoint (P.core c) (closure (P.positiveHornMap c e '' p.right)) := by
  have hinj : Function.Injective (P.positiveHornMap c e) := fun q q' h =>
    Subtype.ext (P.horn_injOn c e
      ⟨mem_univ _, le_of_lt (show (0 : ℝ) < q.val.2 from q.property.2)⟩
      ⟨mem_univ _, le_of_lt (show (0 : ℝ) < q'.val.2 from q'.property.2)⟩ h)
  have hsub : closure (P.positiveHornMap c e '' p.right) ⊆
      P.positiveHornMap c e '' p.right ∪ P.positiveHornMap c e '' S := by
    have h := P.closure_positiveHornMap_image_subset c e (A := p.right) (Real.exp_pos (-R))
      (fun q hq => le_of_not_gt fun hlt => disjoint_left.mp p.disjoint (hlo q hlt) hq)
    rw [hclr, image_union] at h
    exact h
  refine ⟨(P.positiveHornMap_local c e).isOpenMap _ p.isOpen_right, hsub, ?_, ?_, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hcl
    rcases hsub hcl with ⟨q', hq', he⟩ | ⟨q', hq', he⟩
    · exact disjoint_left.mp p.disjoint hq (hinj he ▸ hq')
    · exact disjoint_left.mp p.left_disjoint_sphere hq (hinj he ▸ hq')
  · rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
    exact disjoint_left.mp p.right_disjoint_sphere (hinj he ▸ hq') hq
  · rw [disjoint_left]
    intro w hw hcl
    rcases hsub hcl with ⟨q, _, rfl⟩ | ⟨q, _, rfl⟩ <;>
      exact P.horn_pos_notMem_core c e q.val.1 q.property.2 hw

theorem exists_deep_horn_centralSphere_sides :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ), ε ≤ eta →
        ∀ (c : ConnectedComponents D.slab.terminalRegularOpen), c ∈ P.component →
        ∀ e : P.hornIndex c, ∃ Q : ℝ, 0 < Q ∧
        ∀ {δ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ k), δ ≤ ε →
          ⌊ε⁻¹⌋₊ + 1 ≤ k → N.center ∈ hornHalfRange P c e → Q < N.scale →
          ∃ U V : Set D.slab.terminalRegularOpen, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
            U ∪ V = (N.chart '' {z | z.val.2 = 0})ᶜ ∧ P.core c ⊆ U ∧
            (∃ u₀ : ℝ, ∀ y u, u₀ < u → P.horn c e (y, u) ∈ V) ∧
            ∀ w ∈ U, ∀ z ∈ V, z ∉ connectedComponentIn (N.chart '' {z | z.val.2 = 0})ᶜ w := by
  obtain ⟨eta, heta, hdeep⟩ := exists_deep_horn_neck_end_separation_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro D ε Λ P hε c hc e
  obtain ⟨Q, hQ, hQdeep⟩ := hdeep P hε c hc e 0
  refine ⟨Q, hQ, ?_⟩
  intro δ k N hδ hk hcenter hscale
  obtain ⟨Θ, -, hmap, -, p, R, -, -, hfr, -, hclr, -, -, hlo, hhi, -⟩ :=
    hQdeep N hδ hk hcenter hscale
  obtain ⟨hVo, hsub, -, hSV, hcore⟩ := P.horn_sides_of_complementPair c e p hclr hlo
  have hSig : N.chart '' {z | z.val.2 = 0} = P.positiveHornMap c e '' range (fun q : Sphere 2 =>
      Θ ⟨(q, 0), mem_univ _, neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),
        inv_pos.mpr N.delta_pos⟩) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨_, ⟨z.val.1, rfl⟩, ?_⟩
      change P.horn c e (Θ _).val = _
      rw [hmap]
      congr 1
      exact Subtype.ext (Prod.ext rfl (Eq.symm hz))
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨_, rfl, (hmap _).symm⟩
  have hcont : Continuous (P.positiveHornMap c e) :=
    (P.positiveHornMap_local c e).contMDiff.continuous
  have hSsub : P.positiveHornMap c e '' range (fun q : Sphere 2 =>
      Θ ⟨(q, 0), mem_univ _, neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),
        inv_pos.mpr N.delta_pos⟩) ⊆ closure (P.positiveHornMap c e '' p.right) := by
    refine (image_mono ?_).trans (image_closure_subset_closure_image hcont)
    exact fun w hw => frontier_subset_closure (hfr.symm ▸ hw)
  set V := P.positiveHornMap c e '' p.right with hVdef
  have hUo : IsOpen (closure V)ᶜ := isClosed_closure.isOpen_compl
  have hdisj : Disjoint (closure V)ᶜ V := disjoint_compl_left_iff_subset.mpr subset_closure
  have hUV : (closure V)ᶜ ∪ V = (N.chart '' {z | z.val.2 = 0})ᶜ := by
    rw [hSig]
    ext w
    constructor
    · rintro (hw | hw) hS
      · exact hw (hSsub hS)
      · exact disjoint_left.mp hSV hS hw
    · intro hw
      by_cases h : w ∈ closure V
      · rcases hsub h with h1 | h1
        · exact Or.inr h1
        · exact absurd h1 hw
      · exact Or.inl h
  refine ⟨(closure V)ᶜ, V, hUo, hVo, hdisj, hUV, fun w hw hcl => disjoint_left.mp hcore hw hcl,
    ⟨Real.exp R, fun y u hu => ⟨⟨(y, u), mem_univ _, (Real.exp_pos R).trans hu⟩,
      hhi _ hu, rfl⟩⟩, ?_⟩
  intro w hw z hz hzc
  have hwS : w ∈ (N.chart '' {z | z.val.2 = 0})ᶜ := hUV ▸ Or.inl hw
  have hsubc : connectedComponentIn (N.chart '' {z | z.val.2 = 0})ᶜ w ⊆ (closure V)ᶜ ∪ V := by
    rw [hUV]
    exact connectedComponentIn_subset _ _
  rcases isPreconnected_connectedComponentIn.subset_or_subset hUo hVo hdisj hsubc with h | h
  · exact disjoint_left.mp hdisj (h hzc) hz
  · exact disjoint_left.mp hdisj hw (h (mem_connectedComponentIn hwS))

theorem isCompact_riemannianClosedBallOf_of_scalar_le
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    {x : D.slab.terminalRegularOpen} (hx : ConnectedComponents.mk x = c) {r r' K : ℝ}
    (hr : 0 < r) (hr' : r' < r)
    (hK : ∀ z ∈ riemannianBallOf D.terminal.metric x r, metricScalarAt D.terminal.metric z ≤ K) :
    IsCompact (riemannianClosedBallOf D.terminal.metric x r') := by
  have := P.hornIndex_finite c
  choose uL huL using fun e' : P.hornIndex c => P.horn_scalar_diverges c e' K
  have hKset : IsCompact (P.core c ∪
      ⋃ e' : P.hornIndex c, P.horn c e' '' (univ ×ˢ Icc 0 (uL e'))) :=
    (P.core_isCompact c hc).union (isCompact_iUnion fun e' =>
      (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
        ((P.horn_smooth c e').continuousOn.mono (prod_mono subset_rfl Icc_subset_Ici_self)))
  refine hKset.of_isClosed_subset
    (isClosed_le (continuous_riemannianEDist D.terminal.metric x) continuous_const) ?_
  intro z hz
  change riemannianEDistOf D.terminal.metric x z ≤ ENNReal.ofReal r' at hz
  have hlt : riemannianEDistOf D.terminal.metric x z < ENNReal.ofReal r :=
    hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hr')
  have hRz := hK z hlt
  obtain ⟨γ, hγ0, hγ1, hγ, -⟩ := DifferentialGeometry.exists_lt_of_edistOf_lt D.terminal.metric hlt
  have hconn : z ∈ connectedComponent x :=
    (isPreconnected_Icc.image γ hγ.continuousOn).subset_connectedComponent
      ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩
  have hzc : z ∈ {w : D.slab.terminalRegularOpen | ConnectedComponents.mk w = c} := by
    change ConnectedComponents.mk z = c
    rw [← hx]
    exact ConnectedComponents.coe_eq_coe'.mpr hconn
  rw [P.horn_covers_component c hc] at hzc
  rcases hzc with hzc | hzc
  · exact Or.inl hzc
  · obtain ⟨e', ⟨q, hq0⟩, rfl⟩ := mem_iUnion.mp hzc
    refine Or.inr (mem_iUnion.mpr ⟨e', q, ⟨mem_univ _, hq0, ?_⟩, rfl⟩)
    by_contra hge
    exact absurd hRz (not_le.mpr (huL e' q.1 q.2 (le_of_not_ge hge)))

theorem exists_minimizingArms_of_horn_point :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ), ε ≤ eta →
        ∀ (c : ConnectedComponents D.slab.terminalRegularOpen), c ∈ P.component →
        ∀ e : P.hornIndex c, ∃ Q : ℝ, 0 < Q ∧
        ∀ {δ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ k), δ ≤ ε →
          ⌊ε⁻¹⌋₊ + 1 ≤ k → N.center ∈ hornHalfRange P c e → Q < N.scale →
          ∀ {A Cb : ℝ}, 28 ≤ A →
          (∀ w ∈ frontier (P.core c), ENNReal.ofReal
              (2 * A / Real.sqrt (metricScalarAt D.terminal.metric N.center)) <
            riemannianEDistOf D.terminal.metric N.center w) →
          (∀ z ∈ riemannianBallOf D.terminal.metric N.center
              (5 * A / Real.sqrt (metricScalarAt D.terminal.metric N.center)),
            metricScalarAt D.terminal.metric z ≤ Cb * metricScalarAt D.terminal.metric N.center) →
          ∃ (arms : Fin 2 → MinimizingArm D.terminal.metric N.center) (ell : Fin 2 → ℝ),
            (∀ j, ell j ∈ Ioc 0 (arms j).length) ∧
            (∀ j, Real.sqrt (metricScalarAt D.terminal.metric N.center) * ell j ∈
              Icc A (2 * A)) ∧
            Real.pi / 2 ≤ comparisonAngle (ell 0) (ell 1)
              (metricDistance D.terminal.metric ((arms 0).point (ell 0))
                ((arms 1).point (ell 1))) := by
  obtain ⟨eta, heta, hdeep⟩ := exists_deep_horn_neck_end_separation_tolerance.{u}
  refine ⟨min eta (1 / 12), lt_min heta (by norm_num), ?_⟩
  intro D ε Λ P hε c hc e
  obtain ⟨Q, hQ, hQdeep⟩ := hdeep P (hε.trans (min_le_left _ _)) c hc e 0
  refine ⟨Q, hQ, ?_⟩
  intro δ k N hδ hk hcenter hscale A Cb hA hbase hbd
  obtain ⟨Θ, -, hmap, -, p, R, -, hfl, hfr, -, hclr, -, -, hlo, hhi, -⟩ :=
    hQdeep N hδ hk hcenter hscale
  obtain ⟨hVo, hsub, hleft, -, -⟩ := P.horn_sides_of_complementPair c e p hclr hlo
  have hsmall : ε < 1 / 11 := (hε.trans (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨nk, -, hnk⟩ :=
    N.exists_spatialNeck hδ hsmall ((Nat.ceil_le_floor_add_one ε⁻¹).trans hk)
  have hsQ : 0 < Real.sqrt (metricScalarAt D.terminal.metric N.center) :=
    Real.sqrt_pos.mpr nk.Q_pos
  let c0 : neckCentralOpen δ := ⟨(N.sphereMark, 0), mem_univ _,
    neg_lt_zero.mpr (inv_pos.mpr N.delta_pos), inv_pos.mpr N.delta_pos⟩
  have hx : P.horn c e ((Θ c0).val.1, (Θ c0).val.2) = N.center := by
    change P.horn c e (Θ c0).val = N.center
    rw [hmap c0]
    exact N.marked
  have hs0 : 0 < (Θ c0).val.2 := (Θ c0).property.2
  have hxc : ConnectedComponents.mk N.center = c := by
    have h : N.center ∈ {w : D.slab.terminalRegularOpen | ConnectedComponents.mk w = c} := by
      rw [P.horn_covers_component c hc]
      exact Or.inr (mem_iUnion.mpr ⟨e, hcenter⟩)
    exact h
  have hK4 : IsCompact (riemannianClosedBallOf D.terminal.metric N.center
      (4 * A / Real.sqrt (metricScalarAt D.terminal.metric N.center))) :=
    P.isCompact_riemannianClosedBallOf_of_scalar_le c hc hxc (by positivity)
      (div_lt_div_of_pos_right (by linarith) hsQ) hbd
  have hK2 : IsCompact (riemannianClosedBallOf D.terminal.metric N.center
      (2 * A / Real.sqrt (metricScalarAt D.terminal.metric N.center))) :=
    P.isCompact_riemannianClosedBallOf_of_scalar_le c hc hxc (by positivity)
      (div_lt_div_of_pos_right (by linarith) hsQ) hbd
  have hbase0 : P.horn c e ((Θ c0).val.1, 0) ∈ frontier (P.core c) := by
    rw [P.horn_base_covers_boundary c hc]
    exact mem_iUnion.mpr ⟨e, (Θ c0).val.1, rfl⟩
  obtain ⟨a, b, ha, hb, hda, hdb⟩ := P.exists_horn_side_points_at_distance c e p
    (fun w hw => frontier_subset_closure (hfl.symm ▸ hw))
    (fun w hw => frontier_subset_closure (hfr.symm ▸ hw))
    (Θ c0).val.1 hs0 ⟨N.sphereMark, rfl⟩ (A := 2 * A / Real.sqrt
      (metricScalarAt D.terminal.metric N.center)) (by positivity) (Real.exp_pos (-R))
    (by rw [hx]; exact hK2) (by rw [hx]; exact hbase _ hbase0) hlo hhi
  rw [hx] at hda hdb
  set V := P.positiveHornMap c e '' p.right with hVdef
  have hcover : riemannianBallOf D.terminal.metric N.center
      (4 * A / Real.sqrt (metricScalarAt D.terminal.metric N.center)) \
        nk.map '' (univ ×ˢ ({0} : Set ℝ)) ⊆ (closure V)ᶜ ∪ V := by
    rintro w ⟨-, hwS⟩
    by_cases hcl : w ∈ closure V
    · rcases hsub hcl with h | ⟨_, ⟨q, rfl⟩, rfl⟩
      · exact Or.inr h
      · refine absurd ⟨(q, 0), ⟨mem_univ _, rfl⟩, ?_⟩ hwS
        change nk.map (q, 0) = P.horn c e (Θ _).val
        rw [hmap]
        exact hnk (TopologicalSpace.Opens.inclusion (neckCentralOpen_le_buffer δ)
          ⟨(q, 0), mem_univ _, neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),
            inv_pos.mpr N.delta_pos⟩)
    · exact Or.inl hcl
  have hr : 3 * (A / Real.sqrt (metricScalarAt D.terminal.metric N.center)) <
      4 * A / Real.sqrt (metricScalarAt D.terminal.metric N.center) := by
    rw [mul_div_assoc']
    exact div_lt_div_of_pos_right (by linarith) hsQ
  have hlo2 : ENNReal.ofReal (A / Real.sqrt (metricScalarAt D.terminal.metric N.center)) ≤
      ENNReal.ofReal (2 * A / Real.sqrt (metricScalarAt D.terminal.metric N.center)) :=
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith) hsQ.le)
  have hhi2 : ENNReal.ofReal (2 * A / Real.sqrt (metricScalarAt D.terminal.metric N.center)) <
      ENNReal.ofReal (4 * A / Real.sqrt (metricScalarAt D.terminal.metric N.center)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (div_lt_div_of_pos_right (by linarith) hsQ)
  exact nk.exists_minimizingArms_of_locally_separating_centralSphere hA hr hK4
    isClosed_closure.isOpen_compl hVo (disjoint_compl_left_iff_subset.mpr subset_closure) hcover
    (fun hcl => disjoint_left.mp hleft ⟨a, ha, rfl⟩ hcl) ⟨b, hb, rfl⟩
    (hda ▸ hlo2) (hda ▸ hhi2) (hdb ▸ hlo2) (hdb ▸ hhi2)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TerminalCorePresentation
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HornCentralSphereSeparation.lean ======
