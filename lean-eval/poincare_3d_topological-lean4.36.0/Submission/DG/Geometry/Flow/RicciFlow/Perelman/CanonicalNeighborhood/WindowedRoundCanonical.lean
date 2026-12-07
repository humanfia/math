-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedComponentImage.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedSourceBallSandwich.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedCanonicalBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RoundSpaceFormWitness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RoundModelWitness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedRoundComponent.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedRoundCanonical.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Connected.LocallyConnected
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedScalarComparison
import Submission.DG.Topology.Connected.OpenPartialHomeomorph
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalMetricSandwich
import Submission.DG.Geometry.Metric.Distance.Ball
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedSourceCurvature
import Submission.DG.Geometry.Metric.Tensor.Scaling
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.VolumeTransport
import Submission.DG.Geometry.Comparison.Distance.Continuity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundCanonicalWitness
import Submission.DG.Geometry.Metric.TensorInner.Fiber.MetricData
import Submission.DG.Geometry.Metric.Sphere.Quotient.Descent
import Submission.DG.Geometry.Metric.Sphere.Quotient.SpaceForm
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalAlternativeTransport
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundModelCoveringBall
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ScalarProfile
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBoundary
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapCollar
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientExtensionBufferedCanonical
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedGoodPointBounds
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StandardHarnackLimit
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimCurvatureBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedComponentImage.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}

omit [SigmaCompactSpace M] in
theorem WindowedModelWitness.image_canonical_domain_eq_connectedComponent_of_isOpen
    {delta kappa eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t)
    (K : CanonicalWitness W.model.S eps C1 C2 W.model.basepoint 0)
    (hbuffer : 2 * C1 ≤ modelRadius delta)
    (hopenU : IsOpen K.domain.carrier) :
    W.embedding '' K.domain.carrier = connectedComponent x := by
  have hh := W.embedding.toOpenPartialHomeomorph.image_eq_connectedComponent_of_isCompact
    K.domain.compact K.domain.connected.isPreconnected hopenU
    (W.canonical_domain_subset_source K hbuffer) (interior_subset K.center_inside)
  change W.embedding '' K.domain.carrier = connectedComponent (W.embedding W.model.basepoint) at hh
  rwa [W.base_map] at hh

omit [SigmaCompactSpace M] in
theorem WindowedModelWitness.image_canonical_domain_eq_connectedComponent
    {delta kappa eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t)
    (K : CanonicalWitness W.model.S eps C1 C2 W.model.basepoint 0)
    (hbuffer : 2 * C1 ≤ modelRadius delta)
    (hwhole : K.domain.carrier = connectedComponent W.model.basepoint) :
    W.embedding '' K.domain.carrier = connectedComponent x := by
  let : LocallyConnectedSpace W.model.M :=
    ChartedSpace.locallyConnectedSpace ThreeSpace W.model.M
  exact W.image_canonical_domain_eq_connectedComponent_of_isOpen K hbuffer
    (hwhole ▸ isOpen_connectedComponent)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedComponentImage.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedSourceBallSandwich.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}

private local instance sourceBallSandwichC1 : IsManifold I3 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

omit [SigmaCompactSpace M] in
private theorem source_ball_sandwich_of_reserve
    {delta kappa eps C1 C2 a b A L : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t)
    (K : CanonicalWitness W.model.S eps C1 C2 W.model.basepoint 0)
    (ha : 0 < a) (hA : 0 < A) (hL : 0 < L)
    (hinner : riemannianClosedBallOf (I := I3) (W.model.S.base.metric 0)
      W.model.basepoint a ⊆ K.domain.carrier)
    (houter : K.domain.carrier ⊆ riemannianBallOf (I := I3)
      (W.model.S.base.metric 0) W.model.basepoint b)
    (hbuffer : b ≤ modelRadius delta)
    (hreserve : L * b < 2 * (a / A))
    (hAcomp : 1 ≤ (1 - delta) * A ^ 2)
    (hLcomp : 1 + delta ≤ L ^ 2) :
    ∃ margin : ℝ, 0 < margin ∧ L * b < (2 - margin) * (a / A) ∧
      riemannianBallOf (I := I3)
          (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) x (a / A) ⊆
        W.embedding '' K.domain.carrier ∧
      W.embedding '' K.domain.carrier ⊆ riemannianBallOf (I := I3)
        (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) x (L * b) := by
  have hball : riemannianBallOf (I := I3) (W.model.S.base.metric 0)
      W.model.basepoint b ⊆ riemannianClosedBallOf (I := I3)
        (W.model.S.base.metric 0) W.model.basepoint (modelRadius delta) := by
    intro y hy
    exact hy.le.trans (ENNReal.ofReal_le_ofReal hbuffer)
  have hsource : riemannianBallOf (I := I3) (W.model.S.base.metric 0)
      W.model.basepoint b ⊆ W.embedding.source :=
    hball.trans ((riemannianClosedBallOf_mono (W.model.S.base.metric 0)
      W.model.basepoint (le_add_of_nonneg_right zero_le_one)).trans W.buffered_ball)
  have ht0 : (0 : ℝ) ∈ Icc (-modelDepth delta) 0 :=
    ⟨neg_nonpos.mpr (inv_nonneg.mpr W.eps_pos.le), le_rfl⟩
  have hresult := W.comparison.map_strict_ball_sandwich ht0 K.domain
    W.model.basepoint ha hA hL hinner houter hsource hball hreserve hAcomp hLcomp
  simpa only [CompactDomain.map_carrier, W.base_map] using hresult

omit [SigmaCompactSpace M] in
theorem WindowedModelWitness.exists_source_image_radius_of_reserve
    {delta kappa eps C1 C2 a b margin : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t)
    (K : CanonicalWitness W.model.S eps C1 C2 W.model.basepoint 0)
    (hdelta : delta ≤ 1 / 8) (htolerance : delta ≤ margin / 8)
    (ha : 5 / 4 < a) (haC : a ≤ max C1 2) (hbuffer : b ≤ modelRadius delta)
    (hinner : riemannianClosedBallOf (I := I3) (W.model.S.base.metric 0)
      W.model.basepoint a ⊆ K.domain.carrier)
    (houter : K.domain.carrier ⊆ riemannianBallOf (I := I3)
      (W.model.S.base.metric 0) W.model.basepoint b)
    (hreserve : b < (2 - margin) * a) :
    ∃ r : ℝ, (Real.sqrt (S.scalar t x))⁻¹ ≤ r ∧
      r ≤ max C1 2 / Real.sqrt (S.scalar t x) ∧
      riemannianBallOf (I := I3) (S.base.metric t) x r ⊆ W.embedding '' K.domain.carrier ∧
      W.embedding '' K.domain.carrier ⊆ riemannianBallOf (I := I3) (S.base.metric t) x (2 * r) := by
  have hmargin : 0 < margin := by linarith [W.eps_pos]
  have ha0 : 0 < a := by linarith
  have hminus : 0 < 1 - delta := by linarith
  have hplus : 0 < 1 + delta := by linarith [W.eps_pos]
  have hAcomp : 1 ≤ (1 - delta) * ((1 - delta)⁻¹) ^ 2 := by
    rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hminus.ne', one_mul]
    exact (one_le_inv₀ hminus).mpr (by linarith [W.eps_pos])
  have hLcomp : 1 + delta ≤ (1 + delta) ^ 2 := by nlinarith [W.eps_pos]
  have hratio : (1 + delta) * (2 - margin) < 2 * (1 - delta) := by
    nlinarith [mul_pos W.eps_pos hmargin]
  have htrans : (1 + delta) * b < 2 * (a / (1 - delta)⁻¹) := by
    rw [div_inv_eq_mul]
    calc
      _ < (1 + delta) * ((2 - margin) * a) := mul_lt_mul_of_pos_left hreserve hplus
      _ = ((1 + delta) * (2 - margin)) * a := by ring
      _ < (2 * (1 - delta)) * a := mul_lt_mul_of_pos_right hratio ha0
      _ = _ := by ring
  obtain ⟨sourceMargin, _, _, hball, hout⟩ :=
    source_ball_sandwich_of_reserve W K ha0 (inv_pos.mpr hminus) hplus
      hinner houter hbuffer htrans hAcomp hLcomp
  simp only [div_inv_eq_mul] at hball
  have hout' : W.embedding '' K.domain.carrier ⊆
      riemannianBallOf (I := I3) (rescaledMetric S t (S.scalar t x) W.scalar_pos 0)
        x (2 * (a * (1 - delta))) :=
    hout.trans (riemannianBallOf_mono _ _ (by simpa only [div_inv_eq_mul] using htrans.le))
  have hnum : 1 ≤ a * (1 - delta) := by
    have hh := mul_lt_mul_of_pos_right ha hminus
    nlinarith
  have hnumC : a * (1 - delta) ≤ max C1 2 := by
    exact (mul_le_of_le_one_right ha0.le (by linarith [W.eps_pos])).trans haC
  have hQ := Real.sqrt_pos.mpr W.scalar_pos
  have hscale (eta : ℝ) :
      riemannianBallOf (I := I3) (S.base.metric t) x (eta / Real.sqrt (S.scalar t x)) =
        riemannianBallOf (I := I3) (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) x eta := by
    have heq := riemannianBallOf_scaleMetric (S.scalar t x) W.scalar_pos (S.base.metric t)
      x (eta / Real.sqrt (S.scalar t x))
    have hprod : Real.sqrt (S.scalar t x) * (eta / Real.sqrt (S.scalar t x)) = eta := by
      rw [mul_comm, div_mul_cancel₀ _ hQ.ne']
    rw [hprod] at heq
    simpa only [rescaledMetric, parabolicTime_zero] using heq.symm
  refine ⟨a * (1 - delta) / Real.sqrt (S.scalar t x), ?_, ?_, ?_, ?_⟩
  · simpa only [one_div] using div_le_div_of_nonneg_right hnum hQ.le
  · exact div_le_div_of_nonneg_right hnumC hQ.le
  · rw [hscale]
    exact hball
  · rw [show 2 * (a * (1 - delta) / Real.sqrt (S.scalar t x)) =
        (2 * (a * (1 - delta))) / Real.sqrt (S.scalar t x) by ring,
      hscale]
    exact hout'

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedSourceBallSandwich.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedCanonicalBounds.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}

private local instance canonicalBoundsSourceC1 : IsManifold I3 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

omit [SigmaCompactSpace M] in
theorem WindowedModelWitness.curvature_bound_on_canonical_domain
    {delta kappa eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t)
    (K : CanonicalWitness W.model.S eps C1 C2 W.model.basepoint 0)
    (hdelta : delta ≤ 1 / 4) (hbuffer : 2 * C1 ≤ modelRadius delta)
    {y : W.model.M} (hy : y ∈ K.domain.carrier) :
    Real.sqrt (FlowMetricBall.rmNormSq S t (W.embedding y)) ≤
      sourceCurvatureBound 3 C2 * S.scalar t x := by
  have hC2 : 0 < C2 := zero_lt_one.trans_le K.one_le_comparison_constant
  have hbase : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
  have hrm : W.model.rmNormSq 0 y ≤ C2 ^ 2 := by
    have hb := K.rm_bound y hy
    rw [hbase, mul_one] at hb
    change Real.sqrt (W.model.rmNormSq 0 y) ≤ C2 at hb
    have heq := Real.sq_sqrt (pointedFlow_rmNormSq_nonneg W.model 0 y)
    nlinarith [Real.sqrt_nonneg (W.model.rmNormSq 0 y)]
  have hnorm := W.source_curvature_bound_at_of_model hdelta hC2.le
    (show (0 : ℝ) ∈ Icc (-modelDepth delta) 0 from
      ⟨neg_nonpos.mpr (inv_nonneg.mpr W.eps_pos.le), le_rfl⟩)
    (W.canonical_domain_subset_comparison_ball K hbuffer hy) hrm
  have hbound := (Real.sqrt_le_iff).mpr ⟨(sourceCurvatureBound_pos 3 hC2.le).le, hnorm⟩
  have hscale := DifferentialGeometry.Geometry.Tensor.sqrt_normSq0S_iterCov_metricRm04_scaleMetric_sq
    (S.base.metric t) (Real.sqrt (S.scalar t x)) (Real.sqrt_pos.mpr W.scalar_pos) 0 (W.embedding y)
  change Real.sqrt (normSq0S
      (scaleMetric (Real.sqrt (S.scalar t x) ^ 2) (sq_pos_of_pos (Real.sqrt_pos.mpr W.scalar_pos))
        (S.base.metric t)) (W.embedding y) 4
      (metricRm04At
        (scaleMetric (Real.sqrt (S.scalar t x) ^ 2) (sq_pos_of_pos (Real.sqrt_pos.mpr W.scalar_pos))
          (S.base.metric t)) (W.embedding y))) =
    (Real.sqrt (S.scalar t x))⁻¹ ^ 2 * Real.sqrt (FlowMetricBall.rmNormSq S t (W.embedding y)) at hscale
  simp only [inv_pow, Real.sq_sqrt W.scalar_pos.le] at hscale
  simp only [rescaledMetric, parabolicTime_zero] at hbound
  rw [hscale] at hbound
  have hh := mul_le_mul_of_nonneg_left hbound W.scalar_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ W.scalar_pos.ne', one_mul] at hh
  simpa only [mul_comm] using hh

theorem WindowedModelWitness.volume_lower_bound_on_canonical_domain
    {delta kappa eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t)
    (K : CanonicalWitness W.model.S eps C1 C2 W.model.basepoint 0)
    (hbuffer : 2 * C1 ≤ modelRadius delta) (hv : K.alternative.requiresVolume) :
    ENNReal.ofReal (Real.sqrt ((1 - delta) ^ 3) * C2⁻¹ /
        (S.scalar t x * Real.sqrt (S.scalar t x))) ≤
      riemannianVolumeMeasure I3 M (S.base.metric t) (W.embedding '' K.domain.carrier) := by
  let gm := W.model.S.base.metric 0
  let V := riemannianBallOf (I := I3) gm W.model.basepoint (modelRadius delta)
  have hbase : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
  have hr : K.radius ≤ C1 := by
    simpa only [hbase, Real.sqrt_one, div_one] using K.radius_upper
  have hKV : K.domain.carrier ⊆ V :=
    K.inside_ball.trans (riemannianBallOf_mono gm W.model.basepoint (by linarith))
  have hVopen : IsOpen V := isOpen_lt
    (continuous_riemannianEDist gm W.model.basepoint) continuous_const
  have hVU : V ⊆ riemannianClosedBallOf (I := I3) gm W.model.basepoint (modelRadius delta) :=
    fun _ hy => (show riemannianEDistOf gm W.model.basepoint _ <
      ENNReal.ofReal (modelRadius delta) from hy).le
  have hVsrc : V ⊆ W.embedding.source :=
    hVU.trans ((riemannianClosedBallOf_mono gm W.model.basepoint
      (le_add_of_nonneg_right zero_le_one)).trans W.buffered_ball)
  have ht0 : (0 : ℝ) ∈ Icc (-modelDepth delta) 0 :=
    ⟨neg_nonpos.mpr (inv_nonneg.mpr W.eps_pos.le), le_rfl⟩
  have hge := MetricComparisonOn.volume_image_ge W.embedding W.comparison ht0
    W.eps_pos.le W.eps_lt_one hVopen hVU hVsrc K.domain.compact hKV
  have hmodel : ENNReal.ofReal C2⁻¹ ≤
      riemannianVolumeMeasure I3 W.model.M gm K.domain.carrier := by
    simpa only [hbase, Real.sqrt_one, mul_one, div_one] using K.volume hv
  simp only [rescaledMetric, parabolicTime_zero] at hge
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hscale := volume_scale_apply (I := I3) (S.scalar t x) W.scalar_pos
    (S.base.metric t) (W.embedding '' K.domain.carrier)
  rw [hdim] at hscale hge
  have hpow : ENNReal.ofReal (Real.sqrt (S.scalar t x)) ^ 3 =
      ENNReal.ofReal (S.scalar t x * Real.sqrt (S.scalar t x)) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    congr 1
    rw [show Real.sqrt (S.scalar t x) ^ 3 =
      Real.sqrt (S.scalar t x) ^ 2 * Real.sqrt (S.scalar t x) by ring,
      Real.sq_sqrt W.scalar_pos.le]
  have hchain : ENNReal.ofReal (Real.sqrt ((1 - delta) ^ 3) * C2⁻¹) ≤
      riemannianVolumeMeasure I3 M (S.base.metric t) (W.embedding '' K.domain.carrier) *
        ENNReal.ofReal (S.scalar t x * Real.sqrt (S.scalar t x)) := by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact (mul_le_mul' le_rfl hmodel).trans (hge.trans_eq (by rw [hscale, hpow, mul_comm]))
  have hsQ : 0 < S.scalar t x * Real.sqrt (S.scalar t x) :=
    mul_pos W.scalar_pos (Real.sqrt_pos.mpr W.scalar_pos)
  have hne : ENNReal.ofReal (S.scalar t x * Real.sqrt (S.scalar t x)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hsQ
  rw [ENNReal.ofReal_div_of_pos hsQ, ENNReal.div_le_iff hne ENNReal.ofReal_ne_top]
  exact hchain

theorem WindowedModelWitness.volume_lower_bound_on_canonical_domain_of_le_half
    {delta kappa eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t)
    (K : CanonicalWitness W.model.S eps C1 C2 W.model.basepoint 0)
    (hdelta : delta ≤ 1 / 2) (hbuffer : 2 * C1 ≤ modelRadius delta)
    (hv : K.alternative.requiresVolume) :
    ENNReal.ofReal ((4 * C2)⁻¹ / (S.scalar t x * Real.sqrt (S.scalar t x))) ≤
      riemannianVolumeMeasure I3 M (S.base.metric t) (W.embedding '' K.domain.carrier) := by
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) (W.volume_lower_bound_on_canonical_domain K hbuffer hv)
  apply div_le_div_of_nonneg_right _ (mul_nonneg W.scalar_pos.le (Real.sqrt_nonneg _))
  have hhalf : (1 / 2 : ℝ) ≤ 1 - delta := by linarith
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf 3
  have hsqrt : (1 / 4 : ℝ) ≤ Real.sqrt ((1 - delta) ^ 3) := by
    apply Real.le_sqrt_of_sq_le
    norm_num at hpow ⊢
    linarith
  have hC2 : 0 ≤ C2 := zero_le_one.trans K.one_le_comparison_constant
  have hbound := mul_le_mul_of_nonneg_right hsqrt (inv_nonneg.mpr hC2)
  simpa only [mul_inv, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num] using hbound

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedCanonicalBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RoundSpaceFormWitness.lean ======
section


set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open scoped Bundle

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open Bundle _root_.MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
theorem metric_inner_sq_le (g : SmoothRiemannianMetric I3 M) (x : M)
    (v w : TangentSpace I3 x) :
    (g.inner x v w) ^ 2 ≤ g.inner x v v * g.inner x w w := by
  let D := (tangentMetricData (I := I3) g x).metric
  let : PreInnerProductSpace.Core ℝ (TangentSpace I3 x) := D.toCore.toCore
  let : Inner ℝ (TangentSpace I3 x) := D.toCore.toCore.toInner
  have hcs := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℝ)
    (F := TangentSpace I3 x) v w
  have hAB : Inner.inner ℝ v w = g.inner x v w :=
    (MetricFiberData.toCore_inner D v w).trans (TangentMetricData.inner_eq _ v w)
  have hBA : Inner.inner ℝ w v = g.inner x v w :=
    (MetricFiberData.toCore_inner D w v).trans
      ((MetricFiberData.symm D w v).trans (TangentMetricData.inner_eq _ v w))
  have hAA : Inner.inner ℝ v v = g.inner x v v :=
    (MetricFiberData.toCore_inner D v v).trans (TangentMetricData.inner_eq _ v v)
  have hBB : Inner.inner ℝ w w = g.inner x w w :=
    (MetricFiberData.toCore_inner D w w).trans (TangentMetricData.inner_eq _ w w)
  rw [hAB, hBA, hAA, hBB] at hcs
  simpa [Real.norm_eq_abs, pow_two, sq_abs] using hcs

omit [T2Space M] [SigmaCompactSpace M] in
theorem secLower_zero_of_constantCurvature (g : SmoothRiemannianMetric I3 M)
    (hcurv : ∀ (z : M) (v w : TangentSpace I3 z),
      metricRm04At g z (vec4 v w w v) =
        (1 / 6 : ℝ) * (g.inner z v v * g.inner z w w - (g.inner z v w) ^ 2)) :
    SecLower g 0 (Set.univ : Set M) := by
  intro y _ v w
  have hvec : (fun i : Fin 4 => ![v, w, w, v] i) = vec4 v w w v := by
    funext i
    fin_cases i <;> simp [vec4]
  rw [zero_mul, hvec, hcurv y v w]
  have hcs := metric_inner_sq_le g y v w
  nlinarith [hcs]

omit [SigmaCompactSpace M] in
theorem curvatureOperatorLowerBoundAt_of_constantCurvature
    (g : SmoothRiemannianMetric I3 M)
    (hcurv : ∀ (z : M) (v w : TangentSpace I3 z),
      metricRm04At g z (vec4 v w w v) =
        (1 / 6 : ℝ) * (g.inner z v v * g.inner z w w - (g.inner z v w) ^ 2))
    (y : M) :
    curvatureOperatorLowerBoundAt (I := I3) g y
      (metricAlgebraicCurvatureTensorAt (I := I3) (M := M) g y) 0 := by
  have h := (secLower_iff_curvatureOperatorLowerBoundAt (M := M) g
    (by simp [ThreeSpace]) 0 Set.univ).mp
      (secLower_zero_of_constantCurvature g hcurv)
  simpa using h y trivial

omit [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_ball_eq_univ_of_compact (g : SmoothRiemannianMetric I3 M)
    [CompactSpace M] [PreconnectedSpace M] (x : M) :
    ∃ R : ℝ, 0 < R ∧ (Set.univ : Set M) ⊆ riemannianBallOf g x R := by
  have : Nonempty M := ⟨x⟩
  let : RiemannianBundle (fun y : M => TangentSpace I3 y) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace
      (fun y : M => TangentSpace I3 y) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hfin : ∀ y : M, Manifold.riemannianEDist I3 x y ≠ ⊤ := by
    intro y
    change riemannianEDistOf (I := I3) g x y ≠ ⊤
    exact riemannianEDistOf_ne_top (I := I3) g x y
  have hcontOn := continuousOn_riemannianEDist_toReal_on_finite
    (I := I3) g x
  have hfinite_set : {q : M |
      Manifold.riemannianEDist I3 x q ≠ (⊤ : ℝ≥0∞)} = Set.univ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hfin q
  have hcont : Continuous (fun y : M =>
      (Manifold.riemannianEDist I3 x y).toReal) :=
    continuousOn_univ.mp (by simpa only [hfinite_set] using hcontOn)
  obtain ⟨y₀, _, hmax⟩ :=
    isCompact_univ.exists_isMaxOn (Set.univ_nonempty) hcont.continuousOn
  refine ⟨max ((Manifold.riemannianEDist I3 x y₀).toReal) 1 + 1,
    by positivity, fun y hy => ?_⟩
  change Manifold.riemannianEDist I3 x y <
    ENNReal.ofReal (max ((Manifold.riemannianEDist I3 x y₀).toReal) 1 + 1)
  apply (ENNReal.lt_ofReal_iff_toReal_lt (hfin y)).mpr
  have hle : (Manifold.riemannianEDist I3 x y).toReal ≤
      max ((Manifold.riemannianEDist I3 x y₀).toReal) 1 :=
    (hmax trivial).trans (le_max_left _ _)
  exact hle.trans_lt (lt_add_one _)

theorem roundComponent_of_constantCurvature (g : SmoothRiemannianMetric I3 M)
    [CompactSpace M] [ConnectedSpace M]
    (hcurv : ∀ (z : M) (v w : TangentSpace I3 z),
      metricRm04At g z (vec4 v w w v) =
        (1 / 6 : ℝ) * (g.inner z v v * g.inner z w w - (g.inner z v w) ^ 2))
    (hscalar : ∀ z : M, metricScalarAt g z = 1)
    {eps : ℝ} (heps : 0 < eps) (x : M) :
    Nonempty (RoundComponent (SolutionOn.const g (RealTimeInterval.univ 0))
      eps x 0 Set.univ) := by
  have hsx : (SolutionOn.const g (RealTimeInterval.univ 0)).scalar 0 x = 1 := by
    change metricScalarAt g x = 1
    exact hscalar x
  have hQ : 0 < (SolutionOn.const g (RealTimeInterval.univ 0)).scalar 0 x := by
    rw [hsx]
    norm_num
  refine ⟨{
    Z := M
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    t2 := inferInstance
    compact := inferInstance
    connected := inferInstance
    metric := g
    p := x
    scalar_one := hscalar
    constant_curvature := ?_
    map := PartialDiffeomorph.refl (I := I3) M
    source_eq := rfl
    target_eq := rfl
    center_eq := rfl
    Q_pos := hQ
    comparison := ?_
    metric_bounds := ?_ }⟩
  · intro z v w
    have hvec : (fun i : Fin 4 => ![v, w, w, v] i) = vec4 v w w v := by
      funext i
      fin_cases i <;> simp [vec4]
    rw [hvec]
    exact hcurv z v w
  · convert metricComparisonOnRefl (M := M) (g := fun _ => g) Set.univ
      ({0} : Set ℝ) (⌈eps⁻¹⌉₊) heps using 1
    funext s
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    change (SolutionOn.const g (RealTimeInterval.univ 0)).scalar 0 x *
        g.inner y v w = g.inner y v w
    rw [hsx, one_mul]
  · intro z v
    have hmap : ((↑(PartialDiffeomorph.refl (I := I3) M).toPartialEquiv) :
        M → M) = id := by
      funext y
      rfl
    rw [hmap]
    simp only [SolutionOn.const_metric, mfderiv_id, ContinuousLinearMap.id_apply, id_eq]
    rw [hsx, one_mul]
    have hnn : 0 ≤ g.inner z v v := metric_inner_self_nonneg g z v
    constructor <;> linarith

private theorem one_le_sqrt_three : (1 : ℝ) ≤ Real.sqrt 3 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

theorem exists_canonicalWitness_of_constantCurvature
    (g : SmoothRiemannianMetric I3 M)
    [CompactSpace M] [ConnectedSpace M]
    (hcurv : ∀ (z : M) (v w : TangentSpace I3 z),
      metricRm04At g z (vec4 v w w v) =
        (1 / 6 : ℝ) * (g.inner z v v * g.inner z w w - (g.inner z v w) ^ 2))
    (hscalar : ∀ z : M, metricScalarAt g z = 1)
    (x : M) {eps : ℝ} (heps : 0 < eps) (heps_one : eps < 1) :
    ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧
      Nonempty (CanonicalWitness (SolutionOn.const g (RealTimeInterval.univ 0))
        eps C1 C2 x 0) := by
  obtain ⟨R, hRpos, hRball⟩ := exists_ball_eq_univ_of_compact g x
  obtain ⟨RC⟩ := roundComponent_of_constantCurvature g hcurv hscalar heps x
  have hsx : (SolutionOn.const g (RealTimeInterval.univ 0)).scalar 0 x = 1 := by
    change metricScalarAt g x = 1
    exact hscalar x
  have hQ : 0 < (SolutionOn.const g (RealTimeInterval.univ 0)).scalar 0 x := by
    rw [hsx]
    norm_num
  have hsall : ∀ y : M, (SolutionOn.const g (RealTimeInterval.univ 0)).scalar 0 y = 1 := by
    intro y
    change metricScalarAt g y = 1
    exact hscalar y
  have hRnonneg : 0 ≤ R := hRpos.le
  refine ⟨max R 1, Real.sqrt 3, le_max_right _ _, one_le_sqrt_three, ?_⟩
  refine ⟨{
    Q_pos := hQ
    time_mem := Set.mem_univ 0
    eps_pos := heps
    eps_lt_one := heps_one
    domain := {
      carrier := Set.univ
      compact := isCompact_univ
      connected := isConnected_univ
      regular_closed := by simp
      boundary_chart := by
        intro y hy
        simp at hy }
    center_inside := by
      change x ∈ interior (Set.univ : Set M)
      simp
    radius := max R 1
    radius_lower := ?_
    radius_upper := ?_
    ball_inside := ?_
    inside_ball := ?_
    scalar_bounds := ?_
    rm_bound := ?_
    alternative := CanonicalAlternative.round
      (PreconnectedSpace.connectedComponent_eq_univ x).symm RC
    volume := by
      intro hv
      cases hv
    gradient := ?_
    time_derivative := ?_ }⟩
  · rw [hsx]
    simp
  · rw [hsx]
    simp
  · intro y hy
    exact Set.mem_univ y
  · intro y hy
    exact riemannianBallOf_mono (I := I3) g x
      (by
        have h1 : 0 ≤ max R 1 := le_trans zero_le_one (le_max_right _ _)
        have h2 : max R 1 ≤ 2 * max R 1 := by linarith
        exact (le_max_left R 1).trans h2)
      (hRball hy)
  · intro y hy
    rw [hsx, hsall y]
    constructor
    · simpa using inv_le_one_of_one_le₀ one_le_sqrt_three
    · nlinarith [one_le_sqrt_three]
  · intro y hy
    have hnn : curvatureOperatorLowerBoundAt (I := I3)
        ((SolutionOn.const g (RealTimeInterval.univ 0)).base.metric 0) y
        (metricAlgebraicCurvatureTensorAt (I := I3) (M := M)
          ((SolutionOn.const g (RealTimeInterval.univ 0)).base.metric 0) y) 0 := by
      change curvatureOperatorLowerBoundAt (I := I3) g y
        (metricAlgebraicCurvatureTensorAt (I := I3) (M := M) g y) 0
      exact curvatureOperatorLowerBoundAt_of_constantCurvature g hcurv y
    have hbound := sqrt_rmNormSq_le_sqrt_three_mul_scalar_of_curvatureOperatorNonneg
      (S := SolutionOn.const g (RealTimeInterval.univ 0)) (by simp [ThreeSpace]) 0 y hnn
    simpa only [hsall x, hsall y, one_mul] using hbound
  · intro v
    have h0 : scalarDifferential (I := I3)
        (SolutionOn.const g (RealTimeInterval.univ 0)) 0 x v = 0 := by
      simp only [scalarDifferential]
      have h : (fun y : M =>
          (SolutionOn.const g (RealTimeInterval.univ 0)).scalar 0 y) = fun _ => 1 := by
        funext y
        change metricScalarAt g y = 1
        exact hscalar y
      rw [h, mfderiv_const]
      rfl
    rw [h0]
    simp only [abs_zero]
    rw [hsall x]
    positivity
  · rw [hsall x]
    have h : (fun s : ℝ =>
        (SolutionOn.const g (RealTimeInterval.univ 0)).scalar s x) = fun _ => 1 := by
      funext s
      exact hsall x
    rw [h]
    simp

theorem exists_canonicalWitness_roundSphereThree_via_constantCurvature
    (x : RoundSphereThree) {eps : ℝ} (heps : 0 < eps) (heps_one : eps < 1) :
    ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧
      Nonempty (CanonicalWitness (roundSphereThreeSolution (RealTimeInterval.univ 0))
        eps C1 C2 x 0) := by
  let : ConnectedSpace RoundSphereThree := by
    refine isConnected_iff_connectedSpace.mp ?_
    refine isConnected_sphere (E := EuclideanSpace ℝ (Fin 4)) ?_ 0 (r := 1) (by norm_num)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hcurv : ∀ (z : RoundSphereThree) (v w : TangentSpace I3 z),
      metricRm04At roundSphereThreeMetric z (vec4 v w w v) =
        (1 / 6 : ℝ) * (roundSphereThreeMetric.inner z v v *
          roundSphereThreeMetric.inner z w w -
          (roundSphereThreeMetric.inner z v w) ^ 2) := by
    intro z v w
    have hvec : (fun i : Fin 4 => ![v, w, w, v] i) = vec4 v w w v := by
      funext i
      fin_cases i <;> simp [vec4]
    rw [← hvec]
    exact roundSphereThree_constant_curvature z v w
  exact exists_canonicalWitness_of_constantCurvature roundSphereThreeMetric hcurv
    roundSphereThree_scalar_one x heps heps_one

noncomputable def roundSphereQuotientUnitMetric
    (Dq : RoundSphereQuotient.{0, u} (EuclideanSpace ℝ (Fin 4)) 3) :
    SmoothRiemannianMetric (𝓡 3) Dq.Q :=
  scaleMetric (I := 𝓡 3) (6 * Classical.choose Dq.gQuot_constPosSec)
    (by
      have h := (Classical.choose_spec Dq.gQuot_constPosSec).1
      positivity) Dq.gQuot

theorem exists_canonicalWitness_roundSphereQuotient
    (Dq : RoundSphereQuotient.{0, u} (EuclideanSpace ℝ (Fin 4)) 3)
    (x : Dq.Q) {eps : ℝ} (heps : 0 < eps) (heps_one : eps < 1) :
    ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧
      Nonempty (CanonicalWitness
        (SolutionOn.const (roundSphereQuotientUnitMetric Dq) (RealTimeInterval.univ 0))
        eps C1 C2 x 0) := by
  have hsurj : Function.Surjective Dq.proj := fun y =>
    ⟨_, (Dq.sectionAt y).proj_localSection ⟨y, (Dq.sectionAt y).mem_baseNeighborhood⟩⟩
  let : CompactSpace Dq.Q := hsurj.compactSpace Dq.proj_smooth.continuous
  let : ConnectedSpace Dq.Q := hsurj.connectedSpace Dq.proj_smooth.continuous
  have hcspec := Classical.choose_spec Dq.gQuot_constPosSec
  have hscalar : ∀ z : Dq.Q, metricScalarAt (roundSphereQuotientUnitMetric Dq) z = 1 := by
    intro z
    rw [roundSphereQuotientUnitMetric, metricScalarAt_scaleMetric,
      DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.gQuot_metricScalarAt_eq_six_mul
        Dq hcspec.2 z]
    have hne : (6 * Classical.choose Dq.gQuot_constPosSec) ≠ 0 := by
      have h := hcspec.1
      positivity
    rw [inv_mul_cancel₀ hne]
  have hcurv : ∀ (z : Dq.Q) (v w : TangentSpace I3 z),
      metricRm04At (roundSphereQuotientUnitMetric Dq) z (vec4 v w w v) =
        (1 / 6 : ℝ) * ((roundSphereQuotientUnitMetric Dq).inner z v v *
          (roundSphereQuotientUnitMetric Dq).inner z w w -
          ((roundSphereQuotientUnitMetric Dq).inner z v w) ^ 2) := by
    intro z v w
    rw [← metricRm04StandardAt_apply, roundSphereQuotientUnitMetric,
      metricRmStandard_scale, hcspec.2 z v w]
    simp only [scaleMetric_inner]
    ring
  exact exists_canonicalWitness_of_constantCurvature (roundSphereQuotientUnitMetric Dq)
    hcurv hscalar x heps heps_one

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RoundSpaceFormWitness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RoundModelWitness.lean ======
section


noncomputable section
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem exists_canonicalWitness_univ_of_shrinkingSphericalSpaceFormFlow
    (P : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    (hround : IsShrinkingSphericalSpaceFormFlow (I := I3) P)
    (hbase : PointedFlowScalarAtBase (I := I3) P 1)
    {eps : ℝ} (heps : 0 < eps) (heps1 : eps < 1) :
    ∃ W : CanonicalWitness P.S eps
      (2 * (Real.pi / Real.sqrt (1 / 6)) + 1) 2 P.basepoint 0, W.domain.carrier = Set.univ := by
  let Dia : ℝ := Real.pi / Real.sqrt (1 / 6)
  have hDia : 0 ≤ Dia := by dsimp [Dia]; positivity
  let C1 : ℝ := 2 * Dia + 1
  have hC1 : 1 ≤ C1 := by dsimp [C1]; linarith
  let _ : IsManifold I3 1 P.M := IsManifold.of_le (n := ∞) (by decide)
  obtain ⟨RC⟩ := roundComponent_of_shrinkingSphericalSpaceFormFlow P hround le_rfl
    P.basepoint heps
  let _ : TopologicalSpace RC.Z := RC.topology
  let _ : ChartedSpace ThreeSpace RC.Z := RC.charted
  let _ : IsManifold I3 ∞ RC.Z := RC.smooth
  let _ : T2Space RC.Z := RC.t2
  let _ : CompactSpace RC.Z := RC.compact
  let _ : ConnectedSpace RC.Z := RC.connected
  have hcont : Continuous (RC.map : RC.Z → P.M) := by
    apply continuousOn_univ.mp
    simpa only [RC.source_eq] using RC.map.contMDiffOn_toFun.continuousOn
  have hsurj : Function.Surjective (RC.map : RC.Z → P.M) := by
    intro y
    refine ⟨RC.map.symm y, RC.map.right_inv' ?_⟩
    rw [RC.target_eq]
    exact Set.mem_univ y
  let _ : CompactSpace P.M := hsurj.compactSpace hcont
  let _ : ConnectedSpace P.M := hsurj.connectedSpace hcont
  have hscalar : ∀ y : P.M, P.S.scalar 0 y = 1 := by
    intro y
    simpa using scalar_eq_of_normalized_shrinking_spherical_space_form_flow P hround hbase
      le_rfl y
  have hball : (Set.univ : Set P.M) ⊆
      riemannianBallOf (I := I3) (P.S.base.metric 0) P.basepoint (2 * C1) := by
    intro y _
    obtain ⟨z, rfl⟩ := hsurj y
    have hd := metricDistance_le_of_roundComponent_edistDiameter
      roundComponent_edist_diameter_bound RC heps.le heps1 z
    rw [RC.center_eq, hscalar P.basepoint, Real.sqrt_one, div_one] at hd
    have hsqrt : Real.sqrt (1 + eps) ≤ 2 := by
      apply (Real.sqrt_le_iff).mpr
      constructor <;> nlinarith
    have hD : metricDistance (P.S.base.metric 0) P.basepoint (RC.map z) ≤ 2 * Dia :=
      hd.trans (mul_le_mul_of_nonneg_right hsqrt hDia)
    change riemannianEDistOf (I := I3) (P.S.base.metric 0) P.basepoint (RC.map z) < _
    apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top
      (I := I3) (P.S.base.metric 0) P.basepoint (RC.map z))).mpr
    change metricDistance (P.S.base.metric 0) P.basepoint (RC.map z) < 2 * C1
    dsimp [C1]
    linarith
  have hsec : SecLower (P.S.base.metric 0) 0 Set.univ := by
    obtain ⟨T, hT, Dq, e, hmetric⟩ := hround
    intro y _ v w
    have ha : 0 < 4 * (T - 0) := by positivity
    have hm : P.S.base.metric 0 = scaleMetric (4 * (T - 0)) ha
        (Diffeomorph.pullbackMetricCross Dq.gQuot e) := hmetric 0 le_rfl
    have hvec : (fun i : Fin 4 => ![v, w, w, v] i) = vec4 (I := I3) v w w v := by
      funext i
      fin_cases i <;> simp [vec4]
    rw [zero_mul, hvec, ← metricRm04StandardAt_apply, hm,
      metricRmStandard_scale, metricRm04Standard_pullbackCross, Dq.gQuot_sectional_one]
    apply mul_nonneg ha.le
    have hcs := metric_inner_sq_le Dq.gQuot (e y)
      (mfderiv I3 (𝓡 3) e y v) (mfderiv I3 (𝓡 3) e y w)
    nlinarith
  have hop := (secLower_iff_curvatureOperatorLowerBoundAt (P.S.base.metric 0)
    (by simp [ThreeSpace]) 0 Set.univ).mp hsec
  have hrm : ∀ y : P.M, Real.sqrt (FlowMetricBall.rmNormSq P.S 0 y) ≤ 2 := by
    intro y
    have h := sqrt_rmNormSq_le_sqrt_three_mul_scalar_of_curvatureOperatorNonneg
      (S := P.S) (by simp [ThreeSpace]) 0 y (by
        simpa only [neg_zero, metricAlgebraicCurvatureTensorAt, SolutionFamily.rm04,
          metricRm04_apply] using hop y trivial)
    rw [hscalar y, mul_one] at h
    have hsqrt : Real.sqrt (3 : ℝ) ≤ 2 := by
      apply (Real.sqrt_le_iff).mpr
      norm_num
    exact h.trans hsqrt
  refine ⟨{
    Q_pos := by rw [hscalar P.basepoint]; norm_num
    time_mem := by change (0 : ℝ) ≤ 0; rfl
    eps_pos := heps
    eps_lt_one := heps1
    domain := {
      carrier := Set.univ
      compact := isCompact_univ
      connected := isConnected_univ
      regular_closed := by simp
      boundary_chart := by intro y hy; simp at hy }
    center_inside := by simp
    radius := C1
    radius_lower := ?_
    radius_upper := ?_
    ball_inside := Set.subset_univ _
    inside_ball := hball
    scalar_bounds := ?_
    rm_bound := ?_
    alternative := CanonicalAlternative.round
      (PreconnectedSpace.connectedComponent_eq_univ P.basepoint).symm RC
    volume := by intro hv; cases hv
    gradient := ?_
    time_derivative := ?_ }, rfl⟩
  · simpa only [hscalar P.basepoint, Real.sqrt_one, inv_one] using hC1
  · rw [hscalar P.basepoint, Real.sqrt_one, div_one]
  · intro y _
    rw [hscalar P.basepoint, hscalar y]
    norm_num
  · intro y _
    simpa only [hscalar P.basepoint, mul_one] using hrm y
  · intro v
    have hfun : (fun y : P.M => P.S.scalar 0 y) = fun _ => 1 := funext hscalar
    have hz : scalarDifferential P.S 0 P.basepoint v = 0 := by
      unfold scalarDifferential
      rw [hfun, mfderiv_const]
      rfl
    rw [hz, abs_zero, hscalar P.basepoint]
    positivity
  · rw [scalar_derivWithin_terminal_of_normalized_shrinking_spherical_space_form_flow
      P hround hbase P.basepoint, hscalar P.basepoint]
    norm_num

theorem exists_canonicalWitness_of_shrinkingSphericalSpaceFormFlow
    (P : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval)
    (hround : IsShrinkingSphericalSpaceFormFlow (I := I3) P)
    (hbase : PointedFlowScalarAtBase (I := I3) P 1)
    {eps : ℝ} (heps : 0 < eps) (heps1 : eps < 1) :
    Nonempty (CanonicalWitness P.S eps
      (2 * (Real.pi / Real.sqrt (1 / 6)) + 1) 2 P.basepoint 0) := by
  obtain ⟨W, _⟩ := exists_canonicalWitness_univ_of_shrinkingSphericalSpaceFormFlow
    P hround hbase heps heps1
  exact ⟨W⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/RoundModelWitness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedRoundComponent.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}

omit [SigmaCompactSpace M] in
private theorem WindowedModelWitness.round_component_of_round_model
    {delta kappa epsR eps : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t)
    (R : RoundComponent W.model.S epsR W.model.basepoint 0 univ)
    (order : ℕ) (horderR : order ≤ ⌈epsR⁻¹⌉₊)
    (hepsR : 0 < epsR) (hepsR1 : epsR < 1)
    (hsmall : epsR ≤ backgroundJetSmallness ThreeSpace order)
    (horder : order ≤ modelOrder delta)
    (herror : backgroundJetConstant ThreeSpace order * ((order : ℝ) + 1) * delta ≤ eps - epsR)
    (horder' : ⌈eps⁻¹⌉₊ ≤ order) (hepshalf : eps ≤ 1 / 2)
    (hbuffer : 2 * (Real.pi / Real.sqrt (1 / 6)) + 1 ≤ modelRadius delta) :
    Nonempty (RoundComponent S eps x t (connectedComponent x)) := by
  let _ : TopologicalSpace R.Z := R.topology
  let _ : ChartedSpace ThreeSpace R.Z := R.charted
  let _ : IsManifold I3 ∞ R.Z := R.smooth
  let _ : T2Space R.Z := R.t2
  let _ : CompactSpace R.Z := R.compact
  let _ : ConnectedSpace R.Z := R.connected
  let Phi : R.Z ≃ₘ⟮I3, I3⟯ W.model.M := {
    toFun := R.map
    invFun := R.map.symm
    left_inv := fun z => R.map.left_inv' (by rw [R.source_eq]; trivial)
    right_inv := fun y => R.map.right_inv' (by rw [R.target_eq]; trivial)
    contMDiff_toFun := by
      change ContMDiff I3 I3 ∞ (R.map : R.Z → W.model.M)
      exact contMDiffOn_univ.mp (R.source_eq ▸ R.map.contMDiffOn_toFun)
    contMDiff_invFun := by
      change ContMDiff I3 I3 ∞ (R.map.symm : W.model.M → R.Z)
      apply contMDiffOn_univ.mp
      have hh := R.map.contMDiffOn_invFun
      rw [R.target_eq] at hh
      exact hh }
  let _ : CompactSpace W.model.M := Phi.surjective.compactSpace Phi.continuous
  let _ : ConnectedSpace W.model.M := Phi.surjective.connectedSpace Phi.continuous
  have hbase : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
  have hball : (univ : Set W.model.M) ⊆
      riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint (modelRadius delta) := by
    intro y _
    obtain ⟨z, rfl⟩ := Phi.surjective y
    have hd := metricDistance_le_of_roundComponent_edistDiameter
      roundComponent_edist_diameter_bound R hepsR.le hepsR1 z
    rw [R.center_eq, hbase, Real.sqrt_one, div_one] at hd
    have hsqrt : Real.sqrt (1 + epsR) ≤ 2 := by
      apply (Real.sqrt_le_iff).mpr
      constructor <;> nlinarith
    have hDia : 0 ≤ Real.pi / Real.sqrt (1 / 6) := by positivity
    have hdist : metricDistance (W.model.S.base.metric 0) W.model.basepoint (Phi z) ≤
        modelRadius delta := by
      exact (hd.trans (mul_le_mul_of_nonneg_right hsqrt hDia)).trans (by linarith)
    change riemannianEDistOf (W.model.S.base.metric 0) W.model.basepoint (Phi z) ≤ _
    rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top
      (W.model.S.base.metric 0) W.model.basepoint (Phi z))]
    exact ENNReal.ofReal_le_ofReal hdist
  have hsrc : (univ : Set W.model.M) ⊆ W.embedding.source :=
    hball.trans ((riemannianClosedBallOf_mono (W.model.S.base.metric 0)
      W.model.basepoint (le_add_of_nonneg_right zero_le_one)).trans W.buffered_ball)
  have hcont : Continuous (W.embedding : W.model.M → M) :=
    continuousOn_univ.mp (W.embedding.contMDiffOn_toFun.continuousOn.mono hsrc)
  have himage : W.embedding '' (univ : Set W.model.M) = connectedComponent x := by
    have hclosed := (isCompact_univ.image hcont).isClosed
    have hopen := W.embedding.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_univ hsrc
    have hconn := isConnected_univ.image W.embedding hcont.continuousOn
    have hx : x ∈ W.embedding '' (univ : Set W.model.M) := ⟨_, mem_univ _, W.base_map⟩
    exact subset_antisymm (hconn.subset_connectedComponent hx)
      ((show IsClopen (W.embedding '' (univ : Set W.model.M)) from ⟨hclosed, hopen⟩).connectedComponent_subset hx)
  have ht0 : (0 : ℝ) ∈ Icc (-modelDepth delta) 0 :=
    ⟨neg_nonpos.mpr (inv_nonneg.mpr W.eps_pos.le), le_rfl⟩
  have hm : scaleMetric (W.model.S.scalar 0 W.model.basepoint) R.Q_pos
      (W.model.S.base.metric 0) = W.model.S.base.metric 0 := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    simp only [scaleMetric_inner, hbase, one_mul]
  have cmp : MetricComparisonOn
      (fun _ => scaleMetric (W.model.S.scalar 0 W.model.basepoint) R.Q_pos (W.model.S.base.metric 0))
      (fun _ => scaleMetric (S.scalar t x) W.scalar_pos (S.base.metric t))
      W.embedding (riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint
        (modelRadius delta)) {0} (modelOrder delta) delta := by
    simpa only [hm, rescaledMetric, parabolicTime_zero] using
      W.comparison.freezeTime ht0 W.eps_pos.le ({0} : Set ℝ)
  obtain ⟨R'⟩ := roundComponent_transport_of_comparison R W.scalar_pos W.embedding cmp
    order eps horderR hepsR hsmall horder W.eps_pos.le herror horder' hepshalf W.base_map
    (by simpa only [R.target_eq] using hsrc) (by simpa only [R.target_eq] using hball)
    Phi (fun _ => rfl)
  exact ⟨himage ▸ R'⟩

theorem exists_windowedModelWitness_round_component_of_model_round_component {eps : ℝ}
    (heps : 0 < eps) (hepshalf : eps ≤ 1 / 2) :
    ∃ eta : ℝ, 0 < eta ∧ eta < 1 ∧ ∃ delta0 : ℝ, 0 < delta0 ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
        {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}
        {delta kappa : ℝ} {x : M} {t : ℝ}
        (W : WindowedModelWitness delta kappa S x t), delta ≤ delta0 →
        RoundComponent W.model.S eta W.model.basepoint 0 univ →
        Nonempty (RoundComponent S eps x t (connectedComponent x)) := by
  let order := ⌈eps⁻¹⌉₊
  let epsR := min (eps / 2) (backgroundJetSmallness ThreeSpace order)
  let B := 2 * (Real.pi / Real.sqrt (1 / 6)) + 1
  let K := backgroundJetConstant ThreeSpace order * ((order : ℝ) + 1)
  have hR : 0 < epsR := lt_min (by positivity) (backgroundJetSmallness_pos ThreeSpace order)
  have hReps : epsR ≤ eps / 2 := min_le_left _ _
  have hRsmall : epsR ≤ backgroundJetSmallness ThreeSpace order := min_le_right _ _
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 0 < K := mul_pos (backgroundJetConstant_pos ThreeSpace order) (by positivity)
  have hgap : 0 < eps - epsR := by linarith
  refine ⟨epsR, hR, (by linarith), min eps (min ((eps - epsR) / K) (B⁻¹ ^ 2)),
    lt_min heps (lt_min (div_pos hgap hK) (sq_pos_of_pos (inv_pos.mpr hB))), ?_⟩
  intro M _ _ _ _ _ D S delta kappa x t W hdelta R
  have hdeps : delta ≤ eps := hdelta.trans (min_le_left _ _)
  have hdrest := hdelta.trans (min_le_right _ _)
  have hderror : delta ≤ (eps - epsR) / K := hdrest.trans (min_le_left _ _)
  have hdradius : delta ≤ B⁻¹ ^ 2 := hdrest.trans (min_le_right _ _)
  apply W.round_component_of_round_model R order
  · exact Nat.ceil_mono (inv_anti₀ hR (by linarith))
  · exact hR
  · linarith
  · exact hRsmall
  · exact (Nat.le_add_right order 1).trans (modelOrder_anti W.eps_pos hdeps)
  · simpa only [K, mul_comm] using (le_div_iff₀ hK).mp hderror
  · exact le_rfl
  · exact hepshalf
  · calc
      B = modelRadius (B⁻¹ ^ 2) := by rw [modelRadius, Real.sqrt_sq (inv_nonneg.mpr hB.le), inv_inv]
      _ ≤ modelRadius delta := modelRadius_anti W.eps_pos hdradius

theorem exists_windowedModelWitness_round_component {eps : ℝ}
    (heps : 0 < eps) (hepshalf : eps ≤ 1 / 2) :
    ∃ delta0 : ℝ, 0 < delta0 ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
        {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}
        {delta kappa : ℝ} {x : M} {t : ℝ}
        (W : WindowedModelWitness delta kappa S x t), delta ≤ delta0 →
        KappaSolutions.IsShrinkingSphericalSpaceFormFlow (I := I3) W.model →
        Nonempty (RoundComponent S eps x t (connectedComponent x)) := by
  obtain ⟨eta, heta, _, delta0, hdelta0, htransfer⟩ :=
    exists_windowedModelWitness_round_component_of_model_round_component.{u} heps hepshalf
  refine ⟨delta0, hdelta0, ?_⟩
  intro M _ _ _ _ _ D S delta kappa x t W hdelta hround
  obtain ⟨R⟩ := roundComponent_of_shrinkingSphericalSpaceFormFlow W.model hround le_rfl
    W.model.basepoint heta
  exact htransfer W hdelta R

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedRoundComponent.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedRoundCanonical.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem exists_windowedModelWitness_canonicalWitness_of_model_round_component
    {C1 C2 : ℝ} (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 2 →
      ∃ eta : ℝ, 0 < eta ∧ eta < 1 ∧ ∃ delta0 : ℝ, 0 < delta0 ∧
        ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
          {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}
          {delta kappa : ℝ} {x : M} {t : ℝ}
          (W : WindowedModelWitness delta kappa S x t), delta ≤ delta0 →
          IsSolutionOn S → Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
          ∀ K0 : CanonicalWitness W.model.S eta C1 C2 W.model.basepoint 0,
          (∃ whole R, K0.alternative = CanonicalAlternative.round whole R) →
          Nonempty (CanonicalWitness S eps (2 * C1) C x t) := by
  let C := max (sourceCurvatureBound 3 C2)
    (max (4 * C2) (2 * windowedGoodPointConstant (2 * C2)))
  have hC4 : 4 * C2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCcurv : sourceCurvatureBound 3 C2 ≤ C := le_max_left _ _
  have hCgrad : 2 * windowedGoodPointConstant (2 * C2) ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hCtime : windowedGoodPointConstant (2 * C2) ≤ C := by
    linarith [windowedGoodPointConstant_pos (2 * C2)]
  have hC2pos : 0 < C2 := by linarith
  refine ⟨C, (by linarith), ?_⟩
  intro eps heps hepshalf
  obtain ⟨eta, heta, heta1, d, hd, hroundTransfer⟩ :=
    exists_windowedModelWitness_round_component_of_model_round_component.{u} heps hepshalf
  let E := 486 * C2 * (1 + 3 * C2)
  have hE : 0 < E := by dsimp only [E]; positivity
  let delta0 := min d (min (1 / 16) (min E⁻¹ ((4 * C1)⁻¹ ^ 2)))
  refine ⟨eta, heta, heta1, delta0, lt_min hd (lt_min (by norm_num)
    (lt_min (inv_pos.mpr hE) (sq_pos_of_pos (inv_pos.mpr (by positivity))))), ?_⟩
  intro M _ _ _ _ _ D S delta kappa x t W hdelta hS hregular K0 hround
  let _ : IsManifold I3 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : ConnectedSpace W.model.M := W.model_ancient.connected
  obtain ⟨whole, R, _⟩ := hround
  have hbase : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
  have hK0univ : K0.domain.carrier = univ := by rw [whole, PreconnectedSpace.connectedComponent_eq_univ]
  have hdd : delta ≤ d := hdelta.trans (min_le_left _ _)
  have hdrest := hdelta.trans (min_le_right _ _)
  have hd16 : delta ≤ 1 / 16 := hdrest.trans (min_le_left _ _)
  have hdrest' := hdrest.trans (min_le_right _ _)
  have hdE : delta ≤ E⁻¹ := hdrest'.trans (min_le_left _ _)
  have hdradius : delta ≤ (4 * C1)⁻¹ ^ 2 := hdrest'.trans (min_le_right _ _)
  have hd4 : delta ≤ 1 / 4 := by linarith
  have hsmall : 486 * C2 * (1 + 3 * C2) * delta ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hdE hE.le
    rwa [mul_inv_cancel₀ hE.ne'] at hh
  have hbuffer : 2 * (2 * C1) ≤ modelRadius delta := by
    calc
      2 * (2 * C1) = modelRadius ((4 * C1)⁻¹ ^ 2) := by
        rw [modelRadius, Real.sqrt_sq (by positivity), inv_inv]
        ring
      _ ≤ modelRadius delta := modelRadius_anti W.eps_pos hdradius
  let K : CanonicalWitness W.model.S eta (2 * C1) C2 W.model.basepoint 0 :=
    K0.enlargeConstants (by linarith) le_rfl
  have hKuniv : K.domain.carrier = univ := hK0univ
  have hKouter : K.domain.carrier ⊆ riemannianBallOf (W.model.S.base.metric 0)
      W.model.basepoint (2 * C1) := by
    have hr : K0.radius ≤ C1 := by
      simpa only [hbase, Real.sqrt_one, div_one] using K0.radius_upper
    exact K0.inside_ball.trans (riemannianBallOf_mono _ _ (by linarith))
  obtain ⟨r, hrlo, hrhi, hrin, hrout⟩ := W.exists_source_image_radius_of_reserve K
    (a := 2 * C1) (b := 2 * C1) (margin := 1 / 2)
    (by linarith) (by norm_num; exact hd16) (by linarith)
    (le_max_left _ _) (by linarith) (by rw [hKuniv]; exact subset_univ _)
    hKouter (by linarith)
  rw [max_eq_left (by linarith : (2 : ℝ) ≤ 2 * C1)] at hrhi
  let U := W.canonicalDomainImage K hbuffer
  have hwhole : U.carrier = connectedComponent x :=
    W.image_canonical_domain_eq_connectedComponent_of_isOpen K hbuffer
      (by rw [hKuniv]; exact isOpen_univ)
  have R_univ : RoundComponent W.model.S eta W.model.basepoint 0 univ := hK0univ ▸ R
  obtain ⟨R'⟩ := hroundTransfer W hdd R_univ
  have hCinv2 : C⁻¹ ≤ (2 * C2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have hmodel : ∀ s ∈ Icc (-(4 : ℝ)) 0, ∀ y ∈
      riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint 2,
        W.model.rmNormSq s y ≤ (2 * C2) ^ 2 := by
    intro s hs y _
    have hlim := ancientKappaThree_toKLim W.model W.model_ancient (by simp [ThreeSpace])
    have hscalar := (K0.scalar_bounds y (by rw [hK0univ]; exact mem_univ y)).2
    rw [hbase, mul_one] at hscalar
    have hh := hlim.rmNormSq_le_of_terminal_scalar_le W.model (by simp [ThreeSpace]) hs.2 y hscalar
    nlinarith [sq_nonneg C2]
  refine ⟨{
    Q_pos := W.scalar_pos
    time_mem := W.time_mem
    eps_pos := heps
    eps_lt_one := by linarith
    domain := U
    center_inside := W.mem_interior_canonicalDomainImage K hbuffer
    radius := r
    radius_lower := hrlo
    radius_upper := hrhi
    ball_inside := hrin
    inside_ball := hrout
    scalar_bounds := ?_
    rm_bound := ?_
    alternative := CanonicalAlternative.round hwhole (hwhole.symm ▸ R')
    volume := by intro hv; cases hv
    gradient := ?_
    time_derivative := ?_ }⟩
  · rintro y ⟨z, hz, rfl⟩
    have hb := W.scalar_bounds_on_canonical_domain K hd4 hbuffer hsmall hz
    exact ⟨(mul_le_mul_of_nonneg_right hCinv2 W.scalar_pos.le).trans hb.1,
      hb.2.trans (mul_le_mul_of_nonneg_right (by linarith : 2 * C2 ≤ C) W.scalar_pos.le)⟩
  · rintro y ⟨z, hz, rfl⟩
    exact (W.curvature_bound_on_canonical_domain K hd4 hbuffer hz).trans
      (mul_le_mul_of_nonneg_right hCcurv W.scalar_pos.le)
  · intro v
    have hb := W.scalar_gradient_bound hS hd4 (by positivity : 0 ≤ 2 * C2) hregular hmodel v
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCgrad W.scalar_pos.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · exact (W.scalar_left_derivative_bound hS hd4 (by positivity : 0 ≤ 2 * C2) hregular hmodel).trans
      (mul_le_mul_of_nonneg_right hCtime (sq_nonneg _))

theorem exists_windowedModelWitness_canonicalWitness_of_round_model :
    ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 2 →
        ∃ delta0 : ℝ, 0 < delta0 ∧
          ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
            [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
            {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}
            {delta kappa : ℝ} {x : M} {t : ℝ}
            (W : WindowedModelWitness delta kappa S x t), delta ≤ delta0 →
            IsSolutionOn S → Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
            IsShrinkingSphericalSpaceFormFlow (I := I3) W.model →
            Nonempty (CanonicalWitness S eps C1 C2 x t) := by
  let A := 2 * (Real.pi / Real.sqrt (1 / 6)) + 1
  have hA : 1 ≤ A := by
    have hDia : 0 ≤ Real.pi / Real.sqrt (1 / 6) := by positivity
    dsimp only [A]
    linarith
  obtain ⟨C, hC, htransfer⟩ :=
    exists_windowedModelWitness_canonicalWitness_of_model_round_component.{u} hA (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨2 * A, C, (by linarith), hC, ?_⟩
  intro eps heps hepshalf
  obtain ⟨eta, heta, heta1, delta0, hdelta0, hdelta⟩ := htransfer eps heps hepshalf
  refine ⟨delta0, hdelta0, ?_⟩
  intro M _ _ _ _ _ D S delta kappa x t W hd hS hregular hround
  obtain ⟨K0, hK0univ⟩ := exists_canonicalWitness_univ_of_shrinkingSphericalSpaceFormFlow
    W.model hround W.model_scalar_base heta heta1
  obtain ⟨R⟩ := roundComponent_of_shrinkingSphericalSpaceFormFlow W.model hround le_rfl
    W.model.basepoint heta
  let _ : ConnectedSpace W.model.M := W.model_ancient.connected
  have hwhole : K0.domain.carrier = connectedComponent W.model.basepoint := by
    rw [hK0univ, PreconnectedSpace.connectedComponent_eq_univ]
  let K : CanonicalWitness W.model.S eta A 2 W.model.basepoint 0 := {
    K0 with
    alternative := CanonicalAlternative.round hwhole (hK0univ.symm ▸ R)
    volume := by intro hv; cases hv }
  exact hdelta W hd hS hregular K ⟨hwhole, hK0univ.symm ▸ R, rfl⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

section
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

private theorem capTubeHasNeckChart_of_heq
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
    {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}
    {eps eps' C1 C2 alpha : ℝ} {x : M} {t : ℝ}
    {K : CanonicalWitness S eps C1 C2 x t} {K' : CanonicalWitness S eps' C1 C2 x t}
    (heps : eps = eps') (hK : HEq K K') (h : K'.capTubeHasNeckChart alpha) :
    K.capTubeHasNeckChart alpha := by
  cases heps
  rw [eq_of_heq hK]
  exact h

theorem exists_windowed_bufferedCanonical_with_cap_neck_charts_of_round_model
    {alpha : ℝ} (ha : 0 < alpha) (hsmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C delta0 : ℝ, 1 ≤ C ∧ 0 < delta0 ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
        {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}
        {delta kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness delta kappa S x t),
        delta ≤ delta0 → IsSolutionOn S →
        Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
        IsShrinkingSphericalSpaceFormFlow W.model →
          ∃ B : BufferedCanonical S alpha C H x t, B.witness.capTubeHasNeckChart alpha := by
  let A := 2 * (Real.pi / Real.sqrt (1 / 6)) + 1
  have hA : 1 ≤ A := by
    have hnonneg : 0 ≤ Real.pi / Real.sqrt (1 / 6) := by positivity
    dsimp only [A]
    linarith
  obtain ⟨C, hC, htransfer⟩ := exists_windowedModelWitness_canonicalWitness_of_model_round_component.{u}
    hA (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨eta, heta, heta1, delta0, hdelta0, hdelta⟩ :=
    htransfer (alpha / 2) (half_pos ha) (by linarith)
  refine ⟨max (2 * A) C + 1, delta0, by linarith [le_max_right (2 * A) C], hdelta0, ?_⟩
  intro M _ _ _ _ _ D S delta kappa x t W hd hS hregular hround
  obtain ⟨K0, hK0univ⟩ := exists_canonicalWitness_univ_of_shrinkingSphericalSpaceFormFlow
    W.model hround W.model_scalar_base heta heta1
  obtain ⟨R⟩ := roundComponent_of_shrinkingSphericalSpaceFormFlow W.model hround le_rfl
    W.model.basepoint heta
  let _ : ConnectedSpace W.model.M := W.model_ancient.connected
  have hwhole : K0.domain.carrier = connectedComponent W.model.basepoint := by
    rw [hK0univ, PreconnectedSpace.connectedComponent_eq_univ]
  let K : CanonicalWitness W.model.S eta A 2 W.model.basepoint 0 := {
    K0 with alternative := CanonicalAlternative.round hwhole (hK0univ.symm ▸ R)
            volume := by intro hv; cases hv }
  obtain ⟨K'⟩ := hdelta W hd hS hregular K ⟨hwhole, hK0univ.symm ▸ R, rfl⟩
  have hfalse (cap : LocalCap S (alpha / 2) x t K'.domain.carrier)
      (hdepth : ∀ y ∈ cap.tube,
        10000 / Real.sqrt (S.scalar t x) ≤ metricDistance (S.base.metric t) x y) : False := by
    let j : Fin cap.chain.count := ⟨0, cap.chain.count_pos⟩
    let p := (cap.chain.necks j).center
    have hv : cap.tubeMap (p, 0) ∈ cap.tube := by
      rw [← cap.tube_eq]
      exact ⟨(p, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
    have hcontra := localCap_tube_depth_lt_two_mul_comparisonConstant K' cap hdepth hv
    have hsqrt : (1 / 10 : ℝ) < Real.sqrt (1 / 6) := by
      nlinarith [Real.sqrt_nonneg (1 / 6 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    have hratio : Real.pi / Real.sqrt (1 / 6) < 40 := by
      apply (div_lt_iff₀ (by positivity : 0 < Real.sqrt (1 / 6))).mpr
      nlinarith [Real.pi_lt_four]
    dsimp only [A] at hcontra
    linarith
  have hcharts : K'.capTubeHasNeckChart alpha := by
    intro cap depth _
    exact (hfalse cap depth).elim
  obtain ⟨B, htol, hwit⟩ := K'.exists_bufferedCanonical_with_witness
    (H := H) (half_lt_self ha) (fun cap ⟨depth, _⟩ => (hfalse cap depth).elim)
  refine ⟨B, ?_⟩
  have henlarged := hcharts.enlarge_constants
    (show 2 * A ≤ max (2 * A) C + 1 by linarith [le_max_left (2 * A) C])
    (show C ≤ max (2 * A) C + 1 by linarith [le_max_right (2 * A) C])
  exact capTubeHasNeckChart_of_heq htol hwit henlarged


theorem exists_windowed_bufferedCanonical_of_round_model
    {alpha : ℝ} (ha : 0 < alpha) (hsmall : alpha < 1 / 11) (H : ℝ) :
    ∃ C delta0 : ℝ, 1 ≤ C ∧ 0 < delta0 ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
        {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}
        {delta kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness delta kappa S x t),
        delta ≤ delta0 → IsSolutionOn S →
        Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
        IsShrinkingSphericalSpaceFormFlow W.model → Nonempty (BufferedCanonical S alpha C H x t) := by
  obtain ⟨C, delta, hC, hd, hmain⟩ :=
    exists_windowed_bufferedCanonical_with_cap_neck_charts_of_round_model.{u} ha hsmall H
  exact ⟨C, delta, hC, hd, fun W hdelta hS hreg hround =>
    ⟨(hmain W hdelta hS hreg hround).choose⟩⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedRoundCanonical.lean ======
