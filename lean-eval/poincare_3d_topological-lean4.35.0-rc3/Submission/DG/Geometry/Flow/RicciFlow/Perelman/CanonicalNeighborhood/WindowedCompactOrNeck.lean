-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/CompactScalarBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedDistanceComparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedStaticComparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedSpatialNeckTransfer.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniformSpatialNeckCenters.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedCompactOrNeck.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scalar
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Compact
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Compactness.MetricExtension
import Submission.DG.Geometry.Curvature.Bounds.ScalarNorm
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CrossModelDistanceTransfer
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessSpatialBuffer
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StaticRescalingComparison
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedScalarComparison
import Submission.DG.Geometry.Comparison.HopfRinow.Proper
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckLocalTransport
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckImageRadius
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.EscapingSpatialNeckCenters
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckWitnessConversion
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkingCylinderNecks
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalCurvatureTrichotomy
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.OrientedCylinderExclusion
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaFixedCompactness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ScalarPositive

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/CompactScalarBounds.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {L : PointedRiemannianManifold.{u, uE, uH} I} {subseq : ℕ → ℕ}

theorem exists_eventually_scalar_lower_bound_of_compact_positive_limit
    (F : PointedRiemannianConvergenceMaps X L subseq)
    (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    [CompactSpace L.M] (hconn : ∀ i, PreconnectedSpace (X.obj (subseq i)).M)
    (hpositive : ∀ x : L.M, 0 < metricScalarAt L.metric x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x : (X.obj (subseq i)).M,
      c ≤ metricScalarAt (X.obj (subseq i)).metric x := by
  obtain ⟨p, hp, hmin⟩ := isCompact_univ.exists_isMinOn
    ⟨L.basepoint, mem_univ _⟩ (metricScalar_smooth L.metric).continuous.continuousOn
  let c := metricScalarAt L.metric p / 2
  have hc : 0 < c := half_pos (hpositive p)
  obtain ⟨N, hN⟩ := pointedScalar_uniform_on_compact_of_canonical_domains
    C hcanonical univ isCompact_univ c hc
  refine ⟨c, hc, ?_⟩
  have hconnected (i : ℕ) : ConnectedSpace (X.obj (subseq i)).M := by
    let _ : PreconnectedSpace (X.obj (subseq i)).M := hconn i
    let _ : Nonempty (X.obj (subseq i)).M := ⟨(X.obj (subseq i)).basepoint⟩
    exact { toPreconnectedSpace := inferInstance, toNonempty := inferInstance }
  obtain ⟨N0, hN0⟩ := compactLimit_eventually_globalizes F inferInstance hconnected
  filter_upwards [eventually_ge_atTop N0, eventually_ge_atTop N] with i hi hNi
  obtain ⟨_, _, e, he, _, _, _⟩ := hN0 i hi
  intro x
  obtain ⟨y, hy⟩ := e.surjective x
  have hmap : F.map i y = x := (he y).symm.trans hy
  rw [← hmap]
  have herr := (abs_lt.mp ((hN i hNi).2 y (mem_univ _))).1
  have hlow : metricScalarAt L.metric p ≤ metricScalarAt L.metric y := hmin (mem_univ y)
  dsimp only [c] at herr ⊢
  linarith

theorem not_compact_space_of_positive_scalar_limit_of_source_scalar_tendsto_zero
    (F : PointedRiemannianConvergenceMaps X L subseq)
    (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hconn : ∀ i, PreconnectedSpace (X.obj (subseq i)).M)
    (hpositive : ∀ x : L.M, 0 < metricScalarAt L.metric x)
    (x : ∀ i, (X.obj (subseq i)).M)
    (hzero : Tendsto (fun i => metricScalarAt (X.obj (subseq i)).metric (x i))
      atTop (𝓝 0)) :
    ¬ CompactSpace L.M := by
  intro hcompact
  let _ : CompactSpace L.M := hcompact
  obtain ⟨c, hc, hbound⟩ := exists_eventually_scalar_lower_bound_of_compact_positive_limit
    F C hcanonical hconn hpositive
  have hsmall : ∀ᶠ i in atTop, metricScalarAt (X.obj (subseq i)).metric (x i) < c :=
    hzero.eventually (Iio_mem_nhds hc)
  obtain ⟨i, hi, hsmalli⟩ := (hbound.and hsmall).exists
  exact not_lt_of_ge (hi (x i)) hsmalli

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {L : PointedRiemannianManifold.{u, uE, uH} I} {subseq : ℕ → ℕ}

theorem exists_eventually_scalar_bounds_and_bounded_radius_of_compact_positive_limit
    (F : PointedRiemannianConvergenceMaps X L subseq)
    (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    [CompactSpace L.M] [PreconnectedSpace L.M]
    (hconn : ∀ i, PreconnectedSpace (X.obj (subseq i)).M)
    (hpositive : ∀ x : L.M, 0 < metricScalarAt L.metric x) :
    ∃ r c B : ℝ, 0 < r ∧ 0 < c ∧ 0 < B ∧ ∀ᶠ i in atTop,
      CompactSpace (X.obj (subseq i)).M ∧
      ∀ x : (X.obj (subseq i)).M,
        x ∈ riemannianClosedBallOf (X.obj (subseq i)).metric
          (X.obj (subseq i)).basepoint r ∧
        c ≤ metricScalarAt (X.obj (subseq i)).metric x ∧
        metricScalarAt (X.obj (subseq i)).metric x ≤ B := by
  have hcomplete : MetricComplete L := by
    unfold MetricComplete
    infer_instance
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    intro hzero
    have hz := metricScalarAt_eq_zero_of_finrank_eq_zero L.metric hzero L.basepoint
    exact (ne_of_gt (hpositive L.basepoint)) hz⟩
  have hconnected (i : ℕ) : ConnectedSpace (X.obj (subseq i)).M := by
    let _ : PreconnectedSpace (X.obj (subseq i)).M := hconn i
    exact { toPreconnectedSpace := inferInstance, toNonempty := ⟨(X.obj (subseq i)).basepoint⟩ }
  obtain ⟨N, hN⟩ := compactLimit_eventually_globalizes F inferInstance hconnected
  obtain ⟨c, hc, hlow⟩ := exists_eventually_scalar_lower_bound_of_compact_positive_limit
    F C hcanonical hconn hpositive
  obtain ⟨B, hB, hup⟩ := exists_pointed_scalar_bound_on_compact C hcanonical univ isCompact_univ
  have href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    intro i
    rw [hcanonical i]
    exact canonicalSourceData_referenceMetric_eq_limitMetric F i
  obtain ⟨r, hr, hcapture⟩ := F.exists_eventually_image_compact_subset_ball
    C href hcomplete (K := univ) isCompact_univ
  refine ⟨r, c, B, hr, hc, hB, ?_⟩
  filter_upwards [eventually_ge_atTop N, hlow, hup, hcapture] with i hi hl hu hcap
  obtain ⟨_, _, e, he, _, _, hcompact⟩ := hN i hi
  refine ⟨hcompact, ?_⟩
  intro x
  obtain ⟨y, hy⟩ := e.surjective x
  have hxy : F.map i y = x := (he y).symm.trans hy
  refine ⟨?_, hl x, ?_⟩
  · exact hxy ▸ hcap.2 ⟨y, mem_univ y, rfl⟩
  · rw [← hxy]
    exact (le_abs_self _).trans (hu.2 y (mem_univ y))

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/CompactScalarBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedDistanceComparison.lean ======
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
  [IsManifold I3 ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}

theorem WindowedModelWitness.metricDistance_bounds_on_model_ball
    {delta kappa rho : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness delta kappa S x t)
    (hdelta : delta ≤ 1 / 4) (hrho : 0 ≤ rho) (hbuffer : 8 * rho ≤ modelRadius delta) :
    ∀ a ∈ riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint rho,
      ∀ b ∈ riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint rho,
        Real.sqrt (1 - delta) * metricDistance (W.model.S.base.metric 0) a b ≤
            Real.sqrt (S.scalar t x) * metricDistance (S.base.metric t) (W.embedding a) (W.embedding b) ∧
          Real.sqrt (S.scalar t x) * metricDistance (S.base.metric t) (W.embedding a) (W.embedding b) ≤
            Real.sqrt (1 + delta) * metricDistance (W.model.S.base.metric 0) a b := by
  let _ : IsManifold I3 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hR : 0 < modelRadius delta := inv_pos.mpr (Real.sqrt_pos.mpr W.eps_pos)
  have hcomplete : RiemannianMetricComplete (W.model.S.base.metric 0) :=
    ⟨MetricComplete.complete (W.model.atTime 0) (W.model_ancient.complete 0 (by simp))⟩
  have hcpt := RiemannianMetricComplete.closedEBall_isCompact hcomplete W.model.basepoint
    (modelRadius delta)
  have hsource : riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint
      (modelRadius delta) ⊆ W.embedding.source :=
    (riemannianClosedBallOf_mono _ _ (le_add_of_nonneg_right zero_le_one)).trans W.buffered_ball
  have ht0 : (0 : ℝ) ∈ Icc (-modelDepth delta) 0 :=
    ⟨neg_nonpos.mpr (inv_nonneg.mpr W.eps_pos.le), le_rfl⟩
  have hequiv : ∀ y ∈ riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint
      (modelRadius delta), ∀ v : TangentSpace I3 y,
      (1 - delta) * (W.model.S.base.metric 0).inner y v v ≤
          (rescaledMetric S t (S.scalar t x) W.scalar_pos 0).inner (W.embedding y)
            (mfderiv I3 I3 W.embedding y v) (mfderiv I3 I3 W.embedding y v) ∧
        (rescaledMetric S t (S.scalar t x) W.scalar_pos 0).inner (W.embedding y)
            (mfderiv I3 I3 W.embedding y v) (mfderiv I3 I3 W.embedding y v) ≤
          (1 + delta) * (W.model.S.base.metric 0).inner y v v := by
    intro y hy v
    have hh := W.comparison.equivalence 0 ht0 y hy v
    rw [W.comparison.pullback_eq 0 y hy (fun _ => v)] at hh
    exact hh
  have hlower : (3 : ℝ) / 4 ≤ Real.sqrt (1 - delta) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    nlinarith
  have hupper : Real.sqrt (1 + delta) ≤ (3 : ℝ) / 2 := by
    apply (Real.sqrt_le_iff).mpr
    constructor <;> nlinarith
  have hroom : Real.sqrt (1 + delta) * (3 * rho) <
      Real.sqrt (1 - delta) * modelRadius delta := by
    have hlo := mul_le_mul_of_nonneg_right hlower hR.le
    have hup := mul_le_mul_of_nonneg_right hupper (by positivity : 0 ≤ 3 * rho)
    nlinarith
  have hh := crossModel_metricDistance_transfer (W.model.S.base.metric 0)
    (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) W.embedding W.model.basepoint
    hR W.eps_pos.le W.eps_lt_one hrho hcpt hsource hequiv hroom
  simpa only [rescaledMetric, parabolicTime_zero, metricDistance, edistOf_scale,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg (S.scalar t x))] using hh

theorem WindowedModelWitness.metricDistance_ge_on_image
    {delta kappa rho H : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness delta kappa S x t)
    (hdelta : delta ≤ 1 / 4) (hrho : 0 ≤ rho) (hbuffer : 8 * rho ≤ modelRadius delta)
    {A : Set W.model.M}
    (hA : A ⊆ riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint rho)
    (hfar : ∀ y ∈ A, 2 * H ≤ metricDistance (W.model.S.base.metric 0) W.model.basepoint y) :
    ∀ y ∈ W.embedding '' A,
      H / Real.sqrt (S.scalar t x) ≤ metricDistance (S.base.metric t) x y := by
  rintro _ ⟨y, hy, rfl⟩
  have hp : W.model.basepoint ∈ riemannianClosedBallOf (W.model.S.base.metric 0)
      W.model.basepoint rho := by
    change riemannianEDistOf (W.model.S.base.metric 0) W.model.basepoint W.model.basepoint ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  have hh := (W.metricDistance_bounds_on_model_ball hdelta hrho hbuffer
    W.model.basepoint hp y (hA hy)).1
  rw [W.base_map] at hh
  have hhalf : (1 : ℝ) / 2 ≤ Real.sqrt (1 - delta) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    nlinarith
  have hdist : 0 ≤ metricDistance (W.model.S.base.metric 0) W.model.basepoint y :=
    ENNReal.toReal_nonneg
  have hmul := mul_le_mul_of_nonneg_right hhalf hdist
  have hbound : H ≤ Real.sqrt (S.scalar t x) * metricDistance (S.base.metric t) x (W.embedding y) := by
    linarith [hfar y hy]
  exact (div_le_iff₀ (Real.sqrt_pos.mpr W.scalar_pos)).mpr (by
    simpa only [mul_comm] using hbound)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedDistanceComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedStaticComparison.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}

private theorem static_rescaling_weight_bound {K q c delta : ℝ} (hK : 1 ≤ K)
    (hq : K⁻¹ ≤ q) (hc0 : 0 ≤ c) (hc : c ≤ 2 * K) (hdelta : 0 ≤ delta)
    (hnear : |c - q| ≤ 243 * (1 + 3 * K) * delta) {a n : ℕ} (ha : a ≤ n) :
    Real.sqrt (q⁻¹ ^ (a + 2)) * c * delta + |c / q - 1| * Real.sqrt 3 ≤
      (2 * K * K ^ (n + 2) + 243 * (1 + 3 * K) * K * Real.sqrt 3) * delta := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hq0 : 0 < q := (inv_pos.mpr hK0).trans_le hq
  have hi : q⁻¹ ≤ K := by
    have hh := inv_anti₀ (inv_pos.mpr hK0) hq
    simpa only [inv_inv] using hh
  have hpow : q⁻¹ ^ (a + 2) ≤ K ^ (n + 2) :=
    (pow_le_pow_left₀ (inv_nonneg.mpr hq0.le) hi _).trans
      (pow_le_pow_right₀ hK (by omega))
  have hroot : Real.sqrt (q⁻¹ ^ (a + 2)) ≤ K ^ (n + 2) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨pow_nonneg hK0.le _, ?_⟩
    nlinarith [one_le_pow₀ hK (n := n + 2)]
  have hratio : |c / q - 1| ≤ 243 * (1 + 3 * K) * delta * K := by
    have heq : c / q - 1 = (c - q) * q⁻¹ := by field_simp
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hq0)]
    exact mul_le_mul hnear hi (inv_nonneg.mpr hq0.le) (by positivity)
  calc
    _ ≤ (K ^ (n + 2) * (2 * K)) * delta +
        (243 * (1 + 3 * K) * delta * K) * Real.sqrt 3 :=
      add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul hroot hc hc0 (by positivity)) hdelta)
        (mul_le_mul_of_nonneg_right hratio (Real.sqrt_nonneg _))
    _ = _ := by ring

theorem WindowedModelWitness.exists_source_scalar_normalized_spatial_comparison_of_curvature_bounds
    {delta kappa K : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t) (hK : 1 ≤ K)
    (hsmall : 486 * K * (1 + 3 * K) * delta ≤ 1)
    {y : W.model.M}
    (hy : y ∈ riemannianClosedBallOf (W.model.S.base.metric 0)
      W.model.basepoint (modelRadius delta))
    (hq : K⁻¹ ≤ W.model.S.scalar 0 y ∧ W.model.S.scalar 0 y ≤ K)
    (hrm : W.model.rmNormSq 0 y ≤ K ^ 2)
    (n : ℕ) (hn : n ≤ modelOrder delta) :
    ∃ hq0 : 0 < W.model.S.scalar 0 y, ∃ hR : 0 < S.scalar t (W.embedding y),
      |S.scalar t (W.embedding y) / (S.scalar t x * W.model.S.scalar 0 y) - 1| ≤
          243 * K * (1 + 3 * K) * delta ∧
      (2 * K)⁻¹ * S.scalar t x ≤ S.scalar t (W.embedding y) ∧
      S.scalar t (W.embedding y) ≤ (2 * K) * S.scalar t x ∧
      Nonempty (MetricComparisonOn
        (fun _ => scaleMetric (W.model.S.scalar 0 y) hq0 (W.model.S.base.metric 0))
        (fun _ => scaleMetric (S.scalar t (W.embedding y)) hR (S.base.metric t)) W.embedding
        (riemannianClosedBallOf (W.model.S.base.metric 0)
          W.model.basepoint (modelRadius delta)) {0} n
        ((2 * K * K ^ (n + 2) +
          243 * (1 + 3 * K) * K * Real.sqrt 3) * delta)) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hfactor : (4 : ℝ) ≤ K * (1 + 3 * K) := by
    nlinarith [sq_nonneg (K - 1)]
  have hscaled := mul_le_mul_of_nonneg_right hfactor W.eps_pos.le
  have hdelta : delta ≤ 1 / 4 := by nlinarith [hsmall]
  have hq0 : 0 < W.model.S.scalar 0 y := (inv_pos.mpr hK0).trans_le hq.1
  have ht0 : (0 : ℝ) ∈ Icc (-modelDepth delta) 0 :=
    ⟨neg_nonpos.mpr (inv_nonneg.mpr W.eps_pos.le), le_rfl⟩
  have hcomp := W.scalar_sub_le_of_model_curvature_bound hK0.le ht0 hy hrm
  let c := S.scalar t (W.embedding y) / S.scalar t x
  have hnorm : metricScalarAt (rescaledMetric S t (S.scalar t x) W.scalar_pos 0)
      (W.embedding y) = c := by
    simp only [rescaledMetric, parabolicTime, zero_div, add_zero, metricScalarAt_scaleMetric,
      SolutionOn.scalar, SolutionFamily.scalar]
    change (S.scalar t x)⁻¹ * S.scalar t (W.embedding y) = c
    dsimp only [c]
    rw [div_eq_mul_inv, mul_comm]
  rw [hnorm] at hcomp
  have hcoef := scalarComparisonC_le (n := 3) W.eps_pos.le hdelta
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hK0.le)
  norm_num only [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_mul, Nat.cast_add] at hcoef
  have hnear : |c - W.model.S.scalar 0 y| ≤ 243 * (1 + 3 * K) * delta := by
    exact hcomp.trans (by nlinarith [hcoef])
  have hprod : 1 ≤ K * W.model.S.scalar 0 y := by
    have hh := mul_le_mul_of_nonneg_left hq.1 hK0.le
    rwa [mul_inv_cancel₀ hK0.ne'] at hh
  have hratio : |S.scalar t (W.embedding y) / (S.scalar t x * W.model.S.scalar 0 y) - 1| ≤
      243 * K * (1 + 3 * K) * delta := by
    have heq : S.scalar t (W.embedding y) / (S.scalar t x * W.model.S.scalar 0 y) - 1 =
        (c - W.model.S.scalar 0 y) / W.model.S.scalar 0 y := by
      dsimp only [c]
      field_simp [W.scalar_pos.ne', hq0.ne']
    rw [heq, abs_div, abs_of_pos hq0]
    apply (div_le_iff₀ hq0).mpr
    calc
      _ ≤ 243 * (1 + 3 * K) * delta := hnear
      _ ≤ (243 * (1 + 3 * K) * delta) * (K * W.model.S.scalar 0 y) :=
        le_mul_of_one_le_right (mul_nonneg (by positivity) W.eps_pos.le) hprod
      _ = _ := by ring
  have hden : 0 < S.scalar t x * W.model.S.scalar 0 y := mul_pos W.scalar_pos hq0
  have hhalf : |S.scalar t (W.embedding y) / (S.scalar t x * W.model.S.scalar 0 y) - 1| ≤
      1 / 2 := hratio.trans (by nlinarith [hsmall])
  have habs := abs_le.mp hhalf
  have hlo : (1 : ℝ) / 2 ≤ S.scalar t (W.embedding y) /
      (S.scalar t x * W.model.S.scalar 0 y) := by linarith
  have hhi : S.scalar t (W.embedding y) / (S.scalar t x * W.model.S.scalar 0 y) ≤ 2 := by
    linarith
  have hlower := (le_div_iff₀ hden).mp hlo
  have hupper := (div_le_iff₀ hden).mp hhi
  have hmodelLower := mul_le_mul_of_nonneg_left hq.1 W.scalar_pos.le
  have hmodelUpper := mul_le_mul_of_nonneg_left hq.2 W.scalar_pos.le
  have hinv : K⁻¹ = 2 * (2 * K)⁻¹ := by field_simp
  rw [hinv] at hmodelLower
  have hsource : (2 * K)⁻¹ * S.scalar t x ≤ S.scalar t (W.embedding y) ∧
      S.scalar t (W.embedding y) ≤ (2 * K) * S.scalar t x := by
    constructor <;> nlinarith
  have hR : 0 < S.scalar t (W.embedding y) :=
    (mul_pos (inv_pos.mpr (mul_pos (by norm_num) hK0)) W.scalar_pos).trans_le hsource.1
  have hc : 0 < c := div_pos hR W.scalar_pos
  have hcupper : c ≤ 2 * K := (div_le_iff₀ W.scalar_pos).mpr hsource.2
  let C := W.comparison.mono (subset_refl _) hn le_rfl
  let C' := C.staticRescale
    (delta := (2 * K * K ^ (n + 2) + 243 * (1 + 3 * K) * K * Real.sqrt 3) * delta)
    ht0 (W.model.S.scalar 0 y) c hq0 hc
    (mul_nonneg (by positivity) W.eps_pos.le) (fun a ha => by
      simpa only [show Module.finrank ℝ ThreeSpace = 3 from by simp [ThreeSpace],
        Nat.cast_ofNat] using static_rescaling_weight_bound hK
          hq.1 hc.le hcupper W.eps_pos.le hnear ha)
  have heq : scaleMetric c hc (rescaledMetric S t (S.scalar t x) W.scalar_pos 0) =
      scaleMetric (S.scalar t (W.embedding y)) hR (S.base.metric t) := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    simp only [scaleMetric_inner, rescaledMetric, parabolicTime, zero_div, add_zero]
    dsimp only [c]
    field_simp [W.scalar_pos.ne']
    exact mul_div_cancel_left₀ _ W.scalar_pos.ne'
  refine ⟨hq0, hR, hratio, hsource.1, hsource.2, ?_⟩
  rw [← heq]
  exact ⟨C'⟩


theorem WindowedModelWitness.exists_source_scalar_normalized_spatial_comparison
    {delta kappa eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t)
    (K : CanonicalWitness W.model.S eps C1 C2 W.model.basepoint 0)
    (hdelta : delta ≤ 1 / 4) (hbuffer : 2 * C1 ≤ modelRadius delta)
    (hsmall : 486 * C2 * (1 + 3 * C2) * delta ≤ 1)
    {y : W.model.M} (hy : y ∈ K.domain.carrier)
    (n : ℕ) (hn : n ≤ modelOrder delta) :
    ∃ hq : 0 < W.model.S.scalar 0 y, ∃ hR : 0 < S.scalar t (W.embedding y),
      Nonempty (MetricComparisonOn
        (fun _ => scaleMetric (W.model.S.scalar 0 y) hq (W.model.S.base.metric 0))
        (fun _ => scaleMetric (S.scalar t (W.embedding y)) hR (S.base.metric t)) W.embedding
        (riemannianClosedBallOf (W.model.S.base.metric 0)
          W.model.basepoint (modelRadius delta)) {0} n
        ((2 * C2 * C2 ^ (n + 2) +
          243 * (1 + 3 * C2) * C2 * Real.sqrt 3) * delta)) := by
  have hbase : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
  have hq := K.scalar_bounds y hy
  rw [hbase, mul_one, mul_one] at hq
  have hrm : W.model.rmNormSq 0 y ≤ C2 ^ 2 := by
    have hb := K.rm_bound y hy
    rw [hbase, mul_one] at hb
    change Real.sqrt (W.model.rmNormSq 0 y) ≤ C2 at hb
    have heq := Real.sq_sqrt (pointedFlow_rmNormSq_nonneg W.model 0 y)
    nlinarith [Real.sqrt_nonneg (W.model.rmNormSq 0 y)]
  have hC2 : 0 < C2 := zero_lt_one.trans_le K.one_le_comparison_constant
  have hsource := W.scalar_bounds_on_canonical_domain K hdelta hbuffer hsmall hy
  have hR : 0 < S.scalar t (W.embedding y) :=
    (mul_pos (inv_pos.mpr (mul_pos (by norm_num) hC2)) W.scalar_pos).trans_le hsource.1
  obtain ⟨hq0, hR0, _, _, _, hcomparison⟩ :=
    W.exists_source_scalar_normalized_spatial_comparison_of_curvature_bounds
      K.one_le_comparison_constant hsmall
      (W.canonical_domain_subset_comparison_ball K hbuffer hy) hq hrm n hn
  exact ⟨hq0, hR, hcomparison⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}

theorem WindowedModelWitness.scalar_le_of_bounded_model
    {delta kappa K rho : ℝ} {x z : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t) (hK : 1 ≤ K)
    (hsmall : 486 * K * (1 + 3 * K) * delta ≤ 1)
    (hradius : rho ≤ modelRadius delta)
    (hmodel : ∀ y : W.model.M,
      y ∈ riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint rho ∧
      K⁻¹ ≤ W.model.S.scalar 0 y ∧ W.model.S.scalar 0 y ≤ K ∧
      W.model.rmNormSq 0 y ≤ K ^ 2) :
    S.scalar t x ≤ (2 * K) * S.scalar t z := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hcomplete : RiemannianMetricComplete (W.model.S.base.metric 0) :=
    ⟨W.model_ancient.complete 0 (by simp)⟩
  have hballcompact := hcomplete.closedEBall_isCompact W.model.basepoint rho
  have hcompact : IsCompact (univ : Set W.model.M) :=
    hballcompact.of_isClosed_subset isClosed_univ (fun y _ => (hmodel y).1)
  have hsource : W.embedding.source = univ := by
    apply eq_univ_of_forall
    intro y
    exact W.buffered_ball (riemannianClosedBallOf_mono _ _
      (hradius.trans (le_add_of_nonneg_right zero_le_one)) (hmodel y).1)
  have htarget : W.embedding.target = univ :=
    KappaSolutions.partialDiffeomorph_target_eq_univ_of_compact_source W.embedding
      (hsource.symm ▸ hcompact) ⟨W.model.basepoint, hsource.symm ▸ mem_univ _⟩
  let y := W.embedding.symm z
  have hy : y ∈ W.embedding.source := W.embedding.map_target (htarget.symm ▸ mem_univ z)
  have hyz : W.embedding y = z := W.embedding.right_inv (htarget.symm ▸ mem_univ z)
  obtain ⟨hq, hR, hratio, hlo, hhi, hcmp⟩ :=
    W.exists_source_scalar_normalized_spatial_comparison_of_curvature_bounds
      hK hsmall (riemannianClosedBallOf_mono _ _ hradius (hmodel y).1)
      ⟨(hmodel y).2.1, (hmodel y).2.2.1⟩ (hmodel y).2.2.2 0 (Nat.zero_le _)
  rw [hyz] at hlo
  have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2 * K)
  have hKpos : 0 < 2 * K := by linarith
  simpa only [← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul] using hmul

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedStaticComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedSpatialNeckTransfer.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem exists_windowed_spatial_neck_transfer_threshold {alpha C1 C2 : ℝ}
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11) (hC1 : 0 ≤ C1) (hC2 : 1 ≤ C2) :
    ∃ delta₀ : ℝ, 0 < delta₀ ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : RealTimeInterval) (S : SolutionOn (I := I3) (M := M) D)
        (delta kappa eps : ℝ) (x : M) (t : ℝ)
        (W : WindowedModelWitness delta kappa S x t),
        delta ≤ delta₀ →
        ∀ K : CanonicalWitness W.model.S eps C1 C2 W.model.basepoint 0,
        ∀ y ∈ K.domain.carrier,
        ∀ nk : SpatialNeck (W.model.S.base.metric 0) (neckModelTolerance alpha) y,
          (∀ z ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹,
            nk.map z ∈ riemannianClosedBallOf (W.model.S.base.metric 0)
              W.model.basepoint (modelRadius delta)) →
          ∃ nk' : SpatialNeck (S.base.metric t) (2 * alpha) (W.embedding y),
            nk'.map = partialDiffeomorphTransMixed nk.map W.embedding := by
  let n := ⌈(2 * alpha)⁻¹⌉₊
  let B := 2 * C2 * C2 ^ (n + 2) + 243 * (1 + 3 * C2) * C2 * Real.sqrt 3
  let F := 486 * C2 * (1 + 3 * C2)
  have hC2pos : 0 < C2 := zero_lt_one.trans_le hC2
  have hB : 0 < B := by dsimp only [B]; positivity
  have hF : 0 < F := by dsimp only [F]; positivity
  have hR : 0 < 2 * C1 + 1 := by positivity
  let delta₀ := min ((2 * C1 + 1)⁻¹ ^ 2)
    (min (2 * alpha) (min (1 / 4) (min F⁻¹ (neckSourceTolerance alpha / B))))
  have hd0 : 0 < delta₀ := lt_min (sq_pos_of_pos (inv_pos.mpr hR))
    (lt_min (by positivity) (lt_min (by norm_num)
      (lt_min (inv_pos.mpr hF) (div_pos (neckSourceTolerance_pos ha) hB))))
  refine ⟨delta₀, hd0, ?_⟩
  intro M _ _ _ _ _ D S delta kappa eps x t W hd K y hy nk houter
  have hdR : delta ≤ (2 * C1 + 1)⁻¹ ^ 2 := hd.trans (min_le_left _ _)
  have hdrest := hd.trans (min_le_right _ _)
  have hdalpha : delta ≤ 2 * alpha := hdrest.trans (min_le_left _ _)
  have hdrest' := hdrest.trans (min_le_right _ _)
  have hdquarter : delta ≤ 1 / 4 := hdrest'.trans (min_le_left _ _)
  have hdrest'' := hdrest'.trans (min_le_right _ _)
  have hdF : delta ≤ F⁻¹ := hdrest''.trans (min_le_left _ _)
  have hdB : delta ≤ neckSourceTolerance alpha / B := hdrest''.trans (min_le_right _ _)
  have hbuffer : 2 * C1 ≤ modelRadius delta := by
    have hh := modelRadius_anti W.eps_pos hdR
    have heq : modelRadius ((2 * C1 + 1)⁻¹ ^ 2) = 2 * C1 + 1 := by
      rw [modelRadius, Real.sqrt_sq (inv_nonneg.mpr hR.le), inv_inv]
    rw [heq] at hh
    linarith
  have hord : n ≤ modelOrder delta := by
    have hh := Nat.ceil_le_ceil (inv_anti₀ W.eps_pos hdalpha)
    exact hh.trans (Nat.le_add_right _ 1)
  have hscalar : 486 * C2 * (1 + 3 * C2) * delta ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hdF hF.le
    rw [mul_inv_cancel₀ hF.ne'] at hh
    exact hh
  have hbudget : B * delta ≤ neckSourceTolerance alpha := by
    have hh := (le_div_iff₀ hB).mp hdB
    simpa only [mul_comm] using hh
  obtain ⟨hq, hQ, ⟨C⟩⟩ := W.exists_source_scalar_normalized_spatial_comparison
    K hdquarter hbuffer hscalar hy n hord
  exact nk.exists_transport_of_local_comparisons hQ W.embedding C ha hsmall
    (mul_nonneg hB.le W.eps_pos.le) hbudget le_rfl rfl houter
    ((riemannianClosedBallOf_mono (W.model.S.base.metric 0) W.model.basepoint
      (by linarith : modelRadius delta ≤ modelRadius delta + 1)).trans W.buffered_ball)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem exists_windowed_spatial_neck_center_transfer_threshold
    {alpha rho K : ℝ} (ha : 0 < alpha) (hsmall : alpha < 1 / 32)
    (hrho : 0 ≤ rho) (hK : 1 ≤ K) :
    ∃ delta0 : ℝ, 0 < delta0 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : RealTimeInterval) (S : SolutionOn (I := I3) (M := M) D)
        (delta kappa : ℝ) (x : M) (t : ℝ)
        (W : WindowedModelWitness delta kappa S x t),
        delta ≤ delta0 → ∀ y : W.model.M,
        y ∈ riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint rho →
        K⁻¹ ≤ W.model.S.scalar 0 y → W.model.S.scalar 0 y ≤ K →
        W.model.rmNormSq 0 y ≤ K ^ 2 →
        ∀ nk : SpatialNeck (W.model.S.base.metric 0) (neckModelTolerance alpha) y,
          ∃ nk' : SpatialNeck (S.base.metric t) (2 * alpha) (W.embedding y),
            nk'.map = partialDiffeomorphTransMixed nk.map W.embedding ∧
            (2 * K)⁻¹ * S.scalar t x ≤ S.scalar t (W.embedding y) ∧
            S.scalar t (W.embedding y) ≤ (2 * K) * S.scalar t x ∧
            Real.sqrt (S.scalar t x) * metricDistance (S.base.metric t) x (W.embedding y) ≤
              2 * rho := by
  have hba : neckModelTolerance alpha < alpha :=
    (neckModelTolerance_le_smallness alpha).trans_lt
      (backgroundJetSmallness_ceil_lt_self _ ha hsmall)
  obtain ⟨R, hR, hneck⟩ := exists_uniform_spatial_neck_image_radius
    (neckModelTolerance_pos ha) hba
  let n := ⌈(2 * alpha)⁻¹⌉₊
  let B := 2 * K * K ^ (n + 2) + 243 * (1 + 3 * K) * K * Real.sqrt 3
  let A := 486 * K * (1 + 3 * K)
  let L := max (rho + R * Real.sqrt K) (8 * rho) + 1
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  let delta0 := min (L⁻¹ ^ 2)
    (min (2 * alpha) (min (1 / 4) (min A⁻¹ (neckSourceTolerance alpha / B))))
  refine ⟨delta0, lt_min (sq_pos_of_pos (inv_pos.mpr hL))
    (lt_min (by positivity) (lt_min (by norm_num)
      (lt_min (inv_pos.mpr hA) (div_pos (neckSourceTolerance_pos ha) hB)))), ?_⟩
  intro M _ _ _ _ _ D S delta kappa x t W hd y hy hqlo hqhi hrm nk
  have hdL : delta ≤ L⁻¹ ^ 2 := hd.trans (min_le_left _ _)
  have hrest := hd.trans (min_le_right _ _)
  have hdalpha : delta ≤ 2 * alpha := hrest.trans (min_le_left _ _)
  have hrest' := hrest.trans (min_le_right _ _)
  have hdquarter : delta ≤ 1 / 4 := hrest'.trans (min_le_left _ _)
  have hrest'' := hrest'.trans (min_le_right _ _)
  have hdA : delta ≤ A⁻¹ := hrest''.trans (min_le_left _ _)
  have hdB : delta ≤ neckSourceTolerance alpha / B := hrest''.trans (min_le_right _ _)
  have hLbuffer : L ≤ modelRadius delta := by
    have hh := modelRadius_anti W.eps_pos hdL
    have heq : modelRadius (L⁻¹ ^ 2) = L := by
      rw [modelRadius, Real.sqrt_sq (inv_nonneg.mpr hL.le), inv_inv]
    rwa [heq] at hh
  have houterbuffer : rho + R * Real.sqrt K ≤ modelRadius delta :=
    (le_trans (le_max_left _ _) (by dsimp [L]; linarith)).trans hLbuffer
  have hdistbuffer : 8 * rho ≤ modelRadius delta :=
    (le_trans (le_max_right _ _) (by dsimp [L]; linarith)).trans hLbuffer
  have hyrad : rho ≤ modelRadius delta := by nlinarith [houterbuffer, mul_nonneg hR.le (Real.sqrt_nonneg K)]
  have hynorm := riemannianClosedBallOf_mono _ _ hyrad hy
  have hn : n ≤ modelOrder delta :=
    (Nat.ceil_le_ceil (inv_anti₀ W.eps_pos hdalpha)).trans (Nat.le_add_right _ 1)
  have hscalar : 486 * K * (1 + 3 * K) * delta ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hdA hA.le
    rwa [mul_inv_cancel₀ hA.ne'] at hh
  have hbudget : B * delta ≤ neckSourceTolerance alpha := by
    have hh := (le_div_iff₀ hB).mp hdB
    simpa only [mul_comm] using hh
  obtain ⟨hq, hQ, hratio, hlo, hhi, ⟨cmp⟩⟩ :=
    W.exists_source_scalar_normalized_spatial_comparison_of_curvature_bounds hK
      hscalar hynorm ⟨hqlo, hqhi⟩ hrm n hn
  have hqinv : (W.model.S.scalar 0 y)⁻¹ ≤ K := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hKpos) hqlo
  have hratioR : R / Real.sqrt (W.model.S.scalar 0 y) ≤ R * Real.sqrt K := by
    simpa only [div_eq_mul_inv, Real.sqrt_inv] using
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hqinv) hR.le
  have houter : ∀ z ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹,
      nk.map z ∈ riemannianClosedBallOf (W.model.S.base.metric 0)
        W.model.basepoint (modelRadius delta) := by
    intro z hz
    have hscale := riemannianClosedBallOf_scaleMetric (W.model.S.scalar 0 y) nk.Q_pos
      (W.model.S.base.metric 0) y (R / Real.sqrt (W.model.S.scalar 0 y))
    have hcancel : Real.sqrt (W.model.S.scalar 0 y) *
        (R / Real.sqrt (W.model.S.scalar 0 y)) = R := by
      field_simp [(Real.sqrt_pos.mpr nk.Q_pos).ne']
    rw [hcancel] at hscale
    have hn : nk.map z ∈ riemannianClosedBallOf
        (scaleMetric (W.model.S.scalar 0 y) nk.Q_pos (W.model.S.base.metric 0)) y R :=
      hneck W.model.M (W.model.S.base.metric 0) y nk z hz
    rw [hscale] at hn
    have hnear := hn.trans (ENNReal.ofReal_le_ofReal hratioR)
    have htri := (riemannianEDistOf_triangle (W.model.S.base.metric 0)
      W.model.basepoint y (nk.map z)).trans (add_le_add hy hnear)
    rw [← ENNReal.ofReal_add hrho (mul_nonneg hR.le (Real.sqrt_nonneg K))] at htri
    exact htri.trans (ENNReal.ofReal_le_ofReal houterbuffer)
  obtain ⟨nk', hmap⟩ := nk.exists_transport_of_local_comparisons hQ W.embedding cmp
    ha (by linarith) (mul_nonneg hB.le W.eps_pos.le) hbudget le_rfl rfl houter
    ((riemannianClosedBallOf_mono _ _ (le_add_of_nonneg_right zero_le_one)).trans W.buffered_ball)
  refine ⟨nk', hmap, hlo, hhi, ?_⟩
  have hp : W.model.basepoint ∈ riemannianClosedBallOf (W.model.S.base.metric 0)
      W.model.basepoint rho := by
    change riemannianEDistOf _ _ _ ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  have hdistance := (W.metricDistance_bounds_on_model_ball hdquarter hrho hdistbuffer
    W.model.basepoint hp y hy).2
  rw [W.base_map] at hdistance
  have hyreal : metricDistance (W.model.S.base.metric 0) W.model.basepoint y ≤ rho :=
    ENNReal.toReal_le_of_le_ofReal hrho hy
  have hsqrt : Real.sqrt (1 + delta) ≤ 2 := by
    apply (Real.sqrt_le_iff).mpr
    constructor <;> linarith
  exact hdistance.trans ((mul_le_mul hsqrt hyreal ENNReal.toReal_nonneg
    (by norm_num : (0 : ℝ) ≤ 2)))

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedSpatialNeckTransfer.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniformSpatialNeckCenters.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_spatial_neck_of_noncompact_ancient_oriented_pointed_limit
    {X : PointedRiemannianSeq.{u, 0, 0} I3}
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hbase : PointedFlowScalarAtBase F 1)
    (hnoncompact : NoncompactSpace F.M) {subseq : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps X (F.atTime 0) subseq)
    (orient : ∀ i, TangentOrientationSection (X.obj i).M)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hsmall : epsilon < 1 / 11) :
    ∃ p : F.M, Nonempty (SpatialNeck (F.S.base.metric 0) epsilon p) := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  rcases (xor_iff_or_and_not_and _ _).mp
      (ancientKappa_three_dimensional_split_branch F hF hdim) with ⟨hbranch, _⟩
  rcases hbranch with hpositive | ⟨C, hmodel⟩
  · have hsec : HasPositiveSectionalCurvature (F.S.base.metric 0) :=
      (hasPositiveSectionalCurvature_iff_forall_curvatureOperatorPositiveAt
        (F.S.base.metric 0) hdim).mpr (hpositive 0 le_rfl)
    obtain ⟨mark, centers, necks, _, _⟩ :=
      ancient_kappa_three_exists_escaping_spatial_neck_centers_of_positive_sectional
        F hF hnoncompact hsec F.basepoint hepsilon
    obtain ⟨W⟩ := necks 0
    obtain ⟨nk, _⟩ := W.exists_spatialNeck hepsilon hsmall le_rfl
    exact ⟨centers 0, ⟨nk⟩⟩
  · rcases hmodel with htrivial | hantipodal | hdiagonal
    · obtain ⟨mark, d, hmarked, hmetric, hnecks⟩ :=
        exists_strongNeck_of_shrinkingCylinderCover_trivialModel F C htrivial hbase
      obtain ⟨nk, _, _⟩ := hnecks epsilon hepsilon hsmall
      exact ⟨F.basepoint, ⟨nk.toSpatialNeck⟩⟩
    · obtain ⟨d, hd⟩ := hantipodal.1
      exact (pointedLimit_not_antipodalProduct_diffeomorph Phi orient ⟨d⟩).elim
    · exact exists_spatialNeck_of_shrinkingCylinderCover_diagonalModel
        F C hdiagonal hbase hepsilon hsmall

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_comparable_spatial_neck_centers_of_noncompact_ancient_oriented_pointed_limit
    {X : PointedRiemannianSeq.{u, 0, 0} I3}
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hbase : PointedFlowScalarAtBase F 1)
    (hnoncompact : NoncompactSpace F.M)
    {subseq : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps X (F.atTime 0) subseq)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (orient : ∀ i, TangentOrientationSection (X.obj i).M)
    {alpha : ℝ} (ha : 0 < alpha) (hsmall : alpha < 1 / 32) :
    ∃ (p : F.M) (r c B : ℝ), 0 < r ∧ 0 < c ∧ 0 < B ∧
      ∀ᶠ i in atTop,
        Phi.map i p ∈ riemannianClosedBallOf (X.obj (subseq i)).metric
          (X.obj (subseq i)).basepoint r ∧
        c ≤ metricScalarAt (X.obj (subseq i)).metric (Phi.map i p) ∧
        metricScalarAt (X.obj (subseq i)).metric (Phi.map i p) ≤ B ∧
        Nonempty (SpatialNeck (X.obj (subseq i)).metric (2 * alpha) (Phi.map i p)) := by
  have htol : neckModelTolerance alpha < 1 / 11 :=
    (neckModelTolerance_le alpha).trans_lt (by linarith)
  obtain ⟨p, ⟨nk⟩⟩ := exists_spatial_neck_of_noncompact_ancient_oriented_pointed_limit
    F hF hbase hnoncompact Phi orient (neckModelTolerance_pos ha) htol
  let _ : PreconnectedSpace (F.atTime 0).M := hF.connected.toPreconnectedSpace
  have hcomplete : MetricComplete (F.atTime 0) := hF.complete 0 (by simp)
  have href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    intro i
    rw [hcanonical i]
    exact canonicalSourceData_referenceMetric_eq_limitMetric Phi i
  obtain ⟨r, hr, hcapture⟩ := Phi.exists_eventually_image_compact_subset_ball
    C href hcomplete (K := {p}) isCompact_singleton
  let q := metricScalarAt (F.S.base.metric 0) p
  have hq : 0 < q := nk.Q_pos
  have hscalar := pointedScalar_tendsto_of_metricCG_canonical_domains C hcanonical p
  have hlow : ∀ᶠ i in atTop, q / 2 < metricScalarAt (X.obj (subseq i)).metric (Phi.map i p) :=
    hscalar.eventually (Ioi_mem_nhds (by change q / 2 < q; linarith))
  have hhigh : ∀ᶠ i in atTop, metricScalarAt (X.obj (subseq i)).metric (Phi.map i p) < 2 * q :=
    hscalar.eventually (Iio_mem_nhds (by change q < 2 * q; linarith))
  refine ⟨p, r, q / 2, 2 * q, hr, by positivity, by positivity, ?_⟩
  filter_upwards [hcapture, hlow, hhigh,
    nk.eventually_transport_of_metric_convergence C hcanonical ha hsmall]
    with i hc hl hh hn
  exact ⟨hc.2 ⟨p, mem_singleton p, rfl⟩, hl.le, hh.le, ⟨hn.choose⟩⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_uniform_compact_or_spatial_neck_of_oriented_ancient_kappa
    (kappa : ℝ) {alpha : ℝ} (ha : 0 < alpha) (hsmall : alpha < 1 / 32) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval,
        IsAncientKappaSolution kappa F → PointedFlowScalarAtBase F 1 →
        TangentOrientationSection F.M →
        (CompactSpace F.M ∧ ∀ p : F.M,
          p ∈ riemannianClosedBallOf (F.S.base.metric 0) F.basepoint r ∧
          C⁻¹ ≤ F.S.scalar 0 p ∧ F.S.scalar 0 p ≤ C) ∨
        ∃ p : F.M,
          p ∈ riemannianClosedBallOf (F.S.base.metric 0) F.basepoint r ∧
          C⁻¹ ≤ F.S.scalar 0 p ∧ F.S.scalar 0 p ≤ C ∧
          Nonempty (SpatialNeck (F.S.base.metric 0) (2 * alpha) p) := by
  classical
  by_contra hnone
  have hbad (n : ℕ) : ∃ F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval,
      ∃ o : TangentOrientationSection F.M,
      IsAncientKappaSolution kappa F ∧ PointedFlowScalarAtBase F 1 ∧
      ¬ ((CompactSpace F.M ∧ ∀ p : F.M,
          p ∈ riemannianClosedBallOf (F.S.base.metric 0) F.basepoint ((n : ℝ) + 1) ∧
          ((n : ℝ) + 1)⁻¹ ≤ F.S.scalar 0 p ∧ F.S.scalar 0 p ≤ (n : ℝ) + 1) ∨
        ∃ p : F.M,
          p ∈ riemannianClosedBallOf (F.S.base.metric 0) F.basepoint ((n : ℝ) + 1) ∧
          ((n : ℝ) + 1)⁻¹ ≤ F.S.scalar 0 p ∧ F.S.scalar 0 p ≤ (n : ℝ) + 1 ∧
          Nonempty (SpatialNeck (F.S.base.metric 0) (2 * alpha) p)) := by
    by_contra hno
    push Not at hno
    exact hnone ⟨(n : ℝ) + 1, (n : ℝ) + 1, by positivity, by positivity,
      fun F hF hbase o => hno F o hF hbase⟩
  choose X orient hX hbase hbad using hbad
  obtain ⟨L, phi, hphi, Phi, hL, hLbase, hKL, hconv, hcmp⟩ :=
    exists_ancientKappa_fixed_kappa_compactness X hX hbase
  let F := Phi.atTime (X := ancientPointedFlowSeq X) (L := L) 0
  obtain ⟨C0, hC0⟩ := hconv 0 le_rfl
  have hthreshold : Tendsto (fun i => (phi i : ℝ) + 1) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).comp hphi.tendsto_atTop
  by_cases hcompact : CompactSpace L.M
  · let _ : PreconnectedSpace (L.atTime (I := I3) 0).M := hL.connected.toPreconnectedSpace
    have hcompact0 : CompactSpace (L.atTime (I := I3) 0).M := hcompact
    let _ : CompactSpace (L.atTime (I := I3) 0).M := hcompact0
    obtain ⟨r, c, B, hr, hc, hB, hmodels⟩ :=
      exists_eventually_scalar_bounds_and_bounded_radius_of_compact_positive_limit
        (L := L.atTime (I := I3) 0) F C0 hC0
        (fun i => (hX (phi i)).connected.toPreconnectedSpace)
        (fun p => ancientKappa_scalar_pos L hL le_rfl p)
    have hlarge : ∀ᶠ i in atTop, max r (max B c⁻¹) ≤ (phi i : ℝ) + 1 :=
      hthreshold.eventually (eventually_ge_atTop _)
    obtain ⟨i, hi, hlargei⟩ := (hmodels.and hlarge).exists
    have hinv : ((phi i : ℝ) + 1)⁻¹ ≤ c := by
      have hle : c⁻¹ ≤ (phi i : ℝ) + 1 := (le_max_right B c⁻¹).trans
        ((le_max_right r (max B c⁻¹)).trans hlargei)
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hc) hle
    apply hbad (phi i)
    refine Or.inl ⟨hi.1, ?_⟩
    intro p
    exact ⟨riemannianClosedBallOf_mono _ _ ((le_max_left _ _).trans hlargei) (hi.2 p).1,
      hinv.trans (hi.2 p).2.1, (hi.2 p).2.2.trans ((le_max_left B c⁻¹).trans
        ((le_max_right r (max B c⁻¹)).trans hlargei))⟩
  · have hnoncompact : NoncompactSpace L.M := ⟨fun h => hcompact ⟨h⟩⟩
    obtain ⟨p, r, c, B, hr, hc, hB, hcenters⟩ :=
      exists_comparable_spatial_neck_centers_of_noncompact_ancient_oriented_pointed_limit
        L hL hLbase hnoncompact F C0 hC0 orient ha hsmall
    have hlarge : ∀ᶠ i in atTop, max r (max B c⁻¹) ≤ (phi i : ℝ) + 1 :=
      hthreshold.eventually (eventually_ge_atTop _)
    obtain ⟨i, hi, hlargei⟩ := (hcenters.and hlarge).exists
    have hinv : ((phi i : ℝ) + 1)⁻¹ ≤ c := by
      have hle : c⁻¹ ≤ (phi i : ℝ) + 1 := (le_max_right B c⁻¹).trans
        ((le_max_right r (max B c⁻¹)).trans hlargei)
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hc) hle
    apply hbad (phi i)
    refine Or.inr ⟨F.map i p, ?_, hinv.trans hi.2.1, ?_, hi.2.2.2⟩
    · exact riemannianClosedBallOf_mono _ _ ((le_max_left _ _).trans hlargei) hi.1
    · exact hi.2.2.1.trans ((le_max_left B c⁻¹).trans
        ((le_max_right r (max B c⁻¹)).trans hlargei))

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniformSpatialNeckCenters.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedCompactOrNeck.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem exists_windowed_scalar_comparison_or_spatial_neck
    (kappa : ℝ) {alpha : ℝ} (ha : 0 < alpha) (hsmall : alpha < 1 / 32) :
    ∃ delta0 r C : ℝ, 0 < delta0 ∧ 0 < r ∧ 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
        (D : RealTimeInterval) (S : SolutionOn (I := I3) (M := M) D)
        (delta : ℝ) (x : M) (t : ℝ) (W : WindowedModelWitness delta kappa S x t),
        delta ≤ delta0 → TangentOrientationSection W.model.M →
        (∀ z : M, S.scalar t x ≤ C * S.scalar t z) ∨
        ∃ y : W.model.M, Nonempty (SpatialNeck (S.base.metric t) (2 * alpha) (W.embedding y)) ∧
          C⁻¹ * S.scalar t x ≤ S.scalar t (W.embedding y) ∧
          S.scalar t (W.embedding y) ≤ C * S.scalar t x ∧
          Real.sqrt (S.scalar t x) * metricDistance (S.base.metric t) x (W.embedding y) ≤ r := by
  let beta := neckModelTolerance alpha / 2
  have htol : neckModelTolerance alpha < alpha :=
    (neckModelTolerance_le_smallness alpha).trans_lt
      (backgroundJetSmallness_ceil_lt_self _ ha hsmall)
  have hb : 0 < beta := half_pos (neckModelTolerance_pos ha)
  have hbsmall : beta < 1 / 32 := by dsimp only [beta]; linarith
  obtain ⟨rho, C0, hrho, hC0, hmodel⟩ :=
    exists_uniform_compact_or_spatial_neck_of_oriented_ancient_kappa.{u} kappa hb hbsmall
  let K := 2 * max C0 1
  have hK : 1 ≤ K := by dsimp only [K]; linarith [le_max_right C0 1]
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hC0K : C0 ≤ K := by dsimp only [K]; linarith [le_max_left C0 1, le_max_right C0 1]
  obtain ⟨d, hd, htransfer⟩ :=
    exists_windowed_spatial_neck_center_transfer_threshold.{u} ha hsmall hrho.le hK
  let A := 486 * K * (1 + 3 * K)
  have hA : 0 < A := by dsimp [A]; positivity
  let delta0 := min d (min ((rho + 1)⁻¹ ^ 2) A⁻¹)
  refine ⟨delta0, 2 * rho, 2 * K,
    lt_min hd (lt_min (by positivity) (inv_pos.mpr hA)), by positivity, by positivity, ?_⟩
  intro M _ _ _ _ _ _ D S delta x t W hdelta orient
  have hdd : delta ≤ d := hdelta.trans (min_le_left _ _)
  have hrest := hdelta.trans (min_le_right _ _)
  have hdR : delta ≤ (rho + 1)⁻¹ ^ 2 := hrest.trans (min_le_left _ _)
  have hdA : delta ≤ A⁻¹ := hrest.trans (min_le_right _ _)
  have hscalar : 486 * K * (1 + 3 * K) * delta ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hdA hA.le
    rwa [mul_inv_cancel₀ hA.ne'] at hh
  have hbuffer : rho ≤ modelRadius delta := by
    have hh := modelRadius_anti W.eps_pos hdR
    have heq : modelRadius ((rho + 1)⁻¹ ^ 2) = rho + 1 := by
      rw [modelRadius, Real.sqrt_sq (by positivity), inv_inv]
    rw [heq] at hh
    linarith
  have hqlo (y : W.model.M) (hy : C0⁻¹ ≤ W.model.S.scalar 0 y) :
      K⁻¹ ≤ W.model.S.scalar 0 y := (inv_anti₀ hC0 hC0K).trans hy
  have hrm (y : W.model.M) (hy : W.model.S.scalar 0 y ≤ C0) :
      W.model.rmNormSq 0 y ≤ K ^ 2 := by
    have hnorm := ancientKappa_rmNormLeScalar W.model (by simp [ThreeSpace])
      W.model_ancient 0 (by simp) y
    have hsqrt3 : Real.sqrt (3 : ℝ) ≤ 2 := by
      apply (Real.sqrt_le_iff).mpr
      norm_num
    have hnonneg := ancientKappa_scalar_nonneg W.model W.model_ancient le_rfl y
    have hupper : Real.sqrt (W.model.rmNormSq 0 y) ≤ K := by
      have hmul := mul_le_mul hsqrt3 hy hnonneg (by norm_num : (0 : ℝ) ≤ 2)
      exact hnorm.trans (hmul.trans (by dsimp [K]; nlinarith [le_max_left C0 1]))
    have heq := Real.sq_sqrt (pointedFlow_rmNormSq_nonneg W.model 0 y)
    nlinarith [Real.sqrt_nonneg (W.model.rmNormSq 0 y)]
  rcases hmodel W.model W.model_ancient W.model_scalar_base orient with hcompact | hneck
  · left
    intro z
    exact W.scalar_le_of_bounded_model hK hscalar hbuffer (fun y =>
      ⟨(hcompact.2 y).1, hqlo y (hcompact.2 y).2.1,
        (hcompact.2 y).2.2.trans hC0K, hrm y (hcompact.2 y).2.2⟩)
  · obtain ⟨y, hy, hlo, hhi, ⟨neck⟩⟩ := hneck
    have hnktol : 2 * beta = neckModelTolerance alpha := by dsimp [beta]; ring
    rw [hnktol] at neck
    obtain ⟨nk, hmap, hlow, hhigh, hdist⟩ :=
      htransfer M D S delta kappa x t W hdd y hy (hqlo y hlo) (hhi.trans hC0K) (hrm y hhi) neck
    exact Or.inr ⟨y, ⟨nk⟩, hlow, hhigh, hdist⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WindowedCompactOrNeck.lean ======
