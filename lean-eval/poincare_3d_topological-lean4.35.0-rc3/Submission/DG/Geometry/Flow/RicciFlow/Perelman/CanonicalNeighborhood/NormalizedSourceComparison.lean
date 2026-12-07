-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/ScalarRescaling.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Foundations/ParabolicRescaling.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ClosedBadPointSelection.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SelectedCountersequenceAdapter.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NormalizedRescaling.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NormalizedSourceComparison.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.Bounds.ScalarNorm
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scalar
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.AmbientQuadraticControl
import Submission.DG.Geometry.Comparison.MetricDistanceTransfer
import Submission.DG.Topology.Manifold.PartialDiffeomorph
import Submission.DG.Topology.Manifold.PartialDiffeomorphTrans
import Submission.DG.Analysis.Calculus.Compactness.DiagonalSubsequence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Scaling.Parabolic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BadPointSelection
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedWitnessRestriction
import Submission.DG.Geometry.Curvature.DimensionThree.Reconstruction.RiemannFromRicci
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Restriction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RecenteredSourceInputs
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Foundations.WindowRestriction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedReindexing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/ScalarRescaling.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem exists_source_scalar_diagonal
    (X : PointedRiemannianSeq.{u, uE, uH} I)
    (f : ℕ → ℕ)
    (L : PointedRiemannianManifold.{u, uE, uH} I)
    (maps : PointedRiemannianConvergenceMaps X L f)
    (conv : MetricConvergenceData maps)
    (hcanonical : ∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i)
    (x : ℕ → L.M) (K : ℕ → Set L.M) (hK : ∀ n, IsCompact (K n))
    (hQ : ∀ n, 2 ≤ metricScalarAt L.metric (x n)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      (∀ n, K n ⊆ maps.source (k n)) ∧
      (∀ n, 1 ≤ metricScalarAt (X.obj (f (k n))).metric (maps.partialDiffeomorph (k n) (x n))) ∧
      (∀ n, metricScalarAt L.metric (x n) / 2 ≤
        metricScalarAt (X.obj (f (k n))).metric (maps.partialDiffeomorph (k n) (x n))) ∧
      Tendsto (fun n => metricScalarAt (X.obj (f (k n))).metric (maps.partialDiffeomorph (k n) (x n)) /
        metricScalarAt L.metric (x n)) atTop (𝓝 1) ∧
      ∀ n, ∀ y ∈ K n, ∀ v : TangentSpace I y,
        (1 - 1 / ((n : ℝ) + 2)) * L.metric.inner y v v ≤
          (X.obj (f (k n))).metric.inner (maps.partialDiffeomorph (k n) y)
            (mfderiv I I (maps.partialDiffeomorph (k n)) y v)
            (mfderiv I I (maps.partialDiffeomorph (k n)) y v) ∧
        (X.obj (f (k n))).metric.inner (maps.partialDiffeomorph (k n) y)
            (mfderiv I I (maps.partialDiffeomorph (k n)) y v)
            (mfderiv I I (maps.partialDiffeomorph (k n)) y v) ≤
          (1 + 1 / ((n : ℝ) + 2)) * L.metric.inner y v v := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    intro hdim
    have hz := metricScalarAt_eq_zero_of_finrank_eq_zero L.metric hdim (x 0)
    linarith [hQ 0]⟩
  have heps (n : ℕ) : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have hhalf (n : ℕ) : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have href : ∀ i, (conv.domain i).referenceMetric = (conv.domain i).limitMetric := by
    intro i
    rw [hcanonical i]
    rfl
  have hscalar (n : ℕ) : ∀ᶠ i in atTop,
      |metricScalarAt (X.obj (f i)).metric (maps.partialDiffeomorph i (x n)) /
        metricScalarAt L.metric (x n) - 1| < 1 / ((n : ℝ) + 2) := by
    have hq : metricScalarAt L.metric (x n) ≠ 0 := by linarith [hQ n]
    have hconv : ∀ K : Set L.M, IsCompact K →
        metricSourceConvergesOn maps (CanonicalMetricCompactness.canonicalSourceData maps) K 2 := by
      intro K hK
      have heq : conv.domain = CanonicalMetricCompactness.canonicalSourceData maps := funext hcanonical
      rw [← heq]
      exact conv.converges K hK 2
    have ht := (pointedScalar_tendsto_of_tendsto_of_canonical_metric_convergence hconv
      (show Tendsto (fun _ : ℕ => x n) atTop (𝓝 (x n)) from tendsto_const_nhds)).div_const
        (metricScalarAt L.metric (x n))
    rw [div_self hq] at ht
    have hd := Metric.tendsto_nhds.mp ht (1 / ((n : ℝ) + 2)) (heps n)
    simpa only [Real.dist_eq, PointedRiemannianConvergenceMaps.map] using hd
  have hall (n : ℕ) : ∀ᶠ i in atTop, K n ⊆ maps.source i ∧
      |metricScalarAt (X.obj (f i)).metric (maps.partialDiffeomorph i (x n)) /
        metricScalarAt L.metric (x n) - 1| < 1 / ((n : ℝ) + 2) ∧
      ∀ y ∈ K n, ∀ v : TangentSpace I y,
        (1 - 1 / ((n : ℝ) + 2)) * L.metric.inner y v v ≤
          (X.obj (f i)).metric.inner (maps.partialDiffeomorph i y)
            (mfderiv I I (maps.partialDiffeomorph i) y v)
            (mfderiv I I (maps.partialDiffeomorph i) y v) ∧
        (X.obj (f i)).metric.inner (maps.partialDiffeomorph i y)
            (mfderiv I I (maps.partialDiffeomorph i) y v)
            (mfderiv I I (maps.partialDiffeomorph i) y v) ≤
          (1 + 1 / ((n : ℝ) + 2)) * L.metric.inner y v v := by
    obtain ⟨N, hN⟩ := KappaSolutions.exists_pointed_full_ambient_quadratic_control
      conv href (K n) (hK n) _ (heps n)
    filter_upwards [hscalar n, eventually_ge_atTop N] with i hs hiN
    refine ⟨(hN i hiN).1, hs, ?_⟩
    intro y hy v
    have hh := abs_le.mp ((hN i hiN).2 y hy v)
    change - (1 / ((n : ℝ) + 2) * L.metric.inner y v v) ≤
      (X.obj (f i)).metric.inner (maps.partialDiffeomorph i y)
        (mfderiv I I (maps.partialDiffeomorph i) y v)
        (mfderiv I I (maps.partialDiffeomorph i) y v) - L.metric.inner y v v ∧
      (X.obj (f i)).metric.inner (maps.partialDiffeomorph i y)
        (mfderiv I I (maps.partialDiffeomorph i) y v)
        (mfderiv I I (maps.partialDiffeomorph i) y v) - L.metric.inner y v v ≤
        1 / ((n : ℝ) + 2) * L.metric.inner y v v at hh
    constructor <;> linarith only [hh.1, hh.2]
  choose N hN using fun n => eventually_atTop.mp (hall n)
  obtain ⟨k, hk, hkN⟩ := exists_strictMono_ge N
  have hh (n : ℕ) := hN n (k n) (hkN n)
  have hbound (n : ℕ) : metricScalarAt L.metric (x n) / 2 ≤
      metricScalarAt (X.obj (f (k n))).metric (maps.partialDiffeomorph (k n) (x n)) := by
    have hlow := (abs_lt.mp (hh n).2.1).1
    have hq : 0 < metricScalarAt L.metric (x n) := by linarith [hQ n]
    have hr : 1 / 2 ≤ metricScalarAt (X.obj (f (k n))).metric (maps.partialDiffeomorph (k n) (x n)) /
        metricScalarAt L.metric (x n) := by linarith [hhalf n]
    have hm := (le_div_iff₀ hq).mp hr
    linarith
  refine ⟨k, hk, fun n => (hh n).1, fun n => ?_, hbound, ?_, fun n => (hh n).2.2⟩
  · linarith [hbound n, hQ n]
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have hzero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    exact squeeze_zero (fun n => dist_nonneg) (fun n => by
      simpa only [Real.dist_eq] using (hh n).2.1.le) hzero

theorem exists_scalar_rescaled_source_comparison
    (X : PointedRiemannianSeq.{u, uE, uH} I)
    (f : ℕ → ℕ)
    (L : PointedRiemannianManifold.{u, uE, uH} I)
    (maps : PointedRiemannianConvergenceMaps X L f)
    (conv : MetricConvergenceData maps)
    (hcanonical : ∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i)
    (W : TopologicalSpace.Opens L.M) (x : ℕ → W)
    {R : ℝ} (hR : 0 < R)
    (hQ : ∀ n, 2 ≤ metricScalarAt L.metric (x n : L.M))
    (hcompact : ∀ n, IsCompact (riemannianClosedBallOf (L.metric.restrictOpen W) (x n)
      (4 * R / Real.sqrt (metricScalarAt L.metric (x n : L.M))))) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∃ hq : ∀ n, 1 ≤ metricScalarAt (X.obj (f (k n))).metric
        (maps.partialDiffeomorph (k n) (x n : L.M)),
      let q : ℕ → ℝ := fun n => metricScalarAt (X.obj (f (k n))).metric
        (maps.partialDiffeomorph (k n) (x n : L.M))
      let G := fun n => scaleMetric (q n) (lt_of_lt_of_le zero_lt_one (hq n))
        (L.metric.restrictOpen W)
      let H := fun n => scaleMetric (q n) (lt_of_lt_of_le zero_lt_one (hq n))
        (X.obj (f (k n))).metric
      let inc := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := I) W ⟨x 0⟩
      let F := fun n => inc.trans (maps.partialDiffeomorph (k n))
      Tendsto (fun n => q n / metricScalarAt L.metric (x n : L.M)) atTop (𝓝 1) ∧
      ∀ n, IsCompact (riemannianClosedBallOf (G n) (x n) R) ∧
        riemannianClosedBallOf (G n) (x n) R ⊆ (F n).source ∧
        (∀ y ∈ riemannianClosedBallOf (G n) (x n) R, ∀ v : TangentSpace I y,
          (1 - 1 / ((n : ℝ) + 2)) * (G n).inner y v v ≤
            (H n).inner (F n y) (mfderiv I I (F n) y v) (mfderiv I I (F n) y v) ∧
          (H n).inner (F n y) (mfderiv I I (F n) y v) (mfderiv I I (F n) y v) ≤
            (1 + 1 / ((n : ℝ) + 2)) * (G n).inner y v v) ∧
        riemannianClosedBallOf (H n) (F n (x n)) (R / 4) ⊆
          (F n) '' riemannianClosedBallOf (G n) (x n) R ∧
        (∀ y ∈ riemannianClosedBallOf (G n) (x n) (R / 8),
          ∀ z ∈ riemannianClosedBallOf (G n) (x n) (R / 8),
            Real.sqrt (1 - 1 / ((n : ℝ) + 2)) * (riemannianEDistOf (G n) y z).toReal ≤
              (riemannianEDistOf (H n) (F n y) (F n z)).toReal ∧
            (riemannianEDistOf (H n) (F n y) (F n z)).toReal ≤
              Real.sqrt (1 + 1 / ((n : ℝ) + 2)) * (riemannianEDistOf (G n) y z).toReal) := by
  let K := fun n => riemannianClosedBallOf (L.metric.restrictOpen W) (x n)
    (4 * R / Real.sqrt (metricScalarAt L.metric (x n : L.M)))
  obtain ⟨k, hk, hsource, hq, hhalf, hratio, hcmp⟩ :=
    exists_source_scalar_diagonal X f L maps conv hcanonical
      (fun n => (x n : L.M)) (fun n => Subtype.val '' K n)
      (fun n => (hcompact n).image continuous_subtype_val) hQ
  refine ⟨k, hk, hq, ?_⟩
  dsimp only
  refine ⟨hratio, ?_⟩
  intro n
  let q := metricScalarAt (X.obj (f (k n))).metric (maps.partialDiffeomorph (k n) (x n : L.M))
  have hqp : 0 < q := lt_of_lt_of_le zero_lt_one (hq n)
  let G := scaleMetric q hqp (L.metric.restrictOpen W)
  let H := scaleMetric q hqp (X.obj (f (k n))).metric
  let inc := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := I) W ⟨x 0⟩
  let F := inc.trans (maps.partialDiffeomorph (k n))
  let eta := 1 / ((n : ℝ) + 2)
  have heta : 0 < eta := by dsimp [eta]; positivity
  have hetaHalf : eta ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hQp : 0 < metricScalarAt L.metric (x n : L.M) := by linarith [hQ n]
  have hsqp : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqp
  have hsQp : 0 < Real.sqrt (metricScalarAt L.metric (x n : L.M)) := Real.sqrt_pos.mpr hQp
  have hsqrt : Real.sqrt (metricScalarAt L.metric (x n : L.M)) ≤ 2 * Real.sqrt q := by
    nlinarith only [Real.sq_sqrt hQp.le, Real.sq_sqrt hqp.le, hhalf n, hsQp, hsqp]
  have hrad : R / Real.sqrt q ≤ 4 * R / Real.sqrt (metricScalarAt L.metric (x n : L.M)) := by
    apply (div_le_div_iff₀ hsqp hsQp).mpr
    nlinarith only [hsqrt, hR, hsqp]
  have hball : riemannianClosedBallOf G (x n) R =
      riemannianClosedBallOf (L.metric.restrictOpen W) (x n) (R / Real.sqrt q) := by
    conv_lhs => rw [show R = Real.sqrt q * (R / Real.sqrt q) by field_simp]
    exact riemannianClosedBallOf_scaleMetric q hqp _ _ _
  have hsub : riemannianClosedBallOf G (x n) R ⊆ K n := by
    rw [hball]
    exact riemannianClosedBallOf_mono _ _ hrad
  have hclosed : IsClosed (riemannianClosedBallOf G (x n) R) :=
    isClosed_le (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist G (x n))
      continuous_const
  have hcpt : IsCompact (riemannianClosedBallOf G (x n) R) :=
    (hcompact n).of_isClosed_subset hclosed hsub
  have hsrc : riemannianClosedBallOf G (x n) R ⊆ F.source := by
    intro y hy
    change y ∈ (inc.trans (maps.partialDiffeomorph (k n))).source
    rw [PartialDiffeomorph.trans_source]
    exact ⟨mem_univ _, hsource n ⟨y, hsub hy, rfl⟩⟩
  have hmetric : ∀ y ∈ riemannianClosedBallOf G (x n) R, ∀ v : TangentSpace I y,
      (1 - eta) * G.inner y v v ≤ H.inner (F y)
        (mfderiv I I F y v) (mfderiv I I F y v) ∧
      H.inner (F y) (mfderiv I I F y v) (mfderiv I I F y v) ≤
        (1 + eta) * G.inner y v v := by
    intro y hy v
    have hm : (y : L.M) ∈ maps.source (k n) := hsource n ⟨y, hsub hy, rfl⟩
    have hd : mfderiv I I F y v =
        mfderiv I I (maps.partialDiffeomorph (k n)) (y : L.M) v := by
      have hd := mfderiv_comp y
        ((maps.partialDiffeomorph (k n)).mdifferentiableAt (by simp) hm)
        (hasMFDerivAt_subtype_val (I := I) W y).mdifferentiableAt
      rw [mfderiv_subtype_val] at hd
      exact DFunLike.congr_fun hd v
    have hh := hcmp n y ⟨y, hsub hy, rfl⟩ v
    change (1 - eta) * (q * L.metric.inner (y : L.M) v v) ≤
      q * (X.obj (f (k n))).metric.inner (F y)
        (mfderiv I I F y v) (mfderiv I I F y v) ∧
      q * (X.obj (f (k n))).metric.inner (F y)
        (mfderiv I I F y v) (mfderiv I I F y v) ≤
      (1 + eta) * (q * L.metric.inner (y : L.M) v v)
    have hvalue : F y = maps.partialDiffeomorph (k n) (y : L.M) := rfl
    rw [hd, hvalue]
    dsimp only [eta]
    constructor
    · convert mul_le_mul_of_nonneg_left hh.1 hqp.le using 1; ac_rfl
    · convert mul_le_mul_of_nonneg_left hh.2 hqp.le using 1; ac_rfl
  refine ⟨hcpt, hsrc, hmetric, ?_, ?_⟩
  · apply DifferentialGeometry.PartialDiffeomorph.closedBall_subset_image_closedBall_of_metric_lower G H F (x n) hR
      (by norm_num : 0 < (2 : ℝ)) (show R / 4 < R / 2 by linarith) hcpt hsrc
    intro y hy v
    have hg : 0 ≤ G.inner y v v := metric_inner_self_nonneg G _ _
    have hh := hmetric y hy v
    change G.inner y v v ≤ (2 : ℝ) ^ 2 * H.inner (F y)
      (mfderiv I I F y v) (mfderiv I I F y v)
    have he := mul_le_mul_of_nonneg_right hetaHalf hg
    have ht := metric_inner_self_nonneg H (F y) (mfderiv I I F y v)
    nlinarith only [hh.1, he, ht]
  · apply crossModel_toReal_transfer G H F (x n) hR heta.le (by linarith) (by positivity)
      hcpt hsrc hmetric
    have hplus : Real.sqrt (1 + eta) ≤ 3 / 2 := by
      apply (Real.sqrt_le_iff).mpr
      constructor <;> linarith
    have hminus : 2 / 3 ≤ Real.sqrt (1 - eta) := by
      apply Real.le_sqrt_of_sq_le
      linarith
    nlinarith only [mul_le_mul_of_nonneg_right hplus (show 0 ≤ 3 * (R / 8) by positivity),
      mul_le_mul_of_nonneg_right hminus hR.le, hR]

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/ScalarRescaling.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Foundations/ParabolicRescaling.lean ======
section


noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

namespace FlowSequence

def terminalCurvatureRescale (X : FlowSequence.{u})
    (x : ∀ i, (X.term i).M)
    (hQ : ∀ i, 0 < (X.term i).S.scalar 0 (x i))
    (hzero : ∀ i, (0 : ℝ) ∈ (X.interval i).carrier) : FlowSequence.{u} where
  interval i := parabolicInterval (X.interval i) 0 ((X.term i).S.scalar 0 (x i)) (hzero i)
  term i := {
    M := (X.term i).M
    topology := (X.term i).topology
    charted := (X.term i).charted
    smooth := (X.term i).smooth
    sigmaCompact := (X.term i).sigmaCompact
    t2 := (X.term i).t2
    t2TangentBundle := (X.term i).t2TangentBundle
    basepoint := x i
    S := parabolicSolution (X.term i).S 0 ((X.term i).S.scalar 0 (x i)) (hQ i) (hzero i)
    isSolution := parabolicSolution_isSolutionOn (X.term i).S (X.term i).isSolution _ _ _ _ }

@[simp] theorem terminalCurvatureRescale_metric (X : FlowSequence.{u})
    (x : ∀ i, (X.term i).M) (hQ : ∀ i, 0 < (X.term i).S.scalar 0 (x i))
    (hzero : ∀ i, (0 : ℝ) ∈ (X.interval i).carrier) (i : ℕ) (t : ℝ) :
    ((X.terminalCurvatureRescale x hQ hzero).term i).S.base.metric t =
      scaleMetric ((X.term i).S.scalar 0 (x i)) (hQ i)
        ((X.term i).S.base.metric (t / (X.term i).S.scalar 0 (x i))) := by
  simp only [terminalCurvatureRescale, parabolicSolution, parabolicFamily, parabolicTime, zero_add]
  rfl

@[simp] theorem terminalCurvatureRescale_basepoint (X : FlowSequence.{u})
    (x : ∀ i, (X.term i).M) (hQ : ∀ i, 0 < (X.term i).S.scalar 0 (x i))
    (hzero : ∀ i, (0 : ℝ) ∈ (X.interval i).carrier) (i : ℕ) :
    ((X.terminalCurvatureRescale x hQ hzero).term i).basepoint = x i := rfl

end FlowSequence

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Foundations/ParabolicRescaling.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ClosedBadPointSelection.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] {D : RealTimeInterval}

private theorem exists_bad_point_of_floor_weight
    (S : SolutionOn (I := I3) (M := M) D) (o : TangentOrientationSection M)
    {eps kappa T K depth : ℝ} (hdepth : 0 ≤ depth)
    (hK : ∀ y s, s ∈ Set.Icc (0 : ℝ) T → S.scalar s y ≤ K) :
    ∀ n : ℕ, ∀ y s, ⌊K / S.scalar s y⌋₊ = n →
      (¬ OrientedWitness S o eps kappa y s) →
      0 < S.scalar s y → s ≤ T → 0 ≤ s - 2 * depth / S.scalar s y →
      ∃ x t, (¬ OrientedWitness S o eps kappa x t) ∧ 0 < S.scalar t x ∧
        S.scalar s y ≤ S.scalar t x ∧ t ≤ s ∧
        s - 2 * depth / S.scalar s y ≤ t - depth / S.scalar t x ∧
        ∀ y' s', s' ∈ Set.Icc (t - depth / S.scalar t x) t →
          2 * S.scalar t x ≤ S.scalar s' y' → OrientedWitness S o eps kappa y' s' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y s hn hbad hR hsT hs0
    have hnn : 0 ≤ depth / S.scalar s y := div_nonneg hdepth hR.le
    have hdouble : 2 * depth / S.scalar s y = 2 * (depth / S.scalar s y) := by ring
    by_cases hex : ∃ y' s', s' ∈ Set.Icc (s - depth / S.scalar s y) s ∧
        2 * S.scalar s y ≤ S.scalar s' y' ∧ ¬ OrientedWitness S o eps kappa y' s'
    · obtain ⟨y', s', hs'mem, hR2, hbad'⟩ := hex
      have hR' : 0 < S.scalar s' y' := lt_of_lt_of_le (by linarith) hR2
      have hnn' : 0 ≤ 2 * depth / S.scalar s' y' := div_nonneg (by linarith) hR'.le
      have hhalf : 2 * depth / S.scalar s' y' ≤ depth / S.scalar s y := by
        have h1 : 2 * depth / S.scalar s' y' ≤ 2 * depth / (2 * S.scalar s y) :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) hR2
        rwa [mul_div_mul_left depth (S.scalar s y) (by norm_num : (2 : ℝ) ≠ 0)] at h1
      have hchain : s - 2 * depth / S.scalar s y ≤ s' - 2 * depth / S.scalar s' y' := by
        have h1 := hs'mem.1
        linarith
      have hs'0 : 0 ≤ s' - 2 * depth / S.scalar s' y' := hs0.trans hchain
      have hs'T : s' ≤ T := hs'mem.2.trans hsT
      have hKbound : S.scalar s' y' ≤ K := hK y' s' ⟨by linarith, hs'T⟩
      have hlt : ⌊K / S.scalar s' y'⌋₊ < ⌊K / S.scalar s y⌋₊ :=
        floor_div_lt_floor_div_of_two_mul_le hR hR2 hKbound
      rw [hn] at hlt
      obtain ⟨x, t, hbadx, hRx, hRle, htle, hwin, hgood⟩ :=
        ih _ hlt y' s' rfl hbad' hR' hs'T hs'0
      exact ⟨x, t, hbadx, hRx, by linarith, htle.trans hs'mem.2, by linarith, hgood⟩
    · refine ⟨y, s, hbad, hR, le_rfl, le_rfl, by linarith, ?_⟩
      intro y' s' hs' hRy'
      by_contra hcon
      exact hex ⟨y', s', hs', hRy', hcon⟩

theorem exists_closed_window_bad_point
    (S : SolutionOn (I := I3) (M := M) D) (o : TangentOrientationSection M)
    {eps kappa T K depth : ℝ} (hdepth : 0 ≤ depth)
    (hwindow : Set.Icc 0 T ⊆ D.carrier)
    (hK : ∀ y s, s ∈ Set.Icc 0 T → S.scalar s y ≤ K)
    {xhat : M} {that : ℝ} (hthat : 1 ≤ that) (hthatT : that ≤ T)
    (hQhat : 0 < S.scalar that xhat) (hdepthQ : depth ≤ S.scalar that xhat / 4)
    (hbad : ¬ OrientedWitness S o eps kappa xhat that) :
    ∃ x t, ¬ OrientedWitness S o eps kappa x t ∧
      S.scalar that xhat ≤ S.scalar t x ∧ t ∈ Set.Icc (1 / 2) that ∧
      depth / S.scalar t x ≤ 1 / 4 ∧
      Set.Icc (t - depth / S.scalar t x) t ⊆ D.carrier ∧
      ∀ y s, s ∈ Set.Icc (t - depth / S.scalar t x) t →
        2 * S.scalar t x ≤ S.scalar s y → OrientedWitness S o eps kappa y s := by
  have hhalf : 2 * depth / S.scalar that xhat ≤ 1 / 2 := by
    rw [div_le_iff₀ hQhat]
    linarith
  have hs0 : 0 ≤ that - 2 * depth / S.scalar that xhat := by linarith
  obtain ⟨x, t, hbadx, hRx, hRle, htle, hwin, hgood⟩ :=
    exists_bad_point_of_floor_weight S o hdepth hK _ xhat that rfl hbad hQhat hthatT hs0
  have hdepthRx : 0 ≤ depth / S.scalar t x := div_nonneg hdepth hRx.le
  have hratio : depth / S.scalar t x ≤ 1 / 4 := by
    have h1 : depth / S.scalar t x ≤ depth / S.scalar that xhat :=
      div_le_div_of_nonneg_left hdepth hQhat hRle
    have h2 : depth / S.scalar that xhat ≤ 1 / 4 := by
      rw [div_le_iff₀ hQhat]
      linarith
    exact h1.trans h2
  refine ⟨x, t, hbadx, hRle, ⟨by linarith, htle⟩, hratio, ?_, hgood⟩
  exact (Set.Icc_subset_Icc (by linarith) (htle.trans hthatT)).trans hwindow

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ClosedBadPointSelection.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SelectedCountersequenceAdapter.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

section ClosedSources

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

structure ClosedModelHypotheses (S : SolutionOn (I := I3) (M := M) D)
    (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop where
  isSolution : IsSolutionOn S
  complete : ∀ s ∈ D.carrier, RiemannianMetricComplete (S.base.metric s)
  curvature : ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ D.carrier →
    ∃ C : ℝ, ∀ s ∈ Set.Icc a b, ∀ x, FlowMetricBall.rmNormSq S s x ≤ C
  pinching : PhiAlmostNonnegative S D.carrier Phi
  noncollapse : ParabolicallyKappaNoncollapsedBelowScale S (modelNoncollapseFactor * kappa) sigma

omit [T2Space M] [SigmaCompactSpace M] in
theorem closed_bad_point_selection
    (S : SolutionOn (I := I3) (M := M) D) (o : TangentOrientationSection M)
    {eps kappa T K depth : ℝ} (hdepth : 0 ≤ depth)
    (hwindow : Set.Icc 0 T ⊆ D.carrier)
    (hK : ∀ y s, s ∈ Set.Icc 0 T → S.scalar s y ≤ K)
    {xhat : M} {that : ℝ} (hthat : 1 ≤ that) (hthatT : that ≤ T)
    (hQhat : 0 < S.scalar that xhat) (hdepthQ : depth ≤ S.scalar that xhat / 4)
    (hbad : ¬ OrientedWitness S o eps kappa xhat that) :
    ∃ x t, ¬ OrientedWitness S o eps kappa x t ∧
      S.scalar that xhat ≤ S.scalar t x ∧ t ∈ Set.Icc (1 / 2) that ∧
      depth / S.scalar t x ≤ 1 / 4 ∧
      Set.Icc (t - depth / S.scalar t x) t ⊆ D.carrier ∧
      ∀ y s, s ∈ Set.Icc (t - depth / S.scalar t x) t →
        2 * S.scalar t x ≤ S.scalar s y → OrientedWitness S o eps kappa y s := by
  exact exists_closed_window_bad_point S o hdepth hwindow hK hthat hthatT hQhat hdepthQ hbad

def ModelRadiusWorksClosed (eps kappa sigma : ℝ) (Phi : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (o : TangentOrientationSection M) (T : ℝ) (hT : 1 ≤ T)
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closed 0 T (by linarith))),
    ClosedModelHypotheses S kappa sigma Phi → ∀ x t, t ∈ Set.Icc 1 T →
      r⁻¹ ^ 2 ≤ S.scalar t x → OrientedWitness S o eps kappa x t

end ClosedSources

structure SelectedCountersequence (eps kappa sigma : ℝ) (Phi : ℝ → ℝ)
    extends NormalizedSequence.{u} eps kappa sigma Phi where
  bad : ∀ i, ¬ OrientedWitness (term i).S (orientation i) eps kappa (term i).basepoint 0

section Upstream

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

omit [T2Space M] [SigmaCompactSpace M] in
theorem scalar_timeRestrict (S : SolutionOn (I := I3) (M := M) D) (D' : RealTimeInterval) :
    (S.timeRestrict D').scalar = S.scalar := rfl

def WindowedModelWitness.timeRestrict {S : SolutionOn (I := I3) (M := M) D}
    {eps kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness eps kappa S x t)
    (D' : RealTimeInterval) (htime : t ∈ D'.carrier)
    (hwindow : Set.Icc (t - (eps * S.scalar t x)⁻¹) t ⊆ D'.carrier) :
    WindowedModelWitness eps kappa (S.timeRestrict D') x t where
  eps_pos := W.eps_pos
  eps_lt_one := W.eps_lt_one
  time_mem := htime
  scalar_pos := W.scalar_pos
  window_mem := hwindow
  model := W.model
  model_ancient := W.model_ancient
  model_scalar_base := W.model_scalar_base
  embedding := W.embedding
  buffered_ball := W.buffered_ball
  base_map := W.base_map
  comparison := W.comparison
  source_capture := W.source_capture

def WindowedModelWitness.ofTimeRestrict {S : SolutionOn (I := I3) (M := M) D}
    {eps kappa : ℝ} {x : M} {t : ℝ} {D' : RealTimeInterval}
    (W : WindowedModelWitness eps kappa (S.timeRestrict D') x t)
    (hsub : D'.carrier ⊆ D.carrier) :
    WindowedModelWitness eps kappa S x t where
  eps_pos := W.eps_pos
  eps_lt_one := W.eps_lt_one
  time_mem := hsub W.time_mem
  scalar_pos := W.scalar_pos
  window_mem := fun _ hu => hsub (W.window_mem hu)
  model := W.model
  model_ancient := W.model_ancient
  model_scalar_base := W.model_scalar_base
  embedding := W.embedding
  buffered_ball := W.buffered_ball
  base_map := W.base_map
  comparison := W.comparison
  source_capture := W.source_capture

private theorem parabolicTime_window_start {tau A s eps Q : ℝ} (hA : 0 < A) (heps : 0 < eps)
    (hQ : 0 < Q) :
    parabolicTime tau A (s - (eps * (A⁻¹ * Q))⁻¹) = parabolicTime tau A s - (eps * Q)⁻¹ := by
  dsimp only [parabolicTime]
  field_simp [hA.ne', heps.ne', hQ.ne']
  ring

def WindowedModelWitness.parabolic {S : SolutionOn (I := I3) (M := M) D}
    {eps kappa : ℝ} {x : M} {tau A : ℝ} (hA : 0 < A) (htau : tau ∈ D.carrier) {s : ℝ}
    (W : WindowedModelWitness eps kappa S x (parabolicTime tau A s)) :
    WindowedModelWitness eps kappa (parabolicSolution S tau A hA htau) x s := by
  have hscalar : 0 < (parabolicSolution S tau A hA htau).scalar s x := by
    rw [parabolicSolution_scalar]
    exact mul_pos (inv_pos.mpr hA) W.scalar_pos
  have hmetric : rescaledMetric (parabolicSolution S tau A hA htau) s
      ((parabolicSolution S tau A hA htau).scalar s x) hscalar =
      rescaledMetric S (parabolicTime tau A s) (S.scalar (parabolicTime tau A s) x) W.scalar_pos := by
    calc rescaledMetric (parabolicSolution S tau A hA htau) s
          ((parabolicSolution S tau A hA htau).scalar s x) hscalar
        = rescaledMetric (parabolicSolution S tau A hA htau) s
            (A⁻¹ * S.scalar (parabolicTime tau A s) x)
            (mul_pos (inv_pos.mpr hA) W.scalar_pos) := by
          congr 1
          exact congrFun (congrFun (parabolicSolution_scalar S tau A hA htau) s) x
      _ = _ := rescaledMetric_paraSolution S tau A hA htau s
          (S.scalar (parabolicTime tau A s) x) W.scalar_pos
  refine
    { eps_pos := W.eps_pos
      eps_lt_one := W.eps_lt_one
      time_mem := W.time_mem
      scalar_pos := hscalar
      window_mem := ?_
      model := W.model
      model_ancient := W.model_ancient
      model_scalar_base := W.model_scalar_base
      embedding := W.embedding
      buffered_ball := W.buffered_ball
      base_map := W.base_map
      comparison := ?_
      source_capture := ?_ }
  · intro u hu
    apply W.window_mem
    have hmono : Monotone (parabolicTime tau A) := fun a b hab =>
      add_le_add_right (div_le_div_of_nonneg_right hab hA.le) tau
    have hstart := parabolicTime_window_start (tau := tau) (s := s) hA W.eps_pos W.scalar_pos
    rw [parabolicSolution_scalar] at hu
    exact ⟨hstart ▸ hmono hu.1, hmono hu.2⟩
  · let _ : TopologicalSpace W.model.M := W.model.topology
    let _ : ChartedSpace ThreeSpace W.model.M := W.model.charted
    let _ : IsManifold I3 ∞ W.model.M := W.model.smooth
    let _ : SigmaCompactSpace W.model.M := W.model.sigmaCompact
    let _ : T2Space W.model.M := W.model.t2
    rw [hmetric]
    exact W.comparison
  · rw [hmetric]
    exact W.source_capture

def WindowedModelWitness.ofParabolic {S : SolutionOn (I := I3) (M := M) D}
    {eps kappa : ℝ} {x : M} {tau A : ℝ} (hA : 0 < A) (htau : tau ∈ D.carrier) {s : ℝ}
    (W : WindowedModelWitness eps kappa (parabolicSolution S tau A hA htau) x s) :
    WindowedModelWitness eps kappa S x (parabolicTime tau A s) := by
  have hscalar : 0 < S.scalar (parabolicTime tau A s) x := by
    have h := W.scalar_pos
    rw [parabolicSolution_scalar] at h
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hA)).mp h
  have hmetric : rescaledMetric (parabolicSolution S tau A hA htau) s
      ((parabolicSolution S tau A hA htau).scalar s x) W.scalar_pos =
      rescaledMetric S (parabolicTime tau A s) (S.scalar (parabolicTime tau A s) x) hscalar := by
    calc rescaledMetric (parabolicSolution S tau A hA htau) s
          ((parabolicSolution S tau A hA htau).scalar s x) W.scalar_pos
        = rescaledMetric (parabolicSolution S tau A hA htau) s
            (A⁻¹ * S.scalar (parabolicTime tau A s) x)
            (mul_pos (inv_pos.mpr hA) hscalar) := by
          congr 1
          exact congrFun (congrFun (parabolicSolution_scalar S tau A hA htau) s) x
      _ = _ := rescaledMetric_paraSolution S tau A hA htau s
          (S.scalar (parabolicTime tau A s) x) hscalar
  refine
    { eps_pos := W.eps_pos
      eps_lt_one := W.eps_lt_one
      time_mem := W.time_mem
      scalar_pos := hscalar
      window_mem := ?_
      model := W.model
      model_ancient := W.model_ancient
      model_scalar_base := W.model_scalar_base
      embedding := W.embedding
      buffered_ball := W.buffered_ball
      base_map := W.base_map
      comparison := ?_
      source_capture := ?_ }
  · intro u hu
    have hmono : Monotone (parabolicBackward tau A) := fun a b hab =>
      mul_le_mul_of_nonneg_left (sub_le_sub_right hab tau) hA.le
    have hstart := parabolicTime_window_start (tau := tau) (s := s) hA W.eps_pos hscalar
    have hleft : parabolicBackward tau A
        (parabolicTime tau A s - (eps * S.scalar (parabolicTime tau A s) x)⁻¹) =
        s - (eps * (A⁻¹ * S.scalar (parabolicTime tau A s) x))⁻¹ := by
      rw [← hstart, parabolicBackward_time hA.ne']
    have hright : parabolicBackward tau A (parabolicTime tau A s) = s := parabolicBackward_time hA.ne'
    have hmem : parabolicBackward tau A u ∈ Set.Icc
        (s - (eps * (parabolicSolution S tau A hA htau).scalar s x)⁻¹) s := by
      rw [parabolicSolution_scalar]
      exact ⟨hleft ▸ hmono hu.1, hright ▸ hmono hu.2⟩
    have hsource : parabolicTime tau A (parabolicBackward tau A u) ∈ D.carrier := W.window_mem hmem
    simpa only [parabolicTime_back hA.ne'] using hsource
  · let _ : TopologicalSpace W.model.M := W.model.topology
    let _ : ChartedSpace ThreeSpace W.model.M := W.model.charted
    let _ : IsManifold I3 ∞ W.model.M := W.model.smooth
    let _ : SigmaCompactSpace W.model.M := W.model.sigmaCompact
    let _ : T2Space W.model.M := W.model.t2
    rw [← hmetric]
    exact W.comparison
  · rw [← hmetric]
    exact W.source_capture

omit [T2Space M] [SigmaCompactSpace M] in
theorem orientedWitness_paraSolution_iff (S : SolutionOn (I := I3) (M := M) D)
    (o : TangentOrientationSection M) {tau A : ℝ} (hA : 0 < A) (htau : tau ∈ D.carrier)
    (s : ℝ) (x : M) (eps kappa : ℝ) :
    OrientedWitness (parabolicSolution S tau A hA htau) o eps kappa x s ↔
      OrientedWitness S o eps kappa x (parabolicTime tau A s) :=
  ⟨fun h => h.elim fun W hW => ⟨W.ofParabolic hA htau, hW⟩,
    fun h => h.elim fun W hW => ⟨W.parabolic hA htau, hW⟩⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem orientedWitness_timeRestrict {S : SolutionOn (I := I3) (M := M) D}
    {o : TangentOrientationSection M} {eps kappa : ℝ} {x : M} {t : ℝ}
    (D' : RealTimeInterval) (htime : t ∈ D'.carrier)
    (hwindow : Set.Icc (t - (eps * S.scalar t x)⁻¹) t ⊆ D'.carrier)
    (h : OrientedWitness S o eps kappa x t) :
    OrientedWitness (S.timeRestrict D') o eps kappa x t :=
  h.elim fun W hW => ⟨W.timeRestrict D' htime hwindow, hW⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem orientedWitness_of_timeRestrict {S : SolutionOn (I := I3) (M := M) D}
    {o : TangentOrientationSection M} {eps kappa : ℝ} {x : M} {t : ℝ}
    {D' : RealTimeInterval} (hsub : D'.carrier ⊆ D.carrier)
    (h : OrientedWitness (S.timeRestrict D') o eps kappa x t) :
    OrientedWitness S o eps kappa x t :=
  h.elim fun W hW => ⟨W.ofTimeRestrict hsub, hW⟩

theorem spatiallyKappaNoncollapsed_timeRestrict {S : SolutionOn (I := I3) (M := M) D}
    {D' : RealTimeInterval} {kappa rho : ℝ} (hsub : D'.carrier ⊆ D.carrier)
    (h : Perelman.SpatiallyKappaNoncollapsedBelowScale S kappa rho) :
    Perelman.SpatiallyKappaNoncollapsedBelowScale (S.timeRestrict D') kappa rho := by
  refine ⟨h.1, ?_⟩
  intro t B hradius
  exact h.2 ⟨(t : ℝ), hsub t.2⟩ ⟨B.center, B.radius, B.radius_pos⟩ hradius

theorem parabolicallyKappaNoncollapsedBelowScale_timeRestrict
    {S : SolutionOn (I := I3) (M := M) D}
    {D' : RealTimeInterval} {kappa rho : ℝ} (hsub : D'.carrier ⊆ D.carrier)
    (h : ParabolicallyKappaNoncollapsedBelowScale S kappa rho) :
    ParabolicallyKappaNoncollapsedBelowScale (S.timeRestrict D') kappa rho := by
  refine ⟨h.1, fun t B hradius hB => ?_⟩
  exact h.2 ⟨(t : ℝ), hsub t.2⟩ ⟨B.center, B.radius, B.radius_pos⟩ hradius
    ⟨hB.1.trans hsub, hB.2⟩

end Upstream

structure ClosedModelCounterexample (eps kappa sigma : ℝ) (Phi : ℝ → ℝ) (r : ℝ) where
  M : Type u
  [topology : TopologicalSpace M]
  [charted : ChartedSpace ThreeSpace M]
  [smooth : IsManifold I3 ∞ M]
  [t2 : T2Space M]
  [sigmaCompact : SigmaCompactSpace M]
  [connected : ConnectedSpace M]
  orientation : TangentOrientationSection M
  T : ℝ
  one_le_T : 1 ≤ T
  S : SolutionOn (I := I3) (M := M)
    (RealTimeInterval.closed 0 T (le_trans zero_le_one one_le_T))
  hyp : ClosedModelHypotheses S kappa sigma Phi
  point : M
  time : ℝ
  time_mem : time ∈ Set.Icc 1 T
  scalar_ge : r⁻¹ ^ 2 ≤ S.scalar time point
  bad : ¬ OrientedWitness S orientation eps kappa point time

attribute [local instance] ClosedModelCounterexample.topology
  ClosedModelCounterexample.charted ClosedModelCounterexample.smooth
  ClosedModelCounterexample.t2 ClosedModelCounterexample.sigmaCompact
  ClosedModelCounterexample.connected

theorem nonempty_closedModelCounterexample {eps kappa sigma r : ℝ} {Phi : ℝ → ℝ}
    (h : ¬ ModelRadiusWorksClosed.{u} eps kappa sigma Phi r) :
    Nonempty (ClosedModelCounterexample.{u} eps kappa sigma Phi r) := by
  by_contra hc
  refine h ?_
  intro N itop ichart ism it2 isc iconn o T hT S hyp x t ht hR
  by_contra hbad
  exact hc ⟨{ M := N, topology := itop, charted := ichart, smooth := ism, t2 := it2
              sigmaCompact := isc, connected := iconn, orientation := o, T := T
              one_le_T := hT, S := S, hyp := hyp, point := x, time := t, time_mem := ht
              scalar_ge := hR, bad := hbad }⟩

private def adapterDepth (small : ℝ) (n : ℕ) : ℝ := max (modelDepth small) (n : ℝ)

private def adapterRadius (eps small : ℝ) (n : ℕ) : ℝ :=
  min (Real.sqrt eps) (1 / (8 * adapterDepth small n + 1))

private theorem adapterDepth_nonneg (small : ℝ) (n : ℕ) : 0 ≤ adapterDepth small n :=
  le_trans (Nat.cast_nonneg n) (le_max_right _ _)

private theorem modelDepth_le_adapterDepth (small : ℝ) (n : ℕ) :
    modelDepth small ≤ adapterDepth small n := le_max_left _ _

private theorem adapterDepth_pos {small : ℝ} (hsmall : 0 < small) (n : ℕ) :
    0 < adapterDepth small n :=
  lt_of_lt_of_le (inv_pos.mpr hsmall) (le_max_left _ _)

private theorem adapterDepth_tendsto (small : ℝ) :
    Filter.Tendsto (adapterDepth small) Filter.atTop Filter.atTop := by
  have hnat : Filter.Tendsto (fun i : ℕ => (i : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.2 fun b => ⟨⌈b⌉₊, fun n hn => ?_⟩
    refine le_trans (Nat.le_ceil b) ?_
    exact_mod_cast hn
  exact Filter.tendsto_atTop_mono (fun n => le_max_right _ _) hnat

private theorem adapterRadius_pos {eps : ℝ} (small : ℝ) (heps : 0 < eps) (n : ℕ) :
    0 < adapterRadius eps small n := by
  have hd := adapterDepth_nonneg small n
  exact lt_min (Real.sqrt_pos.mpr heps) (div_pos one_pos (by linarith))

private theorem adapterRadius_le_sqrt (eps small : ℝ) (n : ℕ) :
    adapterRadius eps small n ≤ Real.sqrt eps := min_le_left _ _

private theorem adapterDepth_le_threshold {eps : ℝ} (small : ℝ) (heps : 0 < eps) (n : ℕ) :
    8 * adapterDepth small n + 1 ≤ (adapterRadius eps small n)⁻¹ ^ 2 := by
  have hd := adapterDepth_nonneg small n
  have hA : (0:ℝ) < 8 * adapterDepth small n + 1 := by linarith
  have hr := adapterRadius_pos small heps n
  have hle : adapterRadius eps small n ≤ 1 / (8 * adapterDepth small n + 1) :=
    min_le_right _ _
  have hmul : adapterRadius eps small n * (8 * adapterDepth small n + 1) ≤ 1 :=
    (le_div_iff₀ hA).mp hle
  have hle1 : adapterRadius eps small n ≤ 1 := by
    refine hle.trans ?_
    rw [div_le_one hA]
    linarith
  have hsq : (0:ℝ) < adapterRadius eps small n ^ 2 := pow_pos hr 2
  have hstep : (8 * adapterDepth small n + 1) * adapterRadius eps small n ^ 2 ≤ 1 := by
    nlinarith
  calc 8 * adapterDepth small n + 1 ≤ 1 / adapterRadius eps small n ^ 2 :=
        (le_div_iff₀ hsq).mpr hstep
    _ = (adapterRadius eps small n)⁻¹ ^ 2 := by rw [one_div, inv_pow]

theorem selected_countersequence_of_radius_failure' {eps small kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (heps : 0 < eps) (heps1 : eps < 1) (hsmall : 0 < small) (hs : small ≤ eps)
    (failure : ∀ r : ℝ, 0 < r → r ≤ Real.sqrt eps →
      ¬ ModelRadiusWorksClosed.{u} eps kappa sigma Phi r) :
    Nonempty (SelectedCountersequence.{u} small kappa sigma Phi) := by
  classical
  obtain ⟨CE⟩ : Nonempty (∀ n : ℕ,
      ClosedModelCounterexample.{u} eps kappa sigma Phi (adapterRadius eps small n)) :=
    ⟨fun n => Classical.choice (nonempty_closedModelCounterexample
      (failure _ (adapterRadius_pos small heps n) (adapterRadius_le_sqrt eps small n)))⟩
  have hdnn : ∀ n : ℕ, (0:ℝ) ≤ adapterDepth small n := adapterDepth_nonneg small
  have hQhat : ∀ n : ℕ, 8 * adapterDepth small n + 1 ≤
      (CE n).S.scalar (CE n).time (CE n).point := fun n =>
    le_trans (adapterDepth_le_threshold small heps n) (CE n).scalar_ge
  have hQhatpos : ∀ n : ℕ, 0 < (CE n).S.scalar (CE n).time (CE n).point := by
    intro n
    have := hQhat n
    have := hdnn n
    linarith
  have hbadsmall : ∀ n : ℕ,
      ¬ OrientedWitness (CE n).S (CE n).orientation small kappa (CE n).point (CE n).time := by
    intro n hw
    exact (CE n).bad (orientedWitness_mono_closed (CE n).S (CE n).hyp.isSolution
      (CE n).orientation hs heps1 hw)
  have hscalarBound : ∀ n : ℕ, ∃ K : ℝ, ∀ (y : (CE n).M) (s : ℝ),
      s ∈ Set.Icc (0:ℝ) (CE n).T → (CE n).S.scalar s y ≤ K := by
    intro n
    obtain ⟨Cn, hCn⟩ := (CE n).hyp.curvature 0 (CE n).T
      (le_trans zero_le_one (CE n).one_le_T) Set.Subset.rfl
    refine ⟨(Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt Cn, fun y s hs => ?_⟩
    have h1 := scalar_abs_le_rm (I := I3) ((CE n).S.base.metric s) y
    have h2 : DifferentialGeometry.Tensor0SBundle.normSq0S (I := I3)
        ((CE n).S.base.metric s) y 4 (metricRm04At (I := I3) ((CE n).S.base.metric s) y)
        ≤ Cn := hCn s hs y
    have h3 : Module.finrank ℝ (TangentSpace I3 y) = Module.finrank ℝ ThreeSpace := rfl
    have h4 : (0:ℝ) ≤ (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 := by positivity
    rw [h3] at h1
    exact le_trans (le_abs_self _)
      (le_trans h1 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) h4))
  have hselect : ∀ n : ℕ, ∃ (x : (CE n).M) (t : ℝ),
      ¬ OrientedWitness (CE n).S (CE n).orientation small kappa x t ∧
        (CE n).S.scalar (CE n).time (CE n).point ≤ (CE n).S.scalar t x ∧
        t ∈ Set.Icc (1 / 2) (CE n).time ∧
        2 * adapterDepth small n / (CE n).S.scalar t x ≤ 1 / 4 ∧
        Set.Icc (t - 2 * adapterDepth small n / (CE n).S.scalar t x) t ⊆
          Set.Icc (0:ℝ) (CE n).T ∧
        ∀ (y : (CE n).M), ∀ s ∈ Set.Icc
            (t - 2 * adapterDepth small n / (CE n).S.scalar t x) t,
          2 * (CE n).S.scalar t x ≤ (CE n).S.scalar s y →
            OrientedWitness (CE n).S (CE n).orientation small kappa y s := by
    intro n
    obtain ⟨K, hK⟩ := hscalarBound n
    have hdq : 2 * adapterDepth small n ≤
        (CE n).S.scalar (CE n).time (CE n).point / 4 := by
      have h1 := hQhat n
      have h2 := hdnn n
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
      linarith
    exact closed_bad_point_selection (CE n).S (CE n).orientation
      (by linarith [hdnn n]) Set.Subset.rfl hK ((CE n).time_mem).1 ((CE n).time_mem).2
      (hQhatpos n) hdq (hbadsmall n)
  choose xsel tsel hbadsel hQle htmem hratio hwin hgood using hselect
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℝ, ∀ n, Q n = (CE n).S.scalar (tsel n) (xsel n) :=
    ⟨fun n => (CE n).S.scalar (tsel n) (xsel n), fun _ => rfl⟩
  have hQpos : ∀ n, 0 < Q n := by
    intro n
    rw [hQ n]
    exact lt_of_lt_of_le (hQhatpos n) (hQle n)
  have hQge : ∀ n, 8 * adapterDepth small n + 1 ≤ Q n := by
    intro n
    rw [hQ n]
    exact le_trans (hQhat n) (hQle n)
  have hwin' : ∀ n, Set.Icc (tsel n - 2 * adapterDepth small n / Q n) (tsel n) ⊆
      Set.Icc (0:ℝ) (CE n).T := by
    intro n
    rw [hQ n]
    exact hwin n
  have hdiv : ∀ n, (0:ℝ) ≤ 2 * adapterDepth small n / Q n := fun n =>
    div_nonneg (by linarith [hdnn n]) (hQpos n).le
  have hlow : ∀ n, (0:ℝ) ≤ tsel n - 2 * adapterDepth small n / Q n := fun n =>
    (hwin' n ⟨le_rfl, by linarith [hdiv n]⟩).1
  have hupp : ∀ n, tsel n ≤ (CE n).T := fun n =>
    (hwin' n ⟨by linarith [hdiv n], le_rfl⟩).2
  have htcar : ∀ n, tsel n ∈
      (RealTimeInterval.closed 0 (CE n).T (le_trans zero_le_one (CE n).one_le_T)).carrier :=
    fun n => hwin' n ⟨by linarith [hdiv n], le_rfl⟩
  have hparaWin : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Icc (-(2 * adapterDepth small n)) 0 →
      parabolicTime (tsel n) (Q n) s ∈
        Set.Icc (tsel n - 2 * adapterDepth small n / Q n) (tsel n) := by
    intro n s hs
    have h1 : -(2 * adapterDepth small n) / Q n ≤ s / Q n :=
      div_le_div_of_nonneg_right hs.1 (hQpos n).le
    have h2 : s / Q n ≤ 0 / Q n := div_le_div_of_nonneg_right hs.2 (hQpos n).le
    rw [zero_div] at h2
    rw [neg_div] at h1
    exact ⟨by dsimp only [parabolicTime]; linarith, by dsimp only [parabolicTime]; linarith⟩
  have hcarSub : ∀ n : ℕ, ∀ s : ℝ, s ∈ Set.Icc (-(2 * adapterDepth small n)) 0 →
      parabolicTime (tsel n) (Q n) s ∈ Set.Icc (0:ℝ) (CE n).T := fun n s hs =>
    hwin' n (hparaWin n s hs)
  have hregSub : ∀ n : ℕ, ∀ s : ℝ, s ∈ Set.Ioo (-(2 * adapterDepth small n)) 0 →
      parabolicTime (tsel n) (Q n) s ∈ Set.Ioo (0:ℝ) (CE n).T := by
    intro n s hs
    have h1 : -(2 * adapterDepth small n) / Q n < s / Q n :=
      div_lt_div_of_pos_right hs.1 (hQpos n)
    have h2 : s / Q n < 0 / Q n := div_lt_div_of_pos_right hs.2 (hQpos n)
    rw [zero_div] at h2
    rw [neg_div] at h1
    have h3 := hlow n
    have h4 := hupp n
    exact ⟨by dsimp only [parabolicTime]; linarith, by dsimp only [parabolicTime]; linarith⟩
  have hIle : ∀ n : ℕ, -(2 * adapterDepth small n) ≤ 0 := fun n => by linarith [hdnn n]
  have hpara : ∀ n : ℕ, IsSolutionOn
      (parabolicSolution (CE n).S (tsel n) (Q n) (hQpos n) (htcar n)) := fun n =>
    parabolicSolution_isSolutionOn (CE n).S (CE n).hyp.isSolution _ _ _ _
  refine ⟨{
    interval := fun n => RealTimeInterval.closed (-(2 * adapterDepth small n)) 0 (hIle n)
    term := fun n =>
      { M := (CE n).M
        topology := (CE n).topology
        charted := (CE n).charted
        smooth := (CE n).smooth
        sigmaCompact := (CE n).sigmaCompact
        t2 := (CE n).t2
        t2TangentBundle := inferInstance
        basepoint := xsel n
        S := (parabolicSolution (CE n).S (tsel n) (Q n) (hQpos n) (htcar n)).timeRestrict
          (RealTimeInterval.closed (-(2 * adapterDepth small n)) 0 (hIle n))
        isSolution := isSolutionOn_timeRestrict (hpara n) (fun s hs => hcarSub n s hs)
          (fun s hs => hregSub n s hs) }
    depth := adapterDepth small
    scale := Q
    depth_pos := fun n => adapterDepth_pos hsmall n
    depth_buffer := fun n => modelDepth_le_adapterDepth small n
    scale_pos := hQpos
    depth_tendsto := adapterDepth_tendsto small
    scale_tendsto := ?_
    carrier_eq := fun _ => rfl
    regular_eq := fun _ => rfl
    connected := fun n => (CE n).connected
    orientation := fun n => (CE n).orientation
    complete := ?_
    source_bound := ?_
    base_one := ?_
    noncollapse := ?_
    pinching := ?_
    higher_good := ?_
    bad := ?_ }⟩
  · refine Filter.tendsto_atTop_mono (fun n => ?_) (adapterDepth_tendsto small)
    have h1 := hQge n
    have h2 := hdnn n
    linarith
  · intro n s hs
    have hmem := hcarSub n s hs
    have hg := (CE n).hyp.complete (parabolicTime (tsel n) (Q n) s) hmem
    have hscaled : DifferentialGeometry.RiemannianMetricComplete (I := I3)
        (scaleMetric (I := I3) (Q n) (hQpos n)
          ((CE n).S.base.metric (parabolicTime (tsel n) (Q n) s))) :=
      DifferentialGeometry.RiemannianMetricComplete.of_lower hg (hQpos n)
        (fun _ _ => le_rfl)
    exact hscaled.complete
  · intro n
    obtain ⟨Cn, hCn⟩ := (CE n).hyp.curvature 0 (CE n).T
      (le_trans zero_le_one (CE n).one_le_T) Set.Subset.rfl
    refine ⟨(Q n)⁻¹ ^ 2 * Cn, fun s hs y => ?_⟩
    have hpr := parabolicRmNormSq (CE n).S (tsel n) (Q n) (hQpos n) (htcar n) s y
    have hbound := hCn (parabolicTime (tsel n) (Q n) s) (hcarSub n s hs) y
    have hnn : (0:ℝ) ≤ (Q n)⁻¹ ^ 2 := by positivity
    exact le_trans (le_of_eq hpr) (mul_le_mul_of_nonneg_left hbound hnn)
  · intro n
    have hbase : ((parabolicSolution (CE n).S (tsel n) (Q n) (hQpos n) (htcar n)).timeRestrict
        (RealTimeInterval.closed (-(2 * adapterDepth small n)) 0 (hIle n))).scalar 0 (xsel n)
        = 1 := by
      simp only [scalar_timeRestrict, parabolicSolution_scalar, parabolicTime_zero]
      rw [← hQ n]
      exact inv_mul_cancel₀ (ne_of_gt (hQpos n))
    exact hbase
  · intro n
    exact parabolicallyKappaNoncollapsedBelowScale_timeRestrict (fun s hs => hcarSub n s hs)
      (parabolicallyKappaNoncollapsedBelowScale_parabolicSolution (CE n).S (tsel n) (Q n)
        (hQpos n) (htcar n) _ sigma (CE n).hyp.noncollapse)
  · intro n s hs y
    exact phiAlmostNonnegative_paraSolution (CE n).S (hQpos n) (htcar n)
      (CE n).hyp.pinching s (hcarSub n s hs) y
  · intro n s hs y hy
    have hmem2 : s ∈ Set.Icc (-(2 * adapterDepth small n)) 0 :=
      ⟨by linarith [hs.1, hdnn n], hs.2⟩
    have hy' : 2 ≤ (parabolicSolution (CE n).S (tsel n) (Q n) (hQpos n) (htcar n)).scalar s y := hy
    have hne : Q n ≠ 0 := ne_of_gt (hQpos n)
    have hyQ : 2 * Q n ≤ (CE n).S.scalar (parabolicTime (tsel n) (Q n) s) y := by
      rw [parabolicSolution_scalar] at hy'
      have hmul := mul_le_mul_of_nonneg_right hy' (hQpos n).le
      have hcancel : (Q n)⁻¹ * (CE n).S.scalar (parabolicTime (tsel n) (Q n) s) y * Q n =
          (CE n).S.scalar (parabolicTime (tsel n) (Q n) s) y := by
        field_simp
      rw [hcancel] at hmul
      exact hmul
    have hsrc := hgood n y (parabolicTime (tsel n) (Q n) s)
      (by rw [← hQ n]; exact hparaWin n s hmem2) (by rw [← hQ n]; exact hyQ)
    have hres := (orientedWitness_paraSolution_iff (CE n).S (CE n).orientation
      (hQpos n) (htcar n) s y small kappa).mpr hsrc
    refine orientedWitness_timeRestrict _ hmem2 ?_ hres
    intro u hu
    have hRpos : (0:ℝ) < small * 2 := by linarith
    have hRle : small * 2 ≤ small *
        (parabolicSolution (CE n).S (tsel n) (Q n) (hQpos n) (htcar n)).scalar s y := by
      nlinarith [hy']
    have hinvle : (small * (parabolicSolution (CE n).S (tsel n) (Q n) (hQpos n)
        (htcar n)).scalar s y)⁻¹ ≤ (small * 2)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one hRpos hRle
    have hhalf : (small * 2)⁻¹ ≤ adapterDepth small n := by
      refine le_trans ?_ (modelDepth_le_adapterDepth small n)
      have hm : modelDepth small = small⁻¹ := rfl
      rw [hm, mul_comm, mul_inv]
      have h2 : (2:ℝ)⁻¹ ≤ 1 := by norm_num
      have hpos : (0:ℝ) < small⁻¹ := inv_pos.mpr hsmall
      nlinarith
    exact ⟨by linarith [hu.1, hs.1], le_trans hu.2 hs.2⟩
  · intro n hcontra
    refine hbadsel n ?_
    have h1 := orientedWitness_of_timeRestrict (fun s hs => hcarSub n s hs) hcontra
    have h2 := (orientedWitness_paraSolution_iff (CE n).S (CE n).orientation
      (hQpos n) (htcar n) 0 (xsel n) small kappa).mp h1
    rwa [parabolicTime_zero] at h2

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SelectedCountersequenceAdapter.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NormalizedRescaling.lean ======
section


noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff ENNReal
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle



private abbrev normalizedTerminalCurvatureRescale
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : FlowSequence.{u})
    (depth scale : ℕ → ℝ) (hdepth : ∀ i, 0 < depth i) (hscale : ∀ i, 0 < scale i)
    (hcarrier : ∀ i, (X.interval i).carrier = Icc (-(2 * depth i)) 0)
    (hregular : ∀ i, (X.interval i).regular = Ioo (-(2 * depth i)) 0)
    (hconnected : ∀ i, ConnectedSpace (X.term i).M)
    (orientation : ∀ i, TangentOrientationSection (X.term i).M)
    (hcomplete : ∀ i t, t ∈ (X.interval i).carrier → MetricComplete ((X.term i).atTime t))
    (hsource : ∀ i, ∃ C : ℝ, PointedFlowRmNormSqBounded (X.term i) C)
    (hnoncollapse : ∀ i, ParabolicallyKappaNoncollapsedBelowScale (X.term i).S
      (modelNoncollapseFactor * kappa) (Real.sqrt (scale i) * sigma))
    (hpinching : ∀ i, PhiAlmostNonnegative (X.term i).S (X.interval i).carrier
      (rescalePinchingFunction (scale i) Phi))
    (hgood : ∀ i t, t ∈ Icc (-depth i) 0 → ∀ x,
      2 ≤ (X.term i).S.scalar t x → OrientedWitness (X.term i).S (orientation i) eps kappa x t)
    (x : ∀ i, (X.term i).M) (hQ : ∀ i, 1 ≤ (X.term i).S.scalar 0 (x i))
    (hbuffer : ∀ i, modelDepth eps ≤ (X.term i).S.scalar 0 (x i) * depth i)
    (hdepthlim : Tendsto (fun i => (X.term i).S.scalar 0 (x i) * depth i) atTop atTop)
    (hscalelim : Tendsto (fun i => (X.term i).S.scalar 0 (x i) * scale i) atTop atTop) :
    NormalizedSequence.{u} eps kappa sigma Phi := by
  have hzero (i) : (0 : ℝ) ∈ (X.interval i).carrier := by
    rw [hcarrier]
    exact ⟨by linarith [hdepth i], le_rfl⟩
  exact {
  toFlowSequence := X.terminalCurvatureRescale x
    (fun i => lt_of_lt_of_le zero_lt_one (hQ i)) hzero
  depth i := (X.term i).S.scalar 0 (x i) * depth i
  scale i := (X.term i).S.scalar 0 (x i) * scale i
  depth_pos i := mul_pos (lt_of_lt_of_le zero_lt_one (hQ i)) (hdepth i)
  depth_buffer := hbuffer
  scale_pos i := mul_pos (lt_of_lt_of_le zero_lt_one (hQ i)) (hscale i)
  depth_tendsto := hdepthlim
  scale_tendsto := hscalelim
  carrier_eq i := by
    ext s
    simp only [FlowSequence.terminalCurvatureRescale, parabolicInterval_carrier, mem_ofPred_eq, hcarrier, mem_Icc,
      parabolicTime, zero_add]
    have hp := lt_of_lt_of_le zero_lt_one (hQ i)
    rw [le_div_iff₀ hp, div_le_iff₀ hp]
    ring_nf
  regular_eq i := by
    ext s
    simp only [FlowSequence.terminalCurvatureRescale, parabolicInterval_regular, mem_ofPred_eq, hregular, mem_Ioo,
      parabolicTime, zero_add]
    have hp := lt_of_lt_of_le zero_lt_one (hQ i)
    rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
    ring_nf
  connected i := hconnected i
  orientation i := orientation i
  complete i s hs := by
    have hc : RiemannianMetricComplete ((X.term i).S.base.metric
        (parabolicTime 0 ((X.term i).S.scalar 0 (x i)) s)) := ⟨hcomplete i _ hs⟩
    exact (hc.of_lower (lt_of_lt_of_le zero_lt_one (hQ i)) (fun _ _ => le_rfl)).complete
  source_bound i := by
    obtain ⟨C, hC⟩ := hsource i
    refine ⟨((X.term i).S.scalar 0 (x i))⁻¹ ^ 2 * C, fun s hs y => ?_⟩
    exact (parabolicRmNormSq (X.term i).S 0 ((X.term i).S.scalar 0 (x i))
      (lt_of_lt_of_le zero_lt_one (hQ i)) (hzero i) s y).le.trans
      (mul_le_mul_of_nonneg_left (hC _ hs y) (sq_nonneg _))
  base_one i := by
    change (parabolicSolution (X.term i).S 0 ((X.term i).S.scalar 0 (x i))
      (lt_of_lt_of_le zero_lt_one (hQ i)) (hzero i)).scalar 0 (x i) = 1
    simp only [parabolicSolution_scalar, parabolicTime_zero,
      inv_mul_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one (hQ i)))]
  noncollapse i := by
    rw [← recentered_noncollapse_scale (lt_of_lt_of_le zero_lt_one (hQ i)).le]
    exact parabolicallyKappaNoncollapsedBelowScale_parabolicSolution (X.term i).S 0
      ((X.term i).S.scalar 0 (x i)) (lt_of_lt_of_le zero_lt_one (hQ i)) (hzero i) _
      (Real.sqrt (scale i) * sigma) (hnoncollapse i)
  pinching i := by
    rw [← rescalePinchingFunction_rescale]
    exact phiAlmostNonnegative_paraSolution (X.term i).S
      (lt_of_lt_of_le zero_lt_one (hQ i)) (hzero i) (hpinching i)
  higher_good i s hs y hy := by
    have hp := lt_of_lt_of_le zero_lt_one (hQ i)
    apply (orientedWitness_paraSolution_iff (X.term i).S (orientation i)
      hp (hzero i) s y eps kappa).mpr
    apply hgood i
    · change -depth i ≤ 0 + s / _ ∧ 0 + s / _ ≤ 0
      simp only [zero_add]
      rw [le_div_iff₀ hp, div_le_iff₀ hp]
      constructor <;> nlinarith [hs.1, hs.2]
    · change 2 ≤ (parabolicSolution (X.term i).S 0 ((X.term i).S.scalar 0 (x i))
        hp (hzero i)).scalar s y at hy
      simp only [parabolicSolution_scalar] at hy
      rw [← div_eq_inv_mul, le_div_iff₀ hp] at hy
      exact (by linarith [hQ i] : 2 ≤ 2 * (X.term i).S.scalar 0 (x i)).trans hy
 }

theorem FlowSequence.exists_normalized_terminalCurvatureRescale_of_pos_lower_bounds
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ} (X : FlowSequence.{u})
    (depth scale : ℕ → ℝ) {H0 S0 : ℝ} (hH0 : 0 < H0) (hS0 : 0 < S0)
    (hdepth : ∀ i, H0 ≤ depth i) (hscale : ∀ i, S0 ≤ scale i)
    (hcarrier : ∀ i, (X.interval i).carrier = Icc (-(2 * depth i)) 0)
    (hregular : ∀ i, (X.interval i).regular = Ioo (-(2 * depth i)) 0)
    (hconnected : ∀ i, ConnectedSpace (X.term i).M)
    (orientation : ∀ i, TangentOrientationSection (X.term i).M)
    (hcomplete : ∀ i t, t ∈ (X.interval i).carrier → MetricComplete ((X.term i).atTime t))
    (hsource : ∀ i, ∃ C : ℝ, PointedFlowRmNormSqBounded (X.term i) C)
    (hnoncollapse : ∀ i, ParabolicallyKappaNoncollapsedBelowScale (X.term i).S
      (modelNoncollapseFactor * kappa) (Real.sqrt (scale i) * sigma))
    (hpinching : ∀ i, PhiAlmostNonnegative (X.term i).S (X.interval i).carrier
      (rescalePinchingFunction (scale i) Phi))
    (hgood : ∀ i t, t ∈ Icc (-depth i) 0 → ∀ x,
      2 ≤ (X.term i).S.scalar t x → OrientedWitness (X.term i).S (orientation i) eps kappa x t)
    (x : ∀ i, (X.term i).M)
    (hQ : Tendsto (fun i => (X.term i).S.scalar 0 (x i)) atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∃ (hpos : ∀ i, 0 < (X.term (k i)).S.scalar 0 (x (k i)))
        (hzero : ∀ i, (0 : ℝ) ∈ (X.interval (k i)).carrier),
      ∃ Y : NormalizedSequence.{u} eps kappa sigma Phi,
        Y.toFlowSequence = (X.reindex k).terminalCurvatureRescale (fun i => x (k i)) hpos hzero ∧
        (∀ i, Y.depth i = (X.term (k i)).S.scalar 0 (x (k i)) * depth (k i)) ∧
        (∀ i, Y.scale i = (X.term (k i)).S.scalar 0 (x (k i)) * scale (k i)) := by
  have hlarge : ∀ᶠ i in atTop, 1 ≤ (X.term i).S.scalar 0 (x i) ∧
      modelDepth eps ≤ (X.term i).S.scalar 0 (x i) * depth i := by
    filter_upwards [hQ.eventually_ge_atTop 1,
      (hQ.atTop_mul_const hH0).eventually_ge_atTop (modelDepth eps)] with i hi hd
    exact ⟨hi, hd.trans (mul_le_mul_of_nonneg_left (hdepth i) (zero_lt_one.trans_le hi).le)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlarge
  let k : ℕ → ℕ := fun i => i + N
  have hk : StrictMono k := fun _ _ hij => Nat.add_lt_add_right hij N
  have hkN (i) : N ≤ k i := Nat.le_add_left N i
  have hQ1 (i) : 1 ≤ (X.term (k i)).S.scalar 0 (x (k i)) := (hN (k i) (hkN i)).1
  have hpos (i) : 0 < (X.term (k i)).S.scalar 0 (x (k i)) := zero_lt_one.trans_le (hQ1 i)
  have hzero (i) : (0 : ℝ) ∈ (X.interval (k i)).carrier := by
    rw [hcarrier]
    exact ⟨by linarith [hdepth (k i)], le_rfl⟩
  have hdepthlim : Tendsto (fun i => (X.term (k i)).S.scalar 0 (x (k i)) * depth (k i))
      atTop atTop := by
    apply tendsto_atTop_mono _ ((hQ.comp hk.tendsto_atTop).atTop_mul_const hH0)
    intro i
    exact mul_le_mul_of_nonneg_left (hdepth (k i)) (hpos i).le
  have hscalelim : Tendsto (fun i => (X.term (k i)).S.scalar 0 (x (k i)) * scale (k i))
      atTop atTop := by
    apply tendsto_atTop_mono _ ((hQ.comp hk.tendsto_atTop).atTop_mul_const hS0)
    intro i
    exact mul_le_mul_of_nonneg_left (hscale (k i)) (hpos i).le
  let Y := normalizedTerminalCurvatureRescale (X.reindex k)
    (depth ∘ k) (scale ∘ k) (fun i => hH0.trans_le (hdepth (k i)))
    (fun i => hS0.trans_le (hscale (k i))) (fun i => hcarrier (k i))
    (fun i => hregular (k i)) (fun i => hconnected (k i)) (fun i => orientation (k i))
    (fun i => hcomplete (k i)) (fun i => hsource (k i)) (fun i => hnoncollapse (k i))
    (fun i => hpinching (k i)) (fun i => hgood (k i)) (fun i => x (k i)) hQ1
    (fun i => (hN (k i) (hkN i)).2) hdepthlim hscalelim
  exact ⟨k, hk, hpos, hzero, Y, rfl, fun _ => rfl, fun _ => rfl⟩

namespace NormalizedSequence
variable {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}

def terminalCurvatureRescale (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (x : ∀ i, (X.term i).M) (hQ : ∀ i, 1 ≤ (X.term i).S.scalar 0 (x i)) :
    NormalizedSequence.{u} eps kappa sigma Phi :=
  normalizedTerminalCurvatureRescale X.toFlowSequence X.depth X.scale X.depth_pos X.scale_pos
    X.carrier_eq X.regular_eq X.connected X.orientation X.complete X.source_bound
    X.noncollapse X.pinching X.higher_good x hQ
    (fun i => (X.depth_buffer i).trans (le_mul_of_one_le_left (X.depth_pos i).le (hQ i)))
    (tendsto_atTop_mono (fun i => le_mul_of_one_le_left (X.depth_pos i).le (hQ i)) X.depth_tendsto)
    (tendsto_atTop_mono (fun i => le_mul_of_one_le_left (X.scale_pos i).le (hQ i)) X.scale_tendsto)

@[simp] theorem terminalCurvatureRescale_toFlowSequence
    (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (x : ∀ i, (X.term i).M) (hQ : ∀ i, 1 ≤ (X.term i).S.scalar 0 (x i)) :
    (X.terminalCurvatureRescale x hQ).toFlowSequence =
      X.toFlowSequence.terminalCurvatureRescale x
        (fun i => zero_lt_one.trans_le (hQ i))
        (fun i => by rw [X.carrier_eq]; exact ⟨by linarith [X.depth_pos i], le_rfl⟩) := rfl

end NormalizedSequence
end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NormalizedRescaling.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NormalizedSourceComparison.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_terminal_rescaled_source_comparison
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (L : PointedRiemannianManifold.{u, 0, 0} I3)
    (maps : PointedRiemannianConvergenceMaps (X.toFlowSequence.atTime 0) L f)
    (conv : MetricConvergenceData maps)
    (hcanonical : ∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i)
    (W : TopologicalSpace.Opens L.M) (x : ℕ → W)
    {R : ℝ} (hR : 0 < R)
    (hQ : ∀ n, 2 ≤ metricScalarAt L.metric (x n : L.M))
    (hcompact : ∀ n, IsCompact (riemannianClosedBallOf (L.metric.restrictOpen W) (x n)
      (4 * R / Real.sqrt (metricScalarAt L.metric (x n : L.M))))) :
    ∃ k : ℕ → ℕ, ∃ hk : StrictMono k,
      ∃ hq : ∀ n, 1 ≤ (X.term (f (k n))).S.scalar 0
        (maps.partialDiffeomorph (k n) (x n : L.M)),
      let q : ℕ → ℝ := fun n => (X.term (f (k n))).S.scalar 0
        (maps.partialDiffeomorph (k n) (x n : L.M))
      let G := fun n => scaleMetric (q n) (lt_of_lt_of_le zero_lt_one (hq n))
        (L.metric.restrictOpen W)
      let Y := (X.reindex (f ∘ k) (hf.comp hk)).terminalCurvatureRescale
        (fun n => maps.partialDiffeomorph (k n) (x n : L.M)) hq
      let H := fun n => (Y.term n).S.base.metric 0
      let inc := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := I3) W ⟨x 0⟩
      let F := fun n => inc.trans (maps.partialDiffeomorph (k n))
      Tendsto (fun n => q n / metricScalarAt L.metric (x n : L.M)) atTop (𝓝 1) ∧
      ∀ n, IsCompact (riemannianClosedBallOf (G n) (x n) R) ∧
        riemannianClosedBallOf (G n) (x n) R ⊆ (F n).source ∧
        (∀ y ∈ riemannianClosedBallOf (G n) (x n) R, ∀ v : TangentSpace I3 y,
          (1 - 1 / ((n : ℝ) + 2)) * (G n).inner y v v ≤
            (H n).inner (F n y) (mfderiv I3 I3 (F n) y v) (mfderiv I3 I3 (F n) y v) ∧
          (H n).inner (F n y) (mfderiv I3 I3 (F n) y v) (mfderiv I3 I3 (F n) y v) ≤
            (1 + 1 / ((n : ℝ) + 2)) * (G n).inner y v v) ∧
        riemannianClosedBallOf (H n) (F n (x n)) (R / 4) ⊆
          (F n) '' riemannianClosedBallOf (G n) (x n) R ∧
        (∀ y ∈ riemannianClosedBallOf (G n) (x n) (R / 8),
          ∀ z ∈ riemannianClosedBallOf (G n) (x n) (R / 8),
            Real.sqrt (1 - 1 / ((n : ℝ) + 2)) * metricDistance (G n) y z ≤
              metricDistance (H n) (F n y) (F n z) ∧
            metricDistance (H n) (F n y) (F n z) ≤
              Real.sqrt (1 + 1 / ((n : ℝ) + 2)) * metricDistance (G n) y z) := by
  obtain ⟨k, hk, hq, hcomp⟩ := exists_scalar_rescaled_source_comparison
    (X.toFlowSequence.atTime 0) f L maps conv hcanonical W x hR hQ hcompact
  refine ⟨k, hk, hq, ?_⟩
  dsimp only
  simpa only [NormalizedSequence.terminalCurvatureRescale, FlowSequence.terminalCurvatureRescale,
    NormalizedSequence.reindex, parabolicSolution_metric, parabolicTime_zero, Function.comp_apply,
    metricDistance, FlowSequence.atTime, PointedFlowData.atTime, SolutionOn.scalar,
    SolutionFamily.scalar, metricScalarAt, parabolicSolution, parabolicFamily, parabolicTime,
    zero_add, zero_div, SolutionOn.family_metric] using! hcomp

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NormalizedSourceComparison.lean ======
