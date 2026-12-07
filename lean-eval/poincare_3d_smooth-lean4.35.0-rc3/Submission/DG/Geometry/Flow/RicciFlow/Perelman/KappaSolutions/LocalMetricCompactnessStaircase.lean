-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/LocalInjectivityRadiusDecaySeqBall.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/LocalMetricCompactnessSeed.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/LocalMetricCompactnessStaircase.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalInjectivityRadiusDecay
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Bounds.BallGeometry
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Compactness.BoundedGeometry
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.PairwiseApproximation.BoundedGeometry

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/LocalInjectivityRadiusDecaySeqBall.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Set Manifold MeasureTheory Metric Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance seqBallInjectivityMeasurableSpaceE : MeasurableSpace E := borel E
private local instance seqBallInjectivityBorelE : BorelSpace E := ⟨rfl⟩

theorem exists_uniform_injectivity_radius_on_ball_of_seqBallGeometry
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k : Nat,
      let _ : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (hinj : BaseInjBound (I := I) X)
    (hball : SeqBallGeometry (I := I) X)
    (A : Real) (hA : 0 < A) :
    ∃ ρ : Real, 0 < ρ ∧ ∀ᶠ i in atTop,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      let _ : EMetricSpace (X.obj i).M := (X.obj i).emetricSpace (I := I)
      ∀ x : (X.obj i).M,
        edist (X.obj i).basepoint x ≤ ENNReal.ofReal A →
          HasInjRadiusAt (I := I) (X.obj i) x ρ := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * A + 3)
  let σ : Nat → Nat := fun k => N + k
  let X' := X.subseq σ
  have hcomplete' : SeqMetricComplete (I := I) X' := hcomplete.subseq σ
  have hconn' : ∀ k : Nat,
      let _ : TopologicalSpace (X'.obj k).M := (X'.obj k).topology
      ConnectedSpace (X'.obj k).M := PointedRiemannianSeq.connected_subseq hconn σ
  have hinj' : BaseInjBound (I := I) X' := hinj.subseq σ
  have hrm' : ∀ k : Nat,
      letI : TopologicalSpace (X'.obj k).M := (X'.obj k).topology
      letI : ChartedSpace H (X'.obj k).M := (X'.obj k).charted
      letI : IsManifold I ∞ (X'.obj k).M := (X'.obj k).smooth
      letI : T2Space (X'.obj k).M := (X'.obj k).t2
      letI : EMetricSpace (X'.obj k).M := (X'.obj k).emetricSpace (I := I)
      ∀ y : (X'.obj k).M,
        edist (X'.obj k).basepoint y ≤ ENNReal.ofReal (2 * A + 3) →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) (X'.obj k).metric y 4
          (metricRm04At (I := I) (M := (X'.obj k).M) (X'.obj k).metric y)) ≤
            hball.C N 0 := by
    intro k
    let : TopologicalSpace (X'.obj k).M := (X'.obj k).topology
    let : ChartedSpace H (X'.obj k).M := (X'.obj k).charted
    let : IsManifold I ∞ (X'.obj k).M := (X'.obj k).smooth
    let : T2Space (X'.obj k).M := (X'.obj k).t2
    let : EMetricSpace (X'.obj k).M := (X'.obj k).emetricSpace (I := I)
    intro y hy
    have hy' : riemannianEDistOf (I := I) (X'.obj k).metric
        (X'.obj k).basepoint y ≤ ENNReal.ofReal (N : Real) := by
      rw [PointedRiemannianManifold.riemannianEDistOf_eq_edist (I := I) (X'.obj k)]
      exact hy.trans (ENNReal.ofReal_le_ofReal hN)
    have hjet := hball.bound N 0 (σ k) (Nat.le_add_right N k) y hy'
    exact (normSq0S_metricRm04At_le_curvDerivNorm (I := I) (X'.obj k).metric y).trans hjet
  have hpull' : ∀ k : Nat,
      letI : TopologicalSpace (X'.obj k).M := (X'.obj k).topology
      letI : ChartedSpace H (X'.obj k).M := (X'.obj k).charted
      letI : IsManifold I ∞ (X'.obj k).M := (X'.obj k).smooth
      letI : SigmaCompactSpace (X'.obj k).M := (X'.obj k).sigmaCompact
      letI : T2Space (X'.obj k).M := (X'.obj k).t2
      letI : T2Space (TangentBundle I (X'.obj k).M) := (X'.obj k).t2TangentBundle
      letI : RiemannianBundle (fun y : (X'.obj k).M => TangentSpace I y) :=
        (X'.obj k).riemBundle (I := I)
      letI : (y : (X'.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
        (X'.obj k).riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
          (fun y : (X'.obj k).M => TangentSpace I y) := (X'.obj k).riemBundle_cont (I := I)
      letI : EMetricSpace (X'.obj k).M := (X'.obj k).emetricSpace (I := I)
      letI : CompleteSpace (X'.obj k).M :=
        MetricComplete.complete (I := I) (X'.obj k) (hcomplete'.complete k)
      letI : IsRiemannianManifold I (X'.obj k).M := ⟨fun _ _ => rfl⟩
      ∀ (x : (X'.obj k).M)
        (hEnorm : ∀ (y : (X'.obj k).M) (w : TangentSpace I y),
          ‖w‖ₑ = ENNReal.ofReal (Real.sqrt ((X'.obj k).metric.inner y w w)))
        (q R : Real), 0 ≤ q → 0 < R →
        (∀ z, z ∈ Metric.ball (0 : E) R → z ≠ 0 →
          ∀ t, t ∈ Set.Ioo (0 : Real) 1 →
            ¬ IsConjVec (I := I) (X'.obj k).metric hEnorm x
              ((t • normalFrame (I := I) (X'.obj k).metric x z : TangentSpace I x) : E)) →
        ricciBoundedBelowOn (I := I) (X'.obj k).metric
          {y : (X'.obj k).M | riemannianEDist I x y < ENNReal.ofReal R}
          (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2)) →
        intrinsicPullVol (I := I) (X'.obj k).metric hEnorm x R ≤
          (MeasureTheory.volume : MeasureTheory.Measure E).toSphere Set.univ *
            ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank Real E - 1) R) := by
    intro k
    let : TopologicalSpace (X'.obj k).M := (X'.obj k).topology
    let : ChartedSpace H (X'.obj k).M := (X'.obj k).charted
    let : IsManifold I ∞ (X'.obj k).M := (X'.obj k).smooth
    let : SigmaCompactSpace (X'.obj k).M := (X'.obj k).sigmaCompact
    let : T2Space (X'.obj k).M := (X'.obj k).t2
    let : T2Space (TangentBundle I (X'.obj k).M) := (X'.obj k).t2TangentBundle
    let : RiemannianBundle (fun y : (X'.obj k).M => TangentSpace I y) :=
      (X'.obj k).riemBundle (I := I)
    let : (y : (X'.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
      (X'.obj k).riemInner (I := I)
    let : IsContinuousRiemannianBundle E
        (fun y : (X'.obj k).M => TangentSpace I y) := (X'.obj k).riemBundle_cont (I := I)
    let : EMetricSpace (X'.obj k).M := (X'.obj k).emetricSpace (I := I)
    let : CompleteSpace (X'.obj k).M :=
      MetricComplete.complete (I := I) (X'.obj k) (hcomplete'.complete k)
    let : IsRiemannianManifold I (X'.obj k).M := ⟨fun _ _ => rfl⟩
    intro x hEnorm q R hq hR hno hRic
    exact intrinsicPullVol_le_hyperbolic_of_ricciBoundedBelowOn
      (I := I) (X'.obj k).metric hEnorm x hq hR hno hRic
  obtain ⟨ρ, hρ, hdec⟩ :=
    exists_pos_injectivity_radius_on_ball (I := I) X' hcomplete' hconn' hinj' A hA
      (hball.C N 0) (hball.nonneg N 0) hrm' hpull'
  refine ⟨ρ, hρ, ?_⟩
  refine Filter.eventually_atTop.mpr ⟨N, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact hdec k

end CheegerGromovCompactness
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/LocalInjectivityRadiusDecaySeqBall.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/LocalMetricCompactnessSeed.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_local_pointed_metric_compactness_of_metricCompactSeed
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hseed : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ b : MetricCompactSeed (I := I) (X.subseq φ),
        Nonempty (BoundedGeometryNormalChartData (I := I) (X.subseq φ) b.decay)) :
    ∃ P : MetricCompactLimit (I := I) X,
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k : ℕ,
        let D := P.convergence.metrics.domain k
        let _ : TopologicalSpace (MetricSourceDomain (I := I) P.maps k) := D.topology
        let _ : ChartedSpace H (MetricSourceDomain (I := I) P.maps k) := D.charted
        let _ : IsManifold I ∞ (MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) := by
  classical
  obtain ⟨φ, hφ, b, hd⟩ := hseed
  have hcomplete' : SeqMetricComplete (I := I) (X.subseq φ) := hcomplete.subseq φ
  have hconnected' : ∀ i : ℕ,
      let _ : TopologicalSpace ((X.subseq φ).obj i).M := ((X.subseq φ).obj i).topology
      ConnectedSpace ((X.subseq φ).obj i).M :=
    PointedRiemannianSeq.connected_subseq hconnected φ
  let C : CanonicalMetricCompactness (I := I) (X.subseq φ) :=
    b.higherRegularityCanonicalMetricCompactness (Classical.choice hd) hcomplete' hconnected'
  have hCconnected : let _ : TopologicalSpace C.compactness.limit.M :=
      C.compactness.limit.topology
      ConnectedSpace C.compactness.limit.M :=
    b.higher_regularity_canonical_metric_compactness_connected (Classical.choice hd)
      hcomplete' hconnected'
  let C₀ : CanonicalMetricCompactness (I := I) X := C.ofSubsequence φ hφ
  refine ⟨C₀.compactness, C₀.domain_eq_canonical, C₀.reference_eq_limit, ?_⟩
  change @ConnectedSpace C.compactness.limit.M C.compactness.limit.topology
  exact hCconnected

theorem exists_metricCompactSeed_of_seqBoundedGeometry
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hgeom : SeqBoundedGeometry (I := I) X)
    (hinj : BaseInjBound (I := I) X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ b : MetricCompactSeed (I := I) (X.subseq φ),
        Nonempty (BoundedGeometryNormalChartData (I := I) (X.subseq φ) b.decay) := by
  classical
  let b : MetricCompactSeed (I := I) X :=
    metricCompactSeedOfBoundedGeometry (I := I) X hcomplete hgeom hinj hconnected
  have hd : Nonempty (BoundedGeometryNormalChartData (I := I) X b.decay) :=
    nonempty_bounded_geometry_normal_chart_data (I := I) X hcomplete hconnected hgeom
      b.decay b.realizes
  exact ⟨id, strictMono_id, b, hd⟩

theorem exists_local_pointed_metric_compactness_of_local_boundedGeometry_frontier
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hinj : BaseInjBound (I := I) X)
    (hjets : ∀ A : ℝ, 0 < A → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
        let _ : ChartedSpace H (X.obj i).M := (X.obj i).charted
        let _ : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
        let _ : T2Space (X.obj i).M := (X.obj i).t2
        let _ : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
        ∀ x : (X.obj i).M,
          riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint x ≤
            ENNReal.ofReal A → curvDerivNorm (I := I) p (X.obj i).metric x ≤ C)
    (hfrontier : ∀ Y : PointedRiemannianSeq.{u, uE, uH} (I := I),
      SeqMetricComplete (I := I) Y →
      (∀ i : ℕ,
        let _ : TopologicalSpace (Y.obj i).M := (Y.obj i).topology
        ConnectedSpace (Y.obj i).M) →
      BaseInjBound (I := I) Y →
      Nonempty (SeqBallGeometry (I := I) Y) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ b : MetricCompactSeed (I := I) (Y.subseq ψ),
          Nonempty (BoundedGeometryNormalChartData (I := I) (Y.subseq ψ) b.decay)) :
    ∃ P : MetricCompactLimit (I := I) X,
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k : ℕ,
        let D := P.convergence.metrics.domain k
        let _ : TopologicalSpace (MetricSourceDomain (I := I) P.maps k) := D.topology
        let _ : ChartedSpace H (MetricSourceDomain (I := I) P.maps k) := D.charted
        let _ : IsManifold I ∞ (MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) := by
  obtain ⟨φ, hφ, hball⟩ := exists_subseq_seqBallGeometry_of_local_jets (I := I) X hjets
  have hcomplete' : SeqMetricComplete (I := I) (X.subseq φ) := hcomplete.subseq φ
  have hconnected' : ∀ i : ℕ,
      let _ : TopologicalSpace ((X.subseq φ).obj i).M := ((X.subseq φ).obj i).topology
      ConnectedSpace ((X.subseq φ).obj i).M :=
    PointedRiemannianSeq.connected_subseq hconnected φ
  have hinj' : BaseInjBound (I := I) (X.subseq φ) := hinj.subseq φ
  obtain ⟨ψ, hψ, b, hd⟩ := hfrontier (X.subseq φ) hcomplete' hconnected' hinj' hball
  refine exists_local_pointed_metric_compactness_of_metricCompactSeed X hcomplete hconnected
    ⟨fun i => φ (ψ i), hφ.comp hψ, b, hd⟩

theorem exists_subseq_seqBallGeometry_and_uniform_injectivityRadius_of_local_jets
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hinj : BaseInjBound (I := I) X)
    (hjets : ∀ A : ℝ, 0 < A → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
        let _ : ChartedSpace H (X.obj i).M := (X.obj i).charted
        let _ : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
        let _ : T2Space (X.obj i).M := (X.obj i).t2
        let _ : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
        ∀ x : (X.obj i).M,
          riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint x ≤
            ENNReal.ofReal A → curvDerivNorm (I := I) p (X.obj i).metric x ≤ C)
    (A : ℝ) (hA : 0 < A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Nonempty (SeqBallGeometry (I := I) (X.subseq φ)) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop,
        let _ : TopologicalSpace ((X.subseq φ).obj j).M := ((X.subseq φ).obj j).topology
        let _ : EMetricSpace ((X.subseq φ).obj j).M :=
          ((X.subseq φ).obj j).emetricSpace (I := I)
        ∀ x : ((X.subseq φ).obj j).M,
          edist ((X.subseq φ).obj j).basepoint x ≤ ENNReal.ofReal A →
            HasInjRadiusAt (I := I) ((X.subseq φ).obj j) x ρ := by
  obtain ⟨φ, hφ, hball⟩ := exists_subseq_seqBallGeometry_of_local_jets (I := I) X hjets
  have hcomplete' : SeqMetricComplete (I := I) (X.subseq φ) := hcomplete.subseq φ
  have hconnected' : ∀ i : ℕ,
      let _ : TopologicalSpace ((X.subseq φ).obj i).M := ((X.subseq φ).obj i).topology
      ConnectedSpace ((X.subseq φ).obj i).M :=
    PointedRiemannianSeq.connected_subseq hconnected φ
  have hinj' : BaseInjBound (I := I) (X.subseq φ) := hinj.subseq φ
  obtain ⟨ρ, hρ, hρev⟩ :=
    exists_uniform_injectivity_radius_on_ball_of_seqBallGeometry (I := I) (X.subseq φ)
      hcomplete' hconnected' hinj' (Classical.choice hball) A hA
  exact ⟨φ, hφ, hball, ρ, hρ, hρev⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/LocalMetricCompactnessSeed.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/LocalMetricCompactnessStaircase.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

def StaircaseMetricCompactSeedFrontier
    (Y : PointedRiemannianSeq.{u, uE, uH} (I := I)) : Prop :=
  SeqMetricComplete (I := I) Y →
  (∀ i : ℕ,
    let _ : TopologicalSpace (Y.obj i).M := (Y.obj i).topology
    ConnectedSpace (Y.obj i).M) →
  BaseInjBound (I := I) Y →
  Nonempty (SeqBallGeometry (I := I) Y) →
  ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∃ b : MetricCompactSeed (I := I) (Y.subseq ψ),
      Nonempty (BoundedGeometryNormalChartData (I := I) (Y.subseq ψ) b.decay)

def StaircaseApproximateIsometryFrontier
    (Y : PointedRiemannianSeq.{u, uE, uH} (I := I)) : Prop :=
  (hcomplete : SeqMetricComplete (I := I) Y) →
  (hconnected : ∀ i : ℕ,
    let _ : TopologicalSpace (Y.obj i).M := (Y.obj i).topology
    ConnectedSpace (Y.obj i).M) →
  (_hinj : BaseInjBound (I := I) Y) →
  (_hball : Nonempty (SeqBallGeometry (I := I) Y)) →
  HasSubsequencePairwiseApproximateIsometries (I := I) Y
    (fun k => properMetricOn (I := I) (Y.obj k) (hcomplete.complete k) (hconnected k))

theorem exists_local_pointed_metric_compactness_of_staircaseApproximateIsometryFrontier
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hinj : BaseInjBound (I := I) X)
    (hjets : ∀ A : ℝ, 0 < A → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
        let _ : ChartedSpace H (X.obj i).M := (X.obj i).charted
        let _ : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
        let _ : T2Space (X.obj i).M := (X.obj i).t2
        let _ : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
        ∀ x : (X.obj i).M,
          riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint x ≤
            ENNReal.ofReal A → curvDerivNorm (I := I) p (X.obj i).metric x ≤ C)
    (hfrontier : ∀ Y : PointedRiemannianSeq.{u, uE, uH} (I := I),
      StaircaseApproximateIsometryFrontier (I := I) Y) :
    ∃ P : MetricCompactLimit (I := I) X,
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k : ℕ,
        let D := P.convergence.metrics.domain k
        let _ : TopologicalSpace (MetricSourceDomain (I := I) P.maps k) := D.topology
        let _ : ChartedSpace H (MetricSourceDomain (I := I) P.maps k) := D.charted
        let _ : IsManifold I ∞ (MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) := by
  obtain ⟨φ, hφ, hball⟩ := exists_subseq_seqBallGeometry_of_local_jets (I := I) X hjets
  obtain ⟨σ, hσ, hpair⟩ :=
    hfrontier (X.subseq φ) (hcomplete.subseq φ)
      (PointedRiemannianSeq.connected_subseq hconnected φ) (hinj.subseq φ) hball
  have hpairX : HasPairwiseApproximateIsometries (I := I) (X := X.subseq (φ ∘ σ))
      (fun k => properMetricOn (I := I) (X.obj ((φ ∘ σ) k))
        (hcomplete.complete ((φ ∘ σ) k)) (hconnected ((φ ∘ σ) k))) := hpair
  obtain ⟨C⟩ :=
    exists_connectedCanonicalMetricCompactness_of_hasSubsequencePairwiseApproximateIsometries
      (I := I) X hcomplete hconnected ⟨φ ∘ σ, hφ.comp hσ, hpairX⟩
  exact ⟨C.canonical.compactness, C.canonical.domain_eq_canonical,
    C.canonical.reference_eq_limit, C.connected⟩

theorem staircaseApproximateIsometryFrontier_of_metricCompactSeedFrontier
    (hseed : ∀ Y : PointedRiemannianSeq.{u, uE, uH} (I := I),
      StaircaseMetricCompactSeedFrontier (I := I) Y) :
    ∀ Y : PointedRiemannianSeq.{u, uE, uH} (I := I),
      StaircaseApproximateIsometryFrontier (I := I) Y := by
  intro Y hcomplete hconnected hinj hball
  obtain ⟨ψ, hψ, b, hd⟩ := hseed Y hcomplete hconnected hinj hball
  obtain ⟨psi, hpsi, hpair⟩ :=
    b.exists_pairwise_approximate_isometry_subsequence_of_bounded_geometry
      (Classical.choice hd) (hcomplete.subseq ψ)
      (PointedRiemannianSeq.connected_subseq hconnected ψ)
  exact ⟨ψ ∘ psi, hψ.comp hpsi, hpair⟩

theorem hasSubsequencePairwiseApproximateIsometries_of_seqBoundedGeometry
    (Y : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) Y)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (Y.obj i).M := (Y.obj i).topology
      ConnectedSpace (Y.obj i).M)
    (hgeom : SeqBoundedGeometry (I := I) Y)
    (hinj : BaseInjBound (I := I) Y) :
    HasSubsequencePairwiseApproximateIsometries (I := I) Y
      (fun k => properMetricOn (I := I) (Y.obj k) (hcomplete.complete k) (hconnected k)) := by
  let b : MetricCompactSeed (I := I) Y :=
    metricCompactSeedOfBoundedGeometry (I := I) Y hcomplete hgeom hinj hconnected
  have hd : Nonempty (BoundedGeometryNormalChartData (I := I) Y b.decay) :=
    nonempty_bounded_geometry_normal_chart_data (I := I) Y hcomplete hconnected hgeom
      b.decay b.realizes
  obtain ⟨psi, hpsi, hpair⟩ :=
    b.exists_pairwise_approximate_isometry_subsequence_of_bounded_geometry
      (Classical.choice hd) hcomplete hconnected
  exact ⟨psi, hpsi, hpair⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/LocalMetricCompactnessStaircase.lean ======
