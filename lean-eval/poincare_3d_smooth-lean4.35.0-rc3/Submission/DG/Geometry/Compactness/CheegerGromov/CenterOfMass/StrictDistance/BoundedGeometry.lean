-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/NormalCoordinates/BoundedGeometry.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalChart/BallBounds.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/NormalCoordinates/BoundedGeometryReplay.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/StrictDistance/BoundedGeometry.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.DiagonalInverse.Branch
import Submission.DG.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.Hessian
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.Endpoint
import Submission.DG.Geometry.Comparison.Hessian.AlongGeodesic
import Submission.DG.Geometry.Compactness.CheegerGromov.CenterOfMass.Existence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/NormalCoordinates/BoundedGeometry.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold NNReal Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral.DivergenceTheorem

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

namespace BoundedGeometryNormalChartData

omit [CompleteSpace E] in
theorem halfCage_ctrl
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {ρ : Real} {y pt : (X.obj k).M} :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    0 < ρ →
    ρ ≤ (d.chart k x).radius →
    max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2) →
    y ∈ (d.chart k x).restrictBall.target ∧
      ‖(d.chart k x).inv y‖ < ρ ∧
      riemannianEDist I y pt < ENNReal.ofReal ρ := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  intro hρ hρChart hpairs
  have hy : riemannianEDist I x y < ENNReal.ofReal (ρ / 2) :=
    (le_max_left _ _).trans_lt hpairs
  have hpt : riemannianEDist I x pt < ENNReal.ofReal (ρ / 2) :=
    (le_max_right _ _).trans_lt hpairs
  have hyChart : riemannianEDist I x y <
      ENNReal.ofReal (d.chart k x).radius := by
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith))
  have hread :=
    d.toNormalChartData.mem_image_and_norm_inv_eq_riemannian_distance k hcomplete hconn x y hyChart
  have hyFin : riemannianEDist I x y ≠ (⊤ : ENNReal) :=
    ne_of_lt (hy.trans ENNReal.ofReal_lt_top)
  have hyReal : (riemannianEDist I x y).toReal < ρ / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hyFin).mp hy
  have hyTarget : y ∈ (d.chart k x).restrictBall.target := by
    exact hread.1
  have hyCoord : ‖(d.chart k x).inv y‖ < ρ := by
    rw [hread.2]
    nlinarith
  have hyx : riemannianEDist I y x < ENNReal.ofReal (ρ / 2) := by
    simpa only [riemannianEDist_comm] using hy
  have hsum : ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) =
      ENNReal.ofReal ρ := by
    calc
      ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) =
          ENNReal.ofReal (ρ / 2 + ρ / 2) :=
        (ENNReal.ofReal_add (by linarith) (by linarith)).symm
      _ = ENNReal.ofReal ρ := by ring_nf
  have hyperbolic : riemannianEDist I y pt < ENNReal.ofReal ρ := by
    calc
      riemannianEDist I y pt ≤
          riemannianEDist I y x + riemannianEDist I x pt :=
        Manifold.riemannianEDist_triangle
      _ < ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) :=
        ENNReal.add_lt_add hyx hpt
      _ = ENNReal.ofReal ρ := hsum
  exact ⟨hyTarget, hyCoord, hyperbolic⟩

omit [CompleteSpace E] in
theorem halfSqDist_contMDiffOn
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    {pt : (X.obj k).M} :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ (d.chart k x).radius →
    ContMDiffOn I 𝓘(Real) ∞ (CenterOfMass.halfSqDist pt)
      {y : (X.obj k).M |
        max (riemannianEDist I x y) (riemannianEDist I x pt) <
          ENNReal.ofReal (ρ / 2)} := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro hρ hρq hρChart
  apply IsNormalDiag.halfSqDist_contMDiffOn_of_normalDiagFence (I := I) (X.obj k)
    hcomplete hconn x (d.metricBounds k x) hq he hf
    hρ hρq
  · simpa only [metricBounds] using hρChart
  · intro y hy
    exact d.halfCage_ctrl k hcomplete hconn x hρ hρChart hy

omit [CompleteSpace E] in
theorem grad_half
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    {y pt : (X.obj k).M} :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ (d.chart k x).radius →
    max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2) →
    let B := IsNormalDiag.toBranch (I := I) (X.obj k)
      hcomplete hconn x hq he
    gradientFun (I := I) (X.obj k).metric
      (CenterOfMass.halfSqDist pt) y =
        -(show TangentSpace I y from (B.inv (y, pt)).snd) := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro hρ hρq hρChart hpairs
  let S : Set (X.obj k).M :=
    {z | max (riemannianEDist I x z) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2)}
  have hSopen : IsOpen S := by
    dsimp only [S]
    exact isOpen_lt
      ((continuous_riemannianEDist (I := I) (X.obj k).metric x).max
        continuous_const) continuous_const
  have hyS : y ∈ S := by
    change max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2)
    exact hpairs
  apply IsNormalDiag.grad_half_ctrl (I := I) (X.obj k)
    hcomplete hconn x (d.metricBounds k x) hq he hf
    hρ hρq
  · simpa only [metricBounds] using hρChart
  · exact hSopen
  · exact hyS
  · intro z hz
    exact d.halfCage_ctrl k hcomplete hconn x hρ hρChart hz

omit [CompleteSpace E] in
theorem hess_half
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    {y pt : (X.obj k).M} :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    ∀ v w : TangentSpace I y,
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ (d.chart k x).radius →
    max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2) →
    let B := IsNormalDiag.toBranch (I := I) (X.obj k)
      hcomplete hconn x hq he
    hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist pt) y v w =
      (X.obj k).metric.inner y
        ((LeviCivita (I := I) (X.obj k).metric).toFun
          (fun z =>
            -(show TangentSpace I z from (B.inv (z, pt)).snd))
          y v) w := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro v w hρ hρq hρChart hpairs
  let S : Set (X.obj k).M :=
    {z | max (riemannianEDist I x z) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2)}
  have hSopen : IsOpen S := by
    dsimp only [S]
    exact isOpen_lt
      ((continuous_riemannianEDist (I := I) (X.obj k).metric x).max
        continuous_const) continuous_const
  have hyS : y ∈ S := by
    change max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2)
    exact hpairs
  apply IsNormalDiag.hess_half_ctrl (I := I) (X.obj k)
    hcomplete hconn x (d.metricBounds k x) hq he hf v w
    hρ hρq
  · simpa only [metricBounds] using hρChart
  · exact hSopen
  · exact hyS
  · intro z hz
    exact d.halfCage_ctrl k hcomplete hconn x hρ hρChart hz

theorem inv_cov
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    {z xi : E} (hw : (z, xi) ∈ e.target) (v : E) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    z ∈ Metric.ball (0 : E) ((d.chart k x).radius / 4) →
    let c := d.chart k x
    let B := IsNormalDiag.toBranch
      (I := I) (X.obj k) hcomplete hconn x hq he
    mfderiv 𝓘(Real, E) I c.hom z
        (((DifferentialGeometry.Geometry.Curvature.metricCov (I := 𝓘(Real, E)) (M := E)
          (c.totalMetric (X.obj k).metric)).toFun
          (fun u : E => (e.symm (u, xi)).2) z) v) =
      ((DifferentialGeometry.Geometry.Curvature.metricCov
        (I := I) (M := (X.obj k).M) (X.obj k).metric).toFun
        (fun y : (X.obj k).M =>
          (B.inv (y, c.hom xi)).snd)
        (c.hom z))
        (mfderiv 𝓘(Real, E) I c.hom z v) := by
  classical
  intro hzInner
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  dsimp only
  let c := d.chart k x
  let B := IsNormalDiag.toBranch
    (I := I) (X.obj k) hcomplete hconn x hq he
  let pt : (X.obj k).M := c.hom xi
  let y0 : (X.obj k).M := c.hom z
  let Vloc : E → E := fun u => (e.symm (u, xi)).2
  let VTan : (u : E) → TangentSpace 𝓘(Real, E) u := fun u => Vloc u
  let Zloc : (y : (X.obj k).M) → TangentSpace I y := fun y =>
    show TangentSpace I y from (B.inv (y, pt)).snd
  let Umod : Set E := (fun u : E => (u, xi)) ⁻¹' e.target
  have hUopen : IsOpen Umod :=
    e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hzU : z ∈ Umod := hw
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) (X.obj k) x (e a) (c := c) =
        diagExp (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k))
          (normalTangent (I := I) (X.obj k) x a (c := c)) at heData
  have hpair : ContDiffOn Real ∞ (fun u : E => (u, xi)) Umod :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hsymm : ContDiffOn Real ∞
      (fun u : E => e.symm (u, xi)) Umod :=
    heData.2.2.2.2.1.comp hpair (fun u hu => hu)
  have hVfun : ContDiffOn Real ∞ Vloc Umod := by
    simpa only [Vloc] using hsymm.snd
  have hVsec : ContMDiffOn 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, E)) ∞
      (T% VTan) Umod := by
    exact contMDiffOn_vectorSpace_iff_contDiffOn.mpr
      (by simpa only [VTan] using hVfun)
  obtain ⟨Vexts, hVexts⟩ := exists_contMDiffSection_eqOn_nhd
    (I := 𝓘(Real, E)) (F := E) (V := TangentSpace 𝓘(Real, E))
    (n := (⊤ : ℕ∞)) (s := fun _ : Unit => VTan)
    (u := Umod) (p := z) (fun _ => hVsec) hUopen hzU
  let Vext : Cₛ^∞⟮𝓘(Real, E); E,
      (TangentSpace 𝓘(Real, E) : E → Type _)⟯ := Vexts ()
  have hVext : (fun u : E => Vext u) =ᶠ[nhds z] Vloc := by
    filter_upwards [hVexts] with u hu using hu ()
  let S : Set (X.obj k).M := (fun y : (X.obj k).M => (y, pt)) ⁻¹' B.dom
  have hSopen : IsOpen S := by
    change IsOpen ((fun y : (X.obj k).M => (y, pt)) ⁻¹' B.hom.target)
    exact B.hom.open_target.preimage (continuous_id.prodMk continuous_const)
  have htransport := IsNormalDiag.branch_coordinate_transport
    (I := I) (X.obj k) hcomplete hconn x hq he hf
  have hpairDom :
      normalPair (I := I) (X.obj k) x (z, xi) (c := c) ∈ B.dom := by
    rw [← htransport.2.1]
    exact ⟨(z, xi), hw, c.pairHome_apply (z, xi)⟩
  have hyS : y0 ∈ S := by
    change (y0, pt) ∈ B.dom
    with_unfolding_all
      exact hpairDom
  have hdom : ∀ y ∈ S, (y, pt) ∈ B.dom := fun _ hy => hy
  have hZsec : ContMDiffOn I I.tangent ∞ (T% Zloc) S :=
    B.inv_vector_contMDiffOn_at_fixed_target hdom
  obtain ⟨Zexts, hZexts⟩ := exists_contMDiffSection_eqOn_nhd
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
    (s := fun _ : Unit => Zloc)
    (u := S) (p := y0) (fun _ => hZsec) hSopen hyS
  let Zext : Cₛ^∞⟮I; E,
      (TangentSpace I : (X.obj k).M → Type _)⟯ := Zexts ()
  have hZext : (fun y : (X.obj k).M => Zext y) =ᶠ[nhds y0] Zloc := by
    filter_upwards [hZexts] with y hy using hy ()
  have hzBall : z ∈ Metric.ball (0 : E) c.radius :=
    c.inner_subset hzInner
  have hfront : Filter.Tendsto c.hom (nhds z) (nhds y0) := by
    have hc : ContinuousAt c.hom z :=
      (c.smooth_to.contMDiffAt
        (Metric.isOpen_ball.mem_nhds hzBall)).continuousAt
    with_unfolding_all
      exact hc
  have hEq :
      (fun u : E => Zext (c.hom u)) =ᶠ[nhds z]
        (fun u : E => mfderiv 𝓘(Real, E) I c.hom u (Vext u)) := by
    filter_upwards [hfront.eventually hZext, hVext,
      hUopen.mem_nhds hzU] with u huZ huV huU
    rw [huZ, huV]
    have hInv := htransport.2.2 (u, xi) huU
    have hfst := IsNormalDiag.symm_fst_eq
      (I := I) (X.obj k) hcomplete hconn x he hf huU
    have hInv' :
        B.inv (normalPair (I := I) (X.obj k) x (u, xi) (c := c)) =
          normalTangent (I := I) (X.obj k) x
            (u, (e.symm (u, xi)).2) (c := c) := by
      rw [hInv]
      congr 1
      exact Prod.ext hfst rfl
    change
      (B.inv (normalPair (I := I) (X.obj k) x (u, xi) (c := c))).snd =
        mfderiv 𝓘(Real, E) I c.hom u (Vloc u)
    rw [hInv']
    rfl
  let zInner : c.inner := ⟨z, hzInner⟩
  have hmap := c.cov_map_germ (X.obj k).metric Vext Zext zInner v
    (by simpa only [zInner] using hEq)
  have hVlocAt : MDifferentiableAt 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, E)) (T% VTan) z :=
    (hVsec.contMDiffAt
      (hUopen.mem_nhds hzU)).mdifferentiableAt (by simp)
  have hVextAt : MDifferentiableAt 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, E))
      (T% fun u : E => Vext u) z :=
    Vext.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hsrc := DifferentialGeometry.Geometry.Curvature.metricCov_congr_nhds
    (I := 𝓘(Real, E)) (M := E) (c.totalMetric (X.obj k).metric)
    hVextAt hVlocAt hVext
  have hZlocAt : MDifferentiableAt I I.tangent (T% Zloc) y0 :=
    (hZsec.contMDiffAt
      (hSopen.mem_nhds hyS)).mdifferentiableAt (by simp)
  have hZextAt : MDifferentiableAt I I.tangent
      (T% fun y : (X.obj k).M => Zext y) y0 :=
    Zext.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have htgt := DifferentialGeometry.Geometry.Curvature.metricCov_congr_nhds
    (I := I) (M := (X.obj k).M) (X.obj k).metric
    hZextAt hZlocAt hZext
  rw [hsrc, htgt] at hmap
  simpa only [c, B, Vloc, VTan, Zloc, y0, pt, zInner] using hmap

theorem hess_coord
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    {z xi : E} (hw : (z, xi) ∈ e.target) (v w : E) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let c := d.chart k x
    z ∈ Metric.ball (0 : E) (c.radius / 4) →
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ c.radius →
    max (riemannianEDist I x (c.hom z))
        (riemannianEDist I x (c.hom xi)) <
      ENNReal.ofReal (ρ / 2) →
    let dHom := mfderiv 𝓘(Real, E) I c.hom z
    hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist (c.hom xi)) (c.hom z)
        (dHom v) (dHom w) =
      -c.metric (X.obj k).metric z
        (((DifferentialGeometry.Geometry.Curvature.metricCov
          (I := 𝓘(Real, E)) (M := E)
          (c.totalMetric (X.obj k).metric)).toFun
          (fun u : E => (e.symm (u, xi)).2) z) v) w := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro hzInner hρ hρq hρChart hpairs
  let c := d.chart k x
  let B := IsNormalDiag.toBranch
    (I := I) (X.obj k) hcomplete hconn x hq he
  let pt : (X.obj k).M := c.hom xi
  let y0 : (X.obj k).M := c.hom z
  let dHom := mfderiv 𝓘(Real, E) I c.hom z
  let Z : (y : (X.obj k).M) → TangentSpace I y := fun y =>
    show TangentSpace I y from (B.inv (y, pt)).snd
  let S : Set (X.obj k).M :=
    {y | max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2)}
  have hSopen : IsOpen S := by
    dsimp only [S]
    exact isOpen_lt
      ((continuous_riemannianEDist (I := I) (X.obj k).metric x).max
        continuous_const) continuous_const
  have hyS : y0 ∈ S := by
    change max (riemannianEDist I x y0) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2)
    with_unfolding_all
      exact hpairs
  have hdom : ∀ y ∈ S, (y, pt) ∈ B.dom := by
    intro y hy
    have hctrl := d.halfCage_ctrl k hcomplete hconn x hρ hρChart
      (by
        change max (riemannianEDist I x y) (riemannianEDist I x pt) <
          ENNReal.ofReal (ρ / 2) at hy
        exact hy)
    exact
      (IsNormalDiag.inv_is_min_ctrl (I := I) (X.obj k)
        hcomplete hconn x (d.metricBounds k x) hq he hf
        hρ hρq (by simpa only [metricBounds] using hρChart)
        hctrl.1 hctrl.2.1 hctrl.2.2).choose_spec.1
  have hZat : MDifferentiableAt I I.tangent (T% Z) y0 :=
    ((B.inv_vector_contMDiffOn_at_fixed_target hdom).contMDiffAt
      (hSopen.mem_nhds hyS)).mdifferentiableAt (by simp)
  have hneg :
      (LeviCivita (I := I) (X.obj k).metric).toFun
          (fun y => -Z y) y0 (dHom v) =
        -(LeviCivita (I := I) (X.obj k).metric).toFun
          Z y0 (dHom v) := by
    have hsmul :=
      (LeviCivita (I := I) (X.obj k).metric).isCovariantDerivativeOnUniv.smul_const
        (-1 : Real) hZat
    have happ := congrArg (fun A => A (dHom v)) hsmul
    have hfun : (fun y => -Z y) = -Z := by
      funext y
      rfl
    rw [hfun]
    simpa only [Pi.smul_apply, neg_one_smul, neg_apply] using happ
  have hhess := d.hess_half k hcomplete hconn x hq he hf
    (dHom v) (dHom w) hρ hρq hρChart
    (by simpa only [y0, pt] using hpairs)
  have hcov := d.inv_cov k hcomplete hconn x hq he hf hw v hzInner
  have hcov' :
      (LeviCivita (I := I) (X.obj k).metric).toFun Z y0 (dHom v) =
        dHom (((DifferentialGeometry.Geometry.Curvature.metricCov
          (I := 𝓘(Real, E)) (M := E)
          (c.totalMetric (X.obj k).metric)).toFun
          (fun u : E => (e.symm (u, xi)).2) z) v) := by
    simpa only [c, B, Z, y0, pt, dHom, LeviCivita,
      DifferentialGeometry.Geometry.Curvature.metricCov] using hcov.symm
  calc
    hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist pt) y0 (dHom v) (dHom w) =
      (X.obj k).metric.inner y0
        ((LeviCivita (I := I) (X.obj k).metric).toFun
          (fun y => -Z y) y0 (dHom v)) (dHom w) := by
            simpa only [B, Z, y0, pt] using hhess
    _ = (X.obj k).metric.inner y0
        (-(LeviCivita (I := I) (X.obj k).metric).toFun
          Z y0 (dHom v)) (dHom w) := by rw [hneg]
    _ = -((X.obj k).metric.inner y0
        ((LeviCivita (I := I) (X.obj k).metric).toFun
          Z y0 (dHom v)) (dHom w)) := by
            rw [ContinuousLinearMap.map_neg, neg_apply]
    _ = -((X.obj k).metric.inner y0
        (dHom (((DifferentialGeometry.Geometry.Curvature.metricCov
          (I := 𝓘(Real, E)) (M := E)
          (c.totalMetric (X.obj k).metric)).toFun
          (fun u : E => (e.symm (u, xi)).2) z) v)) (dHom w)) := by
            rw [hcov']
    _ = -c.metric (X.obj k).metric z
        (((DifferentialGeometry.Geometry.Curvature.metricCov
          (I := 𝓘(Real, E)) (M := E)
          (c.totalMetric (X.obj k).metric)).toFun
          (fun u : E => (e.symm (u, xi)).2) z) v) w := by
            with_unfolding_all
              exact congrArg (fun s : Real => -s)
                (c.metric_apply (X.obj k).metric z
                  (((DifferentialGeometry.Geometry.Curvature.metricCov
                    (I := 𝓘(Real, E)) (M := E)
                    (c.totalMetric (X.obj k).metric)).toFun
                    (fun u : E => (e.symm (u, xi)).2) z) v) w).symm

theorem cov_expand
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    {z xi : E} (hw : (z, xi) ∈ e.target) (v : E) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    ∀ hzInner : z ∈ Metric.ball (0 : E) ((d.chart k x).radius / 4),
    let c := d.chart k x
    let hzMetric := c.inner_subset hzInner
    ((DifferentialGeometry.Geometry.Curvature.metricCov (I := 𝓘(Real, E)) (M := E)
        (c.totalMetric (X.obj k).metric)).toFun
        (fun u : E => (e.symm (u, xi)).2) z) v =
      fderiv Real (fun u : E => (e.symm (u, xi)).2) z v +
        MetricKoszul.koszulVec
          ((d.metricBounds k x).equiv.coercive
            (X.obj k).metric hzMetric)
          (fderiv Real (c.metric (X.obj k).metric) z)
          v (e.symm (z, xi)).2 := by
  classical
  intro hzInner
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  dsimp only
  let c := d.chart k x
  let V : E → E := fun u => (e.symm (u, xi)).2
  let VTan : (u : E) → TangentSpace 𝓘(Real, E) u := fun u => V u
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) (X.obj k) x (e a) (c := c) =
        diagExp (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k))
          (normalTangent (I := I) (X.obj k) x a (c := c)) at heData
  have hInvAt : ContDiffAt Real ∞
      (e.symm : E × E → E × E) (z, xi) :=
    (heData.2.2.2.2.1 (z, xi) hw).contDiffAt
      (e.open_target.mem_nhds hw)
  have hpair : ContDiffAt Real ∞ (fun u : E => (u, xi)) z :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  have hVcd : ContDiffAt Real ∞ V z := by
    with_unfolding_all
      exact (hInvAt.comp z hpair).snd
  have hVmd : MDifferentiableAt 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, E)) (T% VTan) z :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      (by simpa only [VTan] using hVcd)).mdifferentiableAt (by simp)
  have hzMetric : z ∈ Metric.ball (0 : E) c.radius :=
    c.inner_subset hzInner
  have hcov := c.total_cov_fderiv (X.obj k).metric z hzInner
    ((d.metricBounds k x).equiv.coercive
      (X.obj k).metric hzMetric) V hVmd v
  with_unfolding_all
    exact hcov

theorem hess_lower
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    {z xi : E} (hw : (z, xi) ∈ e.target) (v : E) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let c := d.chart k x
    z ∈ Metric.ball (0 : E) (c.radius / 4) →
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ c.radius →
    max (riemannianEDist I x (c.hom z))
        (riemannianEDist I x (c.hom xi)) <
      ENNReal.ofReal (ρ / 2) →
    let dHom := mfderiv 𝓘(Real, E) I c.hom z
    (1 - 4 * (eta : Real) - 12 * d.metricC 1 * (q : Real)) *
        c.metric (X.obj k).metric z v v ≤
      hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist (c.hom xi)) (c.hom z)
        (dHom v) (dHom v) := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro hzInner hρ hρq hρChart hpairs
  let c := d.chart k x
  let V : E → E := fun u ↦ (e.symm (u, xi)).2
  let A : E →L[Real] E := fderiv Real V z
  have hzMetric : z ∈ Metric.ball (0 : E) c.radius :=
    c.inner_subset hzInner
  let K : E := MetricKoszul.koszulVec
    ((d.metricBounds k x).equiv.coercive
      (X.obj k).metric hzMetric)
    (fderiv Real (c.metric (X.obj k).metric) z)
    v (e.symm (z, xi)).2
  let g : E →L[Real] E →L[Real] Real :=
    c.metric (X.obj k).metric z
  let dHom := mfderiv 𝓘(Real, E) I c.hom z
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) (X.obj k) x (e a) (c := c) =
        diagExp (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k))
          (normalTangent (I := I) (X.obj k) x a (c := c)) at heData
  have hInvDiff : DifferentiableAt Real
      (e.symm : E × E → E × E) (z, xi) :=
    ((heData.2.2.2.2.1 (z, xi) hw).contDiffAt
      (e.open_target.mem_nhds hw)).differentiableAt (by simp)
  have hAop : ‖A + ContinuousLinearMap.id Real E‖ ≤ (eta : Real) := by
    simpa only [A, V] using PhaseFlow.invVelocity_fderiv_le happrox
      (e.open_target.mem_nhds hw) hInvDiff
  have hAeval :
      ‖(A + ContinuousLinearMap.id Real E) v‖ ≤
        (eta : Real) * ‖v‖ :=
    (A + ContinuousLinearMap.id Real E).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right hAop (norm_nonneg v))
  have hpre : e.symm (z, xi) ∈ Metric.ball (0 : E × E) q := by
    rw [← heData.1]
    exact e.map_target hw
  have hpreNorm : ‖e.symm (z, xi)‖ < (q : Real) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hpre
  have hVnorm : ‖(e.symm (z, xi)).2‖ ≤ (q : Real) :=
    (norm_snd_le (e.symm (z, xi))).trans hpreNorm.le
  have hKnorm : ‖K‖ ≤ 3 * d.metricC 1 * ‖v‖ * (q : Real) := by
    refine ((d.metricBounds k x).koszul_vec_norm_le
      (X.obj k).metric hzMetric v (e.symm (z, xi)).2).trans ?_
    exact mul_le_mul_of_nonneg_left hVnorm
      (mul_nonneg
        (mul_nonneg (by norm_num) (d.metricC_nonneg 1)) (norm_nonneg v))
  have hquad := (d.metricBounds k x).equiv z hzMetric v
  have hg0 : 0 ≤ g v v := by
    dsimp only [g]
    exact (mul_nonneg (by norm_num) (sq_nonneg ‖v‖)).trans hquad.1
  have hvSq : ‖v‖ ^ 2 ≤ 2 * g v v := by
    dsimp only [g]
    nlinarith [hquad.1]
  have hAabs :
      |g ((A + ContinuousLinearMap.id Real E) v) v| ≤
        4 * (eta : Real) * g v v := by
    calc
      |g ((A + ContinuousLinearMap.id Real E) v) v| ≤
          2 * ‖(A + ContinuousLinearMap.id Real E) v‖ * ‖v‖ := by
            dsimp only [g]
            exact (d.metricBounds k x).equiv.abs_apply_le
              (X.obj k).metric hzMetric _ _
      _ ≤ 2 * ((eta : Real) * ‖v‖) * ‖v‖ := by
        gcongr
      _ ≤ 4 * (eta : Real) * g v v := by
        have heta0 : 0 ≤ (eta : Real) := NNReal.coe_nonneg eta
        nlinarith
  have hKabs :
      |g K v| ≤ 12 * d.metricC 1 * (q : Real) * g v v := by
    calc
      |g K v| ≤ 2 * ‖K‖ * ‖v‖ := by
        dsimp only [g]
        exact (d.metricBounds k x).equiv.abs_apply_le
          (X.obj k).metric hzMetric _ _
      _ ≤ 2 * (3 * d.metricC 1 * ‖v‖ * (q : Real)) * ‖v‖ := by
        gcongr
      _ ≤ 12 * d.metricC 1 * (q : Real) * g v v := by
        have hC0 := d.metricC_nonneg 1
        have hq0 : 0 ≤ (q : Real) := NNReal.coe_nonneg q
        calc
          2 * (3 * d.metricC 1 * ‖v‖ * (q : Real)) * ‖v‖ =
              6 * d.metricC 1 * (q : Real) * ‖v‖ ^ 2 := by ring
          _ ≤ 6 * d.metricC 1 * (q : Real) * (2 * g v v) := by
            gcongr
          _ = 12 * d.metricC 1 * (q : Real) * g v v := by ring
  have hdecomp :
      -g (A v + K) v =
        g v v - g ((A + ContinuousLinearMap.id Real E) v) v - g K v := by
    have hAg : g (A v) v =
        g ((A + ContinuousLinearMap.id Real E) v) v - g v v := by
      have hsum :
          (A + ContinuousLinearMap.id Real E) v = A v + v := by
        simp only [add_apply,
          ContinuousLinearMap.id_apply]
      rw [hsum, map_add, add_apply]
      ring
    calc
      -g (A v + K) v = -(g (A v) v + g K v) := by
        rw [map_add, add_apply]
      _ = -(g ((A + ContinuousLinearMap.id Real E) v) v -
          g v v + g K v) := by rw [hAg]
      _ = g v v - g ((A + ContinuousLinearMap.id Real E) v) v -
          g K v := by ring
  have hhess := d.hess_coord k hcomplete hconn x hq he hf hw v v
    hzInner hρ hρq hρChart hpairs
  have hcov := d.cov_expand k hcomplete hconn x he hw v hzInner
  have hhess' :
      hessFun (I := I) (X.obj k).metric
          (CenterOfMass.halfSqDist (c.hom xi)) (c.hom z)
          (dHom v) (dHom v) =
        -g (A v + K) v := by
    rw [hhess, hcov]
  rw [hhess', hdecomp]
  have hAupper : g ((A + ContinuousLinearMap.id Real E) v) v ≤
      4 * (eta : Real) * g v v := (le_abs_self _).trans hAabs
  have hKupper : g K v ≤
      12 * d.metricC 1 * (q : Real) * g v v :=
    (le_abs_self _).trans hKabs
  nlinarith

theorem hess_sixth
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < (1 / 24 : NNReal))
    (hqAcc : 3 * d.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real))
    {z xi : E} (hw : (z, xi) ∈ e.target) (v : E) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let c := d.chart k x
    z ∈ Metric.ball (0 : E) (c.radius / 4) →
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ c.radius →
    max (riemannianEDist I x (c.hom z))
        (riemannianEDist I x (c.hom xi)) <
      ENNReal.ofReal (ρ / 2) →
    let dHom := mfderiv 𝓘(Real, E) I c.hom z
    (1 / 6 : Real) * c.metric (X.obj k).metric z v v ≤
      hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist (c.hom xi)) (c.hom z)
        (dHom v) (dHom v) := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro hzInner hρ hρq hρChart hpairs
  have hlower := d.hess_lower k hcomplete hconn x hq he hf happrox
    hw v hzInner hρ hρq hρChart hpairs
  have hqReal : 0 < (q : Real) := by exact_mod_cast hq
  have hqCoef : 12 * d.metricC 1 * (q : Real) ≤ (2 / 3 : Real) := by
    refine le_of_mul_le_mul_right ?_ hqReal
    nlinarith [hqAcc]
  have hetaReal : (eta : Real) < (1 / 24 : Real) := by
    exact_mod_cast heta
  have hcoef : (1 / 6 : Real) ≤
      1 - 4 * (eta : Real) - 12 * d.metricC 1 * (q : Real) := by
    nlinarith
  let c := d.chart k x
  have hzMetric : z ∈ Metric.ball (0 : E) c.radius :=
    c.inner_subset hzInner
  have hquad := (d.metricBounds k x).equiv z hzMetric v
  have hg0 : 0 ≤ c.metric (X.obj k).metric z v v :=
    (mul_nonneg (by norm_num) (sq_nonneg ‖v‖)).trans hquad.1
  exact (mul_le_mul_of_nonneg_right hcoef hg0).trans hlower

theorem hess_pos
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < (1 / 24 : NNReal))
    (hqAcc : 3 * d.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real)) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let c := d.chart k x
    ρ ≤ c.radius / 4 →
    0 < ρ →
    2 * ρ < (q : Real) →
    ∀ {y pt : (X.obj k).M},
      max (riemannianEDist I x y) (riemannianEDist I x pt) <
          ENNReal.ofReal (ρ / 2) →
      ∀ {v : TangentSpace I y}, v ≠ 0 →
        0 < hessFun (I := I) (X.obj k).metric
          (CenterOfMass.halfSqDist pt) y v v := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro hρInner hρ hρq y pt hpairs v hv
  let c := d.chart k x
  have hρChart : ρ ≤ c.radius := by
    have hc : c.radius / 4 ≤ c.radius := by
      nlinarith [c.radius_pos]
    exact hρInner.trans hc
  have hyCtrl := d.halfCage_ctrl k hcomplete hconn x
    hρ hρChart hpairs
  have hpairs' :
      max (riemannianEDist I x pt) (riemannianEDist I x y) <
        ENNReal.ofReal (ρ / 2) := by
    simpa only [max_comm] using hpairs
  have hptCtrl := d.halfCage_ctrl k hcomplete hconn x
    hρ hρChart hpairs'
  let z : E := c.inv y
  let xi : E := c.inv pt
  have hzInner : z ∈ Metric.ball (0 : E) (c.radius / 4) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hyCtrl.2.1.trans_le hρInner
  have hzBall : z ∈ Metric.ball (0 : E) c.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hyCtrl.2.1.trans_le hρChart
  have hdom :
      (y, pt) ∈ (IsNormalDiag.toBranch
        (I := I) (X.obj k) hcomplete hconn x hq he).dom :=
    (IsNormalDiag.inv_is_min_ctrl (I := I) (X.obj k)
      hcomplete hconn x (d.metricBounds k x) hq he hf
      hρ hρq (by simpa only [metricBounds] using hρChart)
      hyCtrl.1 hyCtrl.2.1 hyCtrl.2.2).choose_spec.1
  have hw : (z, xi) ∈ e.target := by
    simpa only [z, xi, c] using
      IsNormalDiag.target_of_inv_dom (I := I) (X.obj k)
        hcomplete hconn x hq he hyCtrl.1 hptCtrl.1 hdom
  have hzSource : z ∈ c.hom.source :=
    c.ball_subset hzBall
  let hloc : IsLocalDiffeomorphAt 𝓘(Real, E) I 1 c.hom z :=
    PartialDiffeomorph.isLocalDiffeomorphAt
      (I := 𝓘(Real, E)) (J := I) (n := 1) c.hom hzSource
  let dHomEquiv : E ≃L[Real] TangentSpace I (c.hom z) :=
    hloc.mfderivToContinuousLinearEquiv (by norm_num)
  let u : E := dHomEquiv.symm v
  have hu : u ≠ 0 := by
    intro hu0
    apply hv
    change dHomEquiv.symm v = 0 at hu0
    have hzero := congrArg (fun w => dHomEquiv w) hu0
    have happly : dHomEquiv (dHomEquiv.symm v) = v :=
      dHomEquiv.apply_symm_apply v
    have hzero' : dHomEquiv (dHomEquiv.symm v) = 0 :=
      hzero.trans (map_zero dHomEquiv)
    exact happly.symm.trans hzero'
  have hdHom : mfderiv 𝓘(Real, E) I c.hom z u = v := by
    have hcoe := hloc.mfderivToContinuousLinearEquiv_coe (by norm_num)
    change (mfderiv 𝓘(Real, E) I c.hom z) u = v
    rw [← hcoe, ContinuousLinearEquiv.coe_coe]
    change dHomEquiv (dHomEquiv.symm v) = v
    exact dHomEquiv.apply_symm_apply v
  have hyDecode : c.hom z = y := by
    with_unfolding_all
      exact c.restrictBall.right_inv hyCtrl.1
  have hptDecode : c.hom xi = pt := by
    with_unfolding_all
      exact c.restrictBall.right_inv hptCtrl.1
  have hmetric := (d.metricBounds k x).equiv z hzBall u
  have hnorm : 0 < ‖u‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hgpos : 0 < c.metric (X.obj k).metric z u u := by
    nlinarith [hmetric.1]
  have hpairsModel :
      max (riemannianEDist I x (c.hom z))
          (riemannianEDist I x (c.hom xi)) <
        ENNReal.ofReal (ρ / 2) := by
    simpa only [hyDecode, hptDecode] using hpairs
  have hhess := d.hess_sixth k hcomplete hconn x hq he hf
    happrox heta hqAcc hw u hzInner hρ hρq hρChart hpairsModel
  dsimp only at hhess
  have hdHom' :
      mfderiv 𝓘(Real, E) I (d.chart k x).hom z u = v := by
    simpa only [c] using hdHom
  have hyDecode' : (d.chart k x).hom z = y := by
    simpa only [c] using hyDecode
  rw [hdHom', hyDecode'] at hhess
  have hhess' : (1 / 6 : Real) *
        c.metric (X.obj k).metric z u u ≤
      hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist pt) y v v := by
    simpa only [c, hptDecode] using hhess
  nlinarith

omit [CompleteSpace E] in
theorem center_of_mass_normal_coordinate_equation
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    {ι : Type} [Fintype ι] (mu : ι → Real)
    (points : ι → (X.obj k).M)
    (join : (X.obj k).M → (X.obj k).M → Real → (X.obj k).M)
    (p : (X.obj k).M) (r : Real) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    ∀ h : CenterOfMassConditions (I := I) (X.obj k).metric mu points join p r,
      0 < ρ →
      2 * ρ < (q : Real) →
      ρ ≤ (d.chart k x).radius →
      let y := centerOfMass (I := I) (X.obj k).metric mu points join p r h
      (∀ i, max (riemannianEDist I x y)
          (riemannianEDist I x (points i)) < ENNReal.ofReal (ρ / 2)) →
      let c := d.chart k x
      let B := IsNormalDiag.toBranch
        (I := I) (X.obj k) hcomplete hconn x hq he
      let z := c.inv y
      let xi : ι → E := fun i => c.inv (points i)
      y ∈ c.restrictBall.target ∧
        z ∈ Metric.ball (0 : E) c.radius ∧
        (∀ i, xi i ∈ Metric.ball (0 : E) c.radius) ∧
        (∀ i, (z, xi i) ∈ e.target) ∧
        (∀ i, (c.hom z, c.hom (xi i)) ∈ B.chartCoordinateDomain c) ∧
        chartCenterOfMassEquation (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k)) x c B z (mu, xi) = 0 := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro h hρ hρq hρChart
  dsimp only
  let y := centerOfMass (I := I) (X.obj k).metric mu points join p r h
  intro hpairs
  let c := d.chart k x
  let B := IsNormalDiag.toBranch
    (I := I) (X.obj k) hcomplete hconn x hq he
  let z := c.inv y
  let xi : ι → E := fun i => c.inv (points i)
  obtain ⟨i₀, _hi₀⟩ := h.μ_pos
  have hyCtrl :
      y ∈ c.restrictBall.target ∧ ‖c.inv y‖ < ρ ∧
        riemannianEDist I y (points i₀) < ENNReal.ofReal ρ := by
    simpa only [c] using
      d.halfCage_ctrl k hcomplete hconn x hρ hρChart (hpairs i₀)
  have hptCtrl (i : ι) :
      points i ∈ c.restrictBall.target ∧ ‖c.inv (points i)‖ < ρ ∧
        riemannianEDist I (points i) y < ENNReal.ofReal ρ := by
    have hpairs' :
        max (riemannianEDist I x (points i)) (riemannianEDist I x y) <
          ENNReal.ofReal (ρ / 2) := by
      simpa only [max_comm] using hpairs i
    simpa only [c] using
      d.halfCage_ctrl k hcomplete hconn x hρ hρChart hpairs'
  have hzBall : z ∈ Metric.ball (0 : E) c.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hyCtrl.2.1.trans_le hρChart
  have hxiBall (i : ι) : xi i ∈ Metric.ball (0 : E) c.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (hptCtrl i).2.1.trans_le hρChart
  have hdiff (i : ι) : MDifferentiableAt I 𝓘(Real, Real)
      (CenterOfMass.halfSqDist (points i)) y := by
    let S : Set (X.obj k).M :=
      {w | max (riemannianEDist I x w)
        (riemannianEDist I x (points i)) < ENNReal.ofReal (ρ / 2)}
    have hSopen : IsOpen S := by
      dsimp only [S]
      exact isOpen_lt
        ((continuous_riemannianEDist (I := I) (X.obj k).metric x).max
          continuous_const) continuous_const
    have hsmooth : ContMDiffOn I 𝓘(Real) ∞
        (CenterOfMass.halfSqDist (points i)) S := by
      simpa only [S] using
        d.halfSqDist_contMDiffOn k hcomplete hconn x hq he hf hρ hρq hρChart
    have hyS : y ∈ S := by
      change max (riemannianEDist I x y) (riemannianEDist I x (points i)) <
        ENNReal.ofReal (ρ / 2)
      exact hpairs i
    exact (hsmooth.contMDiffAt
      (hSopen.mem_nhds hyS)).mdifferentiableAt (by simp)
  have hgrad (i : ι) :
      gradientFun (I := I) (X.obj k).metric
          (CenterOfMass.halfSqDist (points i)) y =
        -(show TangentSpace I y from (B.inv (y, points i)).snd) := by
    simpa only [B, y] using
      d.grad_half k hcomplete hconn x hq he hf hρ hρq hρChart
        (hpairs i)
  have hsum : ∑ i : ι, mu i •
      (show TangentSpace I y from (B.inv (y, points i)).snd) = 0 := by
    simpa only [y] using
      centerOfMass.invB_equation (I := I) h
        (fun i => show TangentSpace I y from (B.inv (y, points i)).snd)
        hdiff hgrad
  have hdom (i : ι) : (y, points i) ∈ B.dom := by
    have hctrl := d.halfCage_ctrl k hcomplete hconn x
      hρ hρChart (hpairs i)
    exact
      (IsNormalDiag.inv_is_min_ctrl (I := I) (X.obj k)
        hcomplete hconn x (d.metricBounds k x) hq he hf
        hρ hρq (by simpa only [metricBounds] using hρChart)
        hctrl.1 hctrl.2.1 hctrl.2.2).choose_spec.1
  have htgt (i : ι) : (z, xi i) ∈ e.target := by
    simpa only [z, xi, c] using
      IsNormalDiag.target_of_inv_dom (I := I) (X.obj k)
        hcomplete hconn x hq he hyCtrl.1 (hptCtrl i).1 (hdom i)
  have hyDecode : c.hom z = y := by
    with_unfolding_all
      exact c.restrictBall.right_inv hyCtrl.1
  have hptDecode (i : ι) : c.hom (xi i) = points i := by
    with_unfolding_all
      exact c.restrictBall.right_inv (hptCtrl i).1
  have hreadDom (i : ι) :
      (c.hom z, c.hom (xi i)) ∈ B.chartCoordinateDomain c := by
    change (c.hom z, c.hom (xi i)) ∈ B.dom ∧
      c.hom z ∈ c.restrictBall.target
    rw [hyDecode, hptDecode]
    exact ⟨hdom i, hyCtrl.1⟩
  have hsum' : ∑ i : ι, mu i •
      (show TangentSpace I (c.hom z) from
        (B.inv (c.hom z, c.hom (xi i))).snd) = 0 := by
    rw [hyDecode]
    calc
      ∑ i : ι, mu i •
          (show TangentSpace I y from
            (B.inv (y, c.hom (xi i))).snd) =
          ∑ i : ι, mu i •
            (show TangentSpace I y from (B.inv (y, points i)).snd) := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [hptDecode i]
      _ = 0 := hsum
  have hzero :
      chartCenterOfMassEquation (I := I) (X.obj k).metric
        (normal_enorm (I := I) (X.obj k)) x c B z (mu, xi) = 0 :=
    chartCenterOfMassEquation_zero_of_sum (I := I) (X.obj k).metric
      (normal_enorm (I := I) (X.obj k)) x c B z mu xi
      hzBall hreadDom hsum'
  exact ⟨hyCtrl.1, hzBall, hxiBall, htgt, hreadDom, hzero⟩

theorem center_of_mass_satisfies_normal_coordinate_equation
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    {eta : NNReal}
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < 1)
    {ι : Type} [Fintype ι] (mu : ι → Real)
    (points : ι → (X.obj k).M)
    (join : (X.obj k).M → (X.obj k).M → Real → (X.obj k).M)
    (p : (X.obj k).M) (r : Real)
    (hsum : ∑ i, mu i = 1) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    ∀ h : CenterOfMassConditions (I := I) (X.obj k).metric mu points join p r,
      0 < ρ →
      2 * ρ < (q : Real) →
      ρ ≤ (d.chart k x).radius →
      let y := centerOfMass (I := I) (X.obj k).metric mu points join p r h
      (∀ i, max (riemannianEDist I x y)
          (riemannianEDist I x (points i)) < ENNReal.ofReal (ρ / 2)) →
      let c := d.chart k x
      let B := IsNormalDiag.toBranch
        (I := I) (X.obj k) hcomplete hconn x hq he
      let z := c.inv y
      let xi : ι → E := fun i => c.inv (points i)
      y ∈ c.restrictBall.target ∧
        HasCenterOfMassChartSolution (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k)) x c B z (mu, xi) := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro h hρ hρq hρChart
  dsimp only
  let y := centerOfMass (I := I) (X.obj k).metric mu points join p r h
  intro hpairs
  let c := d.chart k x
  let B := IsNormalDiag.toBranch
    (I := I) (X.obj k) hcomplete hconn x hq he
  let z := c.inv y
  let xi : ι → E := fun i => c.inv (points i)
  have hdata := d.center_of_mass_normal_coordinate_equation
    k hcomplete hconn x hq he hf
    mu points join p r h hρ hρq hρChart hpairs
  rcases hdata with ⟨hy, hz, hxi, htgt, hdom, hzero⟩
  have hsol := IsNormalDiag.chartCenterOfMassEquation_has_strict_solution (I := I) (X.obj k)
    hcomplete hconn x hq he hf happrox heta z mu xi
    htgt h.μ_nonneg hsum ⟨hz, hxi, hdom, hzero⟩
  exact ⟨hy, hz, hxi, hdom, hzero, hsol⟩

end BoundedGeometryNormalChartData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/NormalCoordinates/BoundedGeometry.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalChart/BallBounds.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Set
open scoped Manifold ContDiff Topology Bundle

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]

structure SeqBallNormalChartData
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hd : InjectivityRadiusDecay (I := I) X)
    extends NormalChartData (I := I) X hd where
  metricC : Nat -> Nat -> Real
  metricC_nonneg : forall n p : Nat, 0 <= metricC n p
  metric_equiv : forall (k : Nat) (x : (X.obj k).M),
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    (chart k x).MetricEquivOn (X.obj k).metric
      (Metric.ball (0 : E) (chart k x).radius)
  metric_deriv : forall (n p j : Nat), n + p <= j ->
    letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
    letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
    letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
    letI : T2Space (TangentBundle I (X.obj j).M) :=
      (X.obj j).t2TangentBundle
    forall x : (X.obj j).M,
      riemannianEDistOf (I := I) (X.obj j).metric (X.obj j).basepoint x <=
        ENNReal.ofReal (n : Real) ->
      (chart j x).MetricDerivBound (X.obj j).metric
        (Metric.ball (0 : E) (chart j x).radius) p (metricC n p)

namespace SeqBallNormalChartData

def ofBoundedGeometryNormalChartData
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) :
    SeqBallNormalChartData (I := I) X hd where
  ratio := d.ratio
  ratio_pos := d.ratio_pos
  ratio_mu0_le := d.ratio_mu0_le
  chart := d.chart
  radius_eq := d.radius_eq
  hom_eq := d.hom_eq
  metricC := fun _ p => d.metricC p
  metricC_nonneg := fun _ p => d.metricC_nonneg p
  metric_equiv := by
    intro k x
    with_unfolding_all
      exact d.metric_equiv k x
  metric_deriv := by
    intro n p j _hnj x _hx
    with_unfolding_all
      exact d.metric_deriv j p x

def subseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : SeqBallNormalChartData (I := I) X hd) (f : Nat -> Nat)
    (hf : forall j : Nat, j <= f j) :
    SeqBallNormalChartData (I := I) (X.subseq f) (hd.subseq f) where
  ratio := d.ratio
  ratio_pos := d.ratio_pos
  ratio_mu0_le := by
    simpa only [InjectivityRadiusDecay.mu, InjectivityRadiusDecay.subseq,
      BaseInjBound.subseq] using d.ratio_mu0_le
  chart := fun k x => d.chart (f k) x
  radius_eq := by
    intro k x
    simpa only [InjectivityRadiusDecay.mu, InjectivityRadiusDecay.subseq,
      BaseInjBound.subseq, PointedRiemannianSeq.subseq] using d.radius_eq (f k) x
  hom_eq := by
    intro k x hcomplete
    with_unfolding_all
      exact d.hom_eq (f k) x hcomplete
  metricC := d.metricC
  metricC_nonneg := d.metricC_nonneg
  metric_equiv := by
    intro k x
    with_unfolding_all
      exact d.metric_equiv (f k) x
  metric_deriv := by
    intro n p j hnj x hx
    with_unfolding_all
      exact d.metric_deriv n p (f j) (le_trans hnj (hf j)) x hx

omit [CompleteSpace E] in
theorem metric_deriv_le
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : SeqBallNormalChartData (I := I) X hd)
    {n p j : Nat} (hnj : n + p <= j) {x : (X.obj j).M}
    (hx : letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
      letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
      riemannianEDistOf (I := I) (X.obj j).metric (X.obj j).basepoint x <=
        ENNReal.ofReal (n : Real)) :
    (letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
     letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
     letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
     letI : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
     (d.chart j x).MetricDerivBound (X.obj j).metric
       (Metric.ball (0 : E) (d.chart j x).radius) p (d.metricC n p)) := by
  let : TopologicalSpace (X.obj j).M := (X.obj j).topology
  let : ChartedSpace H (X.obj j).M := (X.obj j).charted
  let : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
  let : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
  exact d.metric_deriv n p j hnj x hx

omit [CompleteSpace E] in
theorem metric_deriv_basepoint
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : SeqBallNormalChartData (I := I) X hd)
    {n p j : Nat} (hnj : n + p <= j) :
    (letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
     letI : ChartedSpace H (X.obj j).M := (X.obj j).charted
     letI : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
     letI : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
     (d.chart j (X.obj j).basepoint).MetricDerivBound (X.obj j).metric
       (Metric.ball (0 : E) (d.chart j (X.obj j).basepoint).radius) p (d.metricC n p)) := by
  let : TopologicalSpace (X.obj j).M := (X.obj j).topology
  let : ChartedSpace H (X.obj j).M := (X.obj j).charted
  let : IsManifold I ∞ (X.obj j).M := (X.obj j).smooth
  let : T2Space (TangentBundle I (X.obj j).M) := (X.obj j).t2TangentBundle
  refine d.metric_deriv n p j hnj _ ?_
  rw [riemannianEDistOf_self]
  simp

end SeqBallNormalChartData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalChart/BallBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/NormalCoordinates/BoundedGeometryReplay.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold NNReal Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral.DivergenceTheorem

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

namespace SeqBallNormalChartData

omit [CompleteSpace E] in
theorem halfCage_ctrl
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : SeqBallNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {ρ : Real} {y pt : (X.obj k).M} :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    0 < ρ →
    ρ ≤ (d.chart k x).radius →
    max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2) →
    y ∈ (d.chart k x).restrictBall.target ∧
      ‖(d.chart k x).inv y‖ < ρ ∧
      riemannianEDist I y pt < ENNReal.ofReal ρ := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  intro hρ hρChart hpairs
  have hy : riemannianEDist I x y < ENNReal.ofReal (ρ / 2) :=
    (le_max_left _ _).trans_lt hpairs
  have hpt : riemannianEDist I x pt < ENNReal.ofReal (ρ / 2) :=
    (le_max_right _ _).trans_lt hpairs
  have hyChart : riemannianEDist I x y <
      ENNReal.ofReal (d.chart k x).radius := by
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith))
  have hread :=
    d.toNormalChartData.mem_image_and_norm_inv_eq_riemannian_distance k hcomplete hconn x y hyChart
  have hyFin : riemannianEDist I x y ≠ (⊤ : ENNReal) :=
    ne_of_lt (hy.trans ENNReal.ofReal_lt_top)
  have hyReal : (riemannianEDist I x y).toReal < ρ / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hyFin).mp hy
  have hyTarget : y ∈ (d.chart k x).restrictBall.target := by
    exact hread.1
  have hyCoord : ‖(d.chart k x).inv y‖ < ρ := by
    rw [hread.2]
    nlinarith
  have hyx : riemannianEDist I y x < ENNReal.ofReal (ρ / 2) := by
    simpa only [riemannianEDist_comm] using hy
  have hsum : ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) =
      ENNReal.ofReal ρ := by
    calc
      ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) =
          ENNReal.ofReal (ρ / 2 + ρ / 2) :=
        (ENNReal.ofReal_add (by linarith) (by linarith)).symm
      _ = ENNReal.ofReal ρ := by ring_nf
  have hyperbolic : riemannianEDist I y pt < ENNReal.ofReal ρ := by
    calc
      riemannianEDist I y pt ≤
          riemannianEDist I y x + riemannianEDist I x pt :=
        Manifold.riemannianEDist_triangle
      _ < ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) :=
        ENNReal.add_lt_add hyx hpt
      _ = ENNReal.ofReal ρ := hsum
  exact ⟨hyTarget, hyCoord, hyperbolic⟩

omit [CompleteSpace E] in
theorem halfSqDist_contMDiffOn
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : SeqBallNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (mb :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      (d.chart k x).MetricBounds (X.obj k).metric)
    {pt : (X.obj k).M} :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    mb.radius = (d.chart k x).radius / 4 →
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ (d.chart k x).radius / 4 →
    ContMDiffOn I 𝓘(Real) ∞ (CenterOfMass.halfSqDist pt)
      {y : (X.obj k).M |
        max (riemannianEDist I x y) (riemannianEDist I x pt) <
          ENNReal.ofReal (ρ / 2)} := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro hmb hρ hρq hρInner
  have hρm : ρ ≤ mb.radius := by
    rw [hmb]
    exact hρInner
  have hρChart : ρ ≤ (d.chart k x).radius := by
    have h4 : (d.chart k x).radius / 4 ≤ (d.chart k x).radius := by
      linarith [(d.chart k x).radius_pos]
    exact hρInner.trans h4
  apply IsNormalDiag.halfSqDist_contMDiffOn_of_normalDiagFence (I := I) (X.obj k)
    hcomplete hconn x mb hq he hf
    hρ hρq
  · exact hρm
  · intro y hy
    exact d.halfCage_ctrl k hcomplete hconn x hρ hρChart hy

omit [CompleteSpace E] in
theorem grad_half
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : SeqBallNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (mb :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      (d.chart k x).MetricBounds (X.obj k).metric)
    {y pt : (X.obj k).M} :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    mb.radius = (d.chart k x).radius / 4 →
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ (d.chart k x).radius / 4 →
    max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2) →
    let B := IsNormalDiag.toBranch (I := I) (X.obj k)
      hcomplete hconn x hq he
    gradientFun (I := I) (X.obj k).metric
      (CenterOfMass.halfSqDist pt) y =
        -(show TangentSpace I y from (B.inv (y, pt)).snd) := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro hmb hρ hρq hρInner hpairs
  have hρm : ρ ≤ mb.radius := by
    rw [hmb]
    exact hρInner
  have hρChart : ρ ≤ (d.chart k x).radius := by
    have h4 : (d.chart k x).radius / 4 ≤ (d.chart k x).radius := by
      linarith [(d.chart k x).radius_pos]
    exact hρInner.trans h4
  let S : Set (X.obj k).M :=
    {z | max (riemannianEDist I x z) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2)}
  have hSopen : IsOpen S := by
    dsimp only [S]
    exact isOpen_lt
      ((continuous_riemannianEDist (I := I) (X.obj k).metric x).max
        continuous_const) continuous_const
  have hyS : y ∈ S := by
    change max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2)
    exact hpairs
  apply IsNormalDiag.grad_half_ctrl (I := I) (X.obj k)
    hcomplete hconn x mb hq he hf
    hρ hρq
  · exact hρm
  · exact hSopen
  · exact hyS
  · intro z hz
    exact d.halfCage_ctrl k hcomplete hconn x hρ hρChart hz

omit [CompleteSpace E] in
theorem hess_half
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : SeqBallNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (mb :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      (d.chart k x).MetricBounds (X.obj k).metric)
    {y pt : (X.obj k).M} :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    ∀ v w : TangentSpace I y,
    mb.radius = (d.chart k x).radius / 4 →
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ (d.chart k x).radius / 4 →
    max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2) →
    let B := IsNormalDiag.toBranch (I := I) (X.obj k)
      hcomplete hconn x hq he
    hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist pt) y v w =
      (X.obj k).metric.inner y
        ((LeviCivita (I := I) (X.obj k).metric).toFun
          (fun z =>
            -(show TangentSpace I z from (B.inv (z, pt)).snd))
          y v) w := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro v w hmb hρ hρq hρInner hpairs
  have hρm : ρ ≤ mb.radius := by
    rw [hmb]
    exact hρInner
  have hρChart : ρ ≤ (d.chart k x).radius := by
    have h4 : (d.chart k x).radius / 4 ≤ (d.chart k x).radius := by
      linarith [(d.chart k x).radius_pos]
    exact hρInner.trans h4
  let S : Set (X.obj k).M :=
    {z | max (riemannianEDist I x z) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2)}
  have hSopen : IsOpen S := by
    dsimp only [S]
    exact isOpen_lt
      ((continuous_riemannianEDist (I := I) (X.obj k).metric x).max
        continuous_const) continuous_const
  have hyS : y ∈ S := by
    change max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2)
    exact hpairs
  apply IsNormalDiag.hess_half_ctrl (I := I) (X.obj k)
    hcomplete hconn x mb hq he hf v w
    hρ hρq
  · exact hρm
  · exact hSopen
  · exact hyS
  · intro z hz
    exact d.halfCage_ctrl k hcomplete hconn x hρ hρChart hz

theorem inv_cov
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : SeqBallNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    {z xi : E} (hw : (z, xi) ∈ e.target) (v : E) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    z ∈ Metric.ball (0 : E) ((d.chart k x).radius / 4) →
    let c := d.chart k x
    let B := IsNormalDiag.toBranch
      (I := I) (X.obj k) hcomplete hconn x hq he
    mfderiv 𝓘(Real, E) I c.hom z
        (((DifferentialGeometry.Geometry.Curvature.metricCov (I := 𝓘(Real, E)) (M := E)
          (c.totalMetric (X.obj k).metric)).toFun
          (fun u : E => (e.symm (u, xi)).2) z) v) =
      ((DifferentialGeometry.Geometry.Curvature.metricCov
        (I := I) (M := (X.obj k).M) (X.obj k).metric).toFun
        (fun y : (X.obj k).M =>
          (B.inv (y, c.hom xi)).snd)
        (c.hom z))
        (mfderiv 𝓘(Real, E) I c.hom z v) := by
  classical
  intro hzInner
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  dsimp only
  let c := d.chart k x
  let B := IsNormalDiag.toBranch
    (I := I) (X.obj k) hcomplete hconn x hq he
  let pt : (X.obj k).M := c.hom xi
  let y0 : (X.obj k).M := c.hom z
  let Vloc : E → E := fun u => (e.symm (u, xi)).2
  let VTan : (u : E) → TangentSpace 𝓘(Real, E) u := fun u => Vloc u
  let Zloc : (y : (X.obj k).M) → TangentSpace I y := fun y =>
    show TangentSpace I y from (B.inv (y, pt)).snd
  let Umod : Set E := (fun u : E => (u, xi)) ⁻¹' e.target
  have hUopen : IsOpen Umod :=
    e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hzU : z ∈ Umod := hw
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) (X.obj k) x (e a) (c := c) =
        diagExp (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k))
          (normalTangent (I := I) (X.obj k) x a (c := c)) at heData
  have hpair : ContDiffOn Real ∞ (fun u : E => (u, xi)) Umod :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hsymm : ContDiffOn Real ∞
      (fun u : E => e.symm (u, xi)) Umod :=
    heData.2.2.2.2.1.comp hpair (fun u hu => hu)
  have hVfun : ContDiffOn Real ∞ Vloc Umod := by
    simpa only [Vloc] using hsymm.snd
  have hVsec : ContMDiffOn 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, E)) ∞
      (T% VTan) Umod := by
    exact contMDiffOn_vectorSpace_iff_contDiffOn.mpr
      (by simpa only [VTan] using hVfun)
  obtain ⟨Vexts, hVexts⟩ := exists_contMDiffSection_eqOn_nhd
    (I := 𝓘(Real, E)) (F := E) (V := TangentSpace 𝓘(Real, E))
    (n := (⊤ : ℕ∞)) (s := fun _ : Unit => VTan)
    (u := Umod) (p := z) (fun _ => hVsec) hUopen hzU
  let Vext : Cₛ^∞⟮𝓘(Real, E); E,
      (TangentSpace 𝓘(Real, E) : E → Type _)⟯ := Vexts ()
  have hVext : (fun u : E => Vext u) =ᶠ[nhds z] Vloc := by
    filter_upwards [hVexts] with u hu using hu ()
  let S : Set (X.obj k).M := (fun y : (X.obj k).M => (y, pt)) ⁻¹' B.dom
  have hSopen : IsOpen S := by
    change IsOpen ((fun y : (X.obj k).M => (y, pt)) ⁻¹' B.hom.target)
    exact B.hom.open_target.preimage (continuous_id.prodMk continuous_const)
  have htransport := IsNormalDiag.branch_coordinate_transport
    (I := I) (X.obj k) hcomplete hconn x hq he hf
  have hpairDom :
      normalPair (I := I) (X.obj k) x (z, xi) (c := c) ∈ B.dom := by
    rw [← htransport.2.1]
    exact ⟨(z, xi), hw, c.pairHome_apply (z, xi)⟩
  have hyS : y0 ∈ S := by
    change (y0, pt) ∈ B.dom
    with_unfolding_all
      exact hpairDom
  have hdom : ∀ y ∈ S, (y, pt) ∈ B.dom := fun _ hy => hy
  have hZsec : ContMDiffOn I I.tangent ∞ (T% Zloc) S :=
    B.inv_vector_contMDiffOn_at_fixed_target hdom
  obtain ⟨Zexts, hZexts⟩ := exists_contMDiffSection_eqOn_nhd
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
    (s := fun _ : Unit => Zloc)
    (u := S) (p := y0) (fun _ => hZsec) hSopen hyS
  let Zext : Cₛ^∞⟮I; E,
      (TangentSpace I : (X.obj k).M → Type _)⟯ := Zexts ()
  have hZext : (fun y : (X.obj k).M => Zext y) =ᶠ[nhds y0] Zloc := by
    filter_upwards [hZexts] with y hy using hy ()
  have hzBall : z ∈ Metric.ball (0 : E) c.radius :=
    c.inner_subset hzInner
  have hfront : Filter.Tendsto c.hom (nhds z) (nhds y0) := by
    have hc : ContinuousAt c.hom z :=
      (c.smooth_to.contMDiffAt
        (Metric.isOpen_ball.mem_nhds hzBall)).continuousAt
    with_unfolding_all
      exact hc
  have hEq :
      (fun u : E => Zext (c.hom u)) =ᶠ[nhds z]
        (fun u : E => mfderiv 𝓘(Real, E) I c.hom u (Vext u)) := by
    filter_upwards [hfront.eventually hZext, hVext,
      hUopen.mem_nhds hzU] with u huZ huV huU
    rw [huZ, huV]
    have hInv := htransport.2.2 (u, xi) huU
    have hfst := IsNormalDiag.symm_fst_eq
      (I := I) (X.obj k) hcomplete hconn x he hf huU
    have hInv' :
        B.inv (normalPair (I := I) (X.obj k) x (u, xi) (c := c)) =
          normalTangent (I := I) (X.obj k) x
            (u, (e.symm (u, xi)).2) (c := c) := by
      rw [hInv]
      congr 1
      exact Prod.ext hfst rfl
    change
      (B.inv (normalPair (I := I) (X.obj k) x (u, xi) (c := c))).snd =
        mfderiv 𝓘(Real, E) I c.hom u (Vloc u)
    rw [hInv']
    rfl
  let zInner : c.inner := ⟨z, hzInner⟩
  have hmap := c.cov_map_germ (X.obj k).metric Vext Zext zInner v
    (by simpa only [zInner] using hEq)
  have hVlocAt : MDifferentiableAt 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, E)) (T% VTan) z :=
    (hVsec.contMDiffAt
      (hUopen.mem_nhds hzU)).mdifferentiableAt (by simp)
  have hVextAt : MDifferentiableAt 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, E))
      (T% fun u : E => Vext u) z :=
    Vext.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hsrc := DifferentialGeometry.Geometry.Curvature.metricCov_congr_nhds
    (I := 𝓘(Real, E)) (M := E) (c.totalMetric (X.obj k).metric)
    hVextAt hVlocAt hVext
  have hZlocAt : MDifferentiableAt I I.tangent (T% Zloc) y0 :=
    (hZsec.contMDiffAt
      (hSopen.mem_nhds hyS)).mdifferentiableAt (by simp)
  have hZextAt : MDifferentiableAt I I.tangent
      (T% fun y : (X.obj k).M => Zext y) y0 :=
    Zext.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have htgt := DifferentialGeometry.Geometry.Curvature.metricCov_congr_nhds
    (I := I) (M := (X.obj k).M) (X.obj k).metric
    hZextAt hZlocAt hZext
  rw [hsrc, htgt] at hmap
  simpa only [c, B, Vloc, VTan, Zloc, y0, pt, zInner] using hmap

theorem hess_coord
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : SeqBallNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (mb :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      (d.chart k x).MetricBounds (X.obj k).metric)
    {z xi : E} (hw : (z, xi) ∈ e.target) (v w : E) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let c := d.chart k x
    z ∈ Metric.ball (0 : E) (c.radius / 4) →
    mb.radius = (d.chart k x).radius / 4 →
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ c.radius / 4 →
    max (riemannianEDist I x (c.hom z))
        (riemannianEDist I x (c.hom xi)) <
      ENNReal.ofReal (ρ / 2) →
    let dHom := mfderiv 𝓘(Real, E) I c.hom z
    hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist (c.hom xi)) (c.hom z)
        (dHom v) (dHom w) =
      -c.metric (X.obj k).metric z
        (((DifferentialGeometry.Geometry.Curvature.metricCov
          (I := 𝓘(Real, E)) (M := E)
          (c.totalMetric (X.obj k).metric)).toFun
          (fun u : E => (e.symm (u, xi)).2) z) v) w := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro hzInner hmb hρ hρq hρInner hpairs
  have hρm : ρ ≤ mb.radius := by
    rw [hmb]
    exact hρInner
  have hρChart : ρ ≤ (d.chart k x).radius := by
    have h4 : (d.chart k x).radius / 4 ≤ (d.chart k x).radius := by
      linarith [(d.chart k x).radius_pos]
    exact hρInner.trans h4
  let c := d.chart k x
  let B := IsNormalDiag.toBranch
    (I := I) (X.obj k) hcomplete hconn x hq he
  let pt : (X.obj k).M := c.hom xi
  let y0 : (X.obj k).M := c.hom z
  let dHom := mfderiv 𝓘(Real, E) I c.hom z
  let Z : (y : (X.obj k).M) → TangentSpace I y := fun y =>
    show TangentSpace I y from (B.inv (y, pt)).snd
  let S : Set (X.obj k).M :=
    {y | max (riemannianEDist I x y) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2)}
  have hSopen : IsOpen S := by
    dsimp only [S]
    exact isOpen_lt
      ((continuous_riemannianEDist (I := I) (X.obj k).metric x).max
        continuous_const) continuous_const
  have hyS : y0 ∈ S := by
    change max (riemannianEDist I x y0) (riemannianEDist I x pt) <
      ENNReal.ofReal (ρ / 2)
    with_unfolding_all
      exact hpairs
  have hdom : ∀ y ∈ S, (y, pt) ∈ B.dom := by
    intro y hy
    have hctrl := d.halfCage_ctrl k hcomplete hconn x hρ hρChart
      (by
        change max (riemannianEDist I x y) (riemannianEDist I x pt) <
          ENNReal.ofReal (ρ / 2) at hy
        exact hy)
    exact
      (IsNormalDiag.inv_is_min_ctrl (I := I) (X.obj k)
        hcomplete hconn x mb hq he hf
        hρ hρq hρm
        hctrl.1 hctrl.2.1 hctrl.2.2).choose_spec.1
  have hZat : MDifferentiableAt I I.tangent (T% Z) y0 :=
    ((B.inv_vector_contMDiffOn_at_fixed_target hdom).contMDiffAt
      (hSopen.mem_nhds hyS)).mdifferentiableAt (by simp)
  have hneg :
      (LeviCivita (I := I) (X.obj k).metric).toFun
          (fun y => -Z y) y0 (dHom v) =
        -(LeviCivita (I := I) (X.obj k).metric).toFun
          Z y0 (dHom v) := by
    have hsmul :=
      (LeviCivita (I := I) (X.obj k).metric).isCovariantDerivativeOnUniv.smul_const
        (-1 : Real) hZat
    have happ := congrArg (fun A => A (dHom v)) hsmul
    have hfun : (fun y => -Z y) = -Z := by
      funext y
      rfl
    rw [hfun]
    simpa only [Pi.smul_apply, neg_one_smul, neg_apply] using happ
  have hhess := d.hess_half k hcomplete hconn x hq he hf mb
    (dHom v) (dHom w) hmb hρ hρq hρInner
    (by simpa only [y0, pt] using hpairs)
  have hcov := d.inv_cov k hcomplete hconn x hq he hf hw v hzInner
  have hcov' :
      (LeviCivita (I := I) (X.obj k).metric).toFun Z y0 (dHom v) =
        dHom (((DifferentialGeometry.Geometry.Curvature.metricCov
          (I := 𝓘(Real, E)) (M := E)
          (c.totalMetric (X.obj k).metric)).toFun
          (fun u : E => (e.symm (u, xi)).2) z) v) := by
    simpa only [c, B, Z, y0, pt, dHom, LeviCivita,
      DifferentialGeometry.Geometry.Curvature.metricCov] using hcov.symm
  calc
    hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist pt) y0 (dHom v) (dHom w) =
      (X.obj k).metric.inner y0
        ((LeviCivita (I := I) (X.obj k).metric).toFun
          (fun y => -Z y) y0 (dHom v)) (dHom w) := by
            simpa only [B, Z, y0, pt] using hhess
    _ = (X.obj k).metric.inner y0
        (-(LeviCivita (I := I) (X.obj k).metric).toFun
          Z y0 (dHom v)) (dHom w) := by rw [hneg]
    _ = -((X.obj k).metric.inner y0
        ((LeviCivita (I := I) (X.obj k).metric).toFun
          Z y0 (dHom v)) (dHom w)) := by
            rw [ContinuousLinearMap.map_neg, neg_apply]
    _ = -((X.obj k).metric.inner y0
        (dHom (((DifferentialGeometry.Geometry.Curvature.metricCov
          (I := 𝓘(Real, E)) (M := E)
          (c.totalMetric (X.obj k).metric)).toFun
          (fun u : E => (e.symm (u, xi)).2) z) v)) (dHom w)) := by
            rw [hcov']
    _ = -c.metric (X.obj k).metric z
        (((DifferentialGeometry.Geometry.Curvature.metricCov
          (I := 𝓘(Real, E)) (M := E)
          (c.totalMetric (X.obj k).metric)).toFun
          (fun u : E => (e.symm (u, xi)).2) z) v) w := by
            with_unfolding_all
              exact congrArg (fun s : Real => -s)
                (c.metric_apply (X.obj k).metric z
                  (((DifferentialGeometry.Geometry.Curvature.metricCov
                    (I := 𝓘(Real, E)) (M := E)
                    (c.totalMetric (X.obj k).metric)).toFun
                    (fun u : E => (e.symm (u, xi)).2) z) v) w).symm

theorem cov_expand
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : SeqBallNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (mb :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      (d.chart k x).MetricBounds (X.obj k).metric)
    {z xi : E} (hw : (z, xi) ∈ e.target) (v : E) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    ∀ hzInner : z ∈ Metric.ball (0 : E) ((d.chart k x).radius / 4),
    (hmb : mb.radius = (d.chart k x).radius / 4) →
    let c := d.chart k x
    let hzMetric : z ∈ Metric.ball (0 : E) mb.radius := by
      rw [hmb]
      exact hzInner
    ((DifferentialGeometry.Geometry.Curvature.metricCov (I := 𝓘(Real, E)) (M := E)
        (c.totalMetric (X.obj k).metric)).toFun
        (fun u : E => (e.symm (u, xi)).2) z) v =
      fderiv Real (fun u : E => (e.symm (u, xi)).2) z v +
        MetricKoszul.koszulVec
          (mb.equiv.coercive (X.obj k).metric hzMetric)
          (fderiv Real (c.metric (X.obj k).metric) z)
          v (e.symm (z, xi)).2 := by
  classical
  intro hzInner hmb
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let hzMetric : z ∈ Metric.ball (0 : E) mb.radius := by
    rw [hmb]
    exact hzInner
  dsimp only
  let c := d.chart k x
  let V : E → E := fun u => (e.symm (u, xi)).2
  let VTan : (u : E) → TangentSpace 𝓘(Real, E) u := fun u => V u
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) (X.obj k) x (e a) (c := c) =
        diagExp (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k))
          (normalTangent (I := I) (X.obj k) x a (c := c)) at heData
  have hInvAt : ContDiffAt Real ∞
      (e.symm : E × E → E × E) (z, xi) :=
    (heData.2.2.2.2.1 (z, xi) hw).contDiffAt
      (e.open_target.mem_nhds hw)
  have hpair : ContDiffAt Real ∞ (fun u : E => (u, xi)) z :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  have hVcd : ContDiffAt Real ∞ V z := by
    with_unfolding_all
      exact (hInvAt.comp z hpair).snd
  have hVmd : MDifferentiableAt 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, E)) (T% VTan) z :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      (by simpa only [VTan] using hVcd)).mdifferentiableAt (by simp)
  have hcov := c.total_cov_fderiv (X.obj k).metric z hzInner
    (mb.equiv.coercive (X.obj k).metric hzMetric) V hVmd v
  with_unfolding_all
    exact hcov

theorem hess_lower
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : SeqBallNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (mb :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      (d.chart k x).MetricBounds (X.obj k).metric)
    (CB : Real)
    {z xi : E} (hw : (z, xi) ∈ e.target) (v : E) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let c := d.chart k x
    z ∈ Metric.ball (0 : E) (c.radius / 4) →
    (hmb : mb.radius = (d.chart k x).radius / 4) →
    (hCB : mb.C 1 ≤ CB) →
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ c.radius / 4 →
    max (riemannianEDist I x (c.hom z))
        (riemannianEDist I x (c.hom xi)) <
      ENNReal.ofReal (ρ / 2) →
    let dHom := mfderiv 𝓘(Real, E) I c.hom z
    (1 - 4 * (eta : Real) - 12 * CB * (q : Real)) *
        c.metric (X.obj k).metric z v v ≤
      hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist (c.hom xi)) (c.hom z)
        (dHom v) (dHom v) := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro hzInner hmb hCB hρ hρq hρInner hpairs
  let c := d.chart k x
  let V : E → E := fun u ↦ (e.symm (u, xi)).2
  let A : E →L[Real] E := fderiv Real V z
  have hzMetric : z ∈ Metric.ball (0 : E) mb.radius := by
    rw [hmb]
    exact hzInner
  let K : E := MetricKoszul.koszulVec
    (mb.equiv.coercive
      (X.obj k).metric hzMetric)
    (fderiv Real (c.metric (X.obj k).metric) z)
    v (e.symm (z, xi)).2
  let g : E →L[Real] E →L[Real] Real :=
    c.metric (X.obj k).metric z
  let dHom := mfderiv 𝓘(Real, E) I c.hom z
  have heData := he
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ a ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) (X.obj k) x (e a) (c := c) =
        diagExp (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k))
          (normalTangent (I := I) (X.obj k) x a (c := c)) at heData
  have hInvDiff : DifferentiableAt Real
      (e.symm : E × E → E × E) (z, xi) :=
    ((heData.2.2.2.2.1 (z, xi) hw).contDiffAt
      (e.open_target.mem_nhds hw)).differentiableAt (by simp)
  have hAop : ‖A + ContinuousLinearMap.id Real E‖ ≤ (eta : Real) := by
    simpa only [A, V] using PhaseFlow.invVelocity_fderiv_le happrox
      (e.open_target.mem_nhds hw) hInvDiff
  have hAeval :
      ‖(A + ContinuousLinearMap.id Real E) v‖ ≤
        (eta : Real) * ‖v‖ :=
    (A + ContinuousLinearMap.id Real E).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right hAop (norm_nonneg v))
  have hpre : e.symm (z, xi) ∈ Metric.ball (0 : E × E) q := by
    rw [← heData.1]
    exact e.map_target hw
  have hpreNorm : ‖e.symm (z, xi)‖ < (q : Real) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hpre
  have hVnorm : ‖(e.symm (z, xi)).2‖ ≤ (q : Real) :=
    (norm_snd_le (e.symm (z, xi))).trans hpreNorm.le
  have hKnorm : ‖K‖ ≤ 3 * CB * ‖v‖ * (q : Real) := by
    refine (mb.koszul_vec_norm_le
      (X.obj k).metric hzMetric v (e.symm (z, xi)).2).trans ?_
    have hC0 : 0 ≤ mb.C 1 := mb.C_nonneg 1
    have hstep : 3 * mb.C 1 * ‖v‖ * ‖(e.symm (z, xi)).2‖ ≤
        3 * mb.C 1 * ‖v‖ * (q : Real) :=
      mul_le_mul_of_nonneg_left hVnorm
        (mul_nonneg (mul_nonneg (by norm_num) hC0) (norm_nonneg v))
    have hstep2 : 3 * mb.C 1 * ‖v‖ ≤ 3 * CB * ‖v‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
    exact hstep.trans (mul_le_mul_of_nonneg_right hstep2 (NNReal.coe_nonneg q))
  have hquad := mb.equiv z hzMetric v
  have hg0 : 0 ≤ g v v := by
    dsimp only [g]
    exact (mul_nonneg (by norm_num) (sq_nonneg ‖v‖)).trans hquad.1
  have hvSq : ‖v‖ ^ 2 ≤ 2 * g v v := by
    dsimp only [g]
    nlinarith [hquad.1]
  have hAabs :
      |g ((A + ContinuousLinearMap.id Real E) v) v| ≤
        4 * (eta : Real) * g v v := by
    calc
      |g ((A + ContinuousLinearMap.id Real E) v) v| ≤
          2 * ‖(A + ContinuousLinearMap.id Real E) v‖ * ‖v‖ := by
            dsimp only [g]
            exact mb.equiv.abs_apply_le
              (X.obj k).metric hzMetric _ _
      _ ≤ 2 * ((eta : Real) * ‖v‖) * ‖v‖ := by
        gcongr
      _ ≤ 4 * (eta : Real) * g v v := by
        have heta0 : 0 ≤ (eta : Real) := NNReal.coe_nonneg eta
        nlinarith
  have hKabs :
      |g K v| ≤ 12 * CB * (q : Real) * g v v := by
    calc
      |g K v| ≤ 2 * ‖K‖ * ‖v‖ := by
        dsimp only [g]
        exact mb.equiv.abs_apply_le
          (X.obj k).metric hzMetric _ _
      _ ≤ 2 * (3 * CB * ‖v‖ * (q : Real)) * ‖v‖ := by
        gcongr
      _ ≤ 12 * CB * (q : Real) * g v v := by
        have hC0 : 0 ≤ CB := (mb.C_nonneg 1).trans hCB
        have hq0 : 0 ≤ (q : Real) := NNReal.coe_nonneg q
        calc
          2 * (3 * CB * ‖v‖ * (q : Real)) * ‖v‖ =
              6 * CB * (q : Real) * ‖v‖ ^ 2 := by ring
          _ ≤ 6 * CB * (q : Real) * (2 * g v v) := by
            gcongr
          _ = 12 * CB * (q : Real) * g v v := by ring
  have hdecomp :
      -g (A v + K) v =
        g v v - g ((A + ContinuousLinearMap.id Real E) v) v - g K v := by
    have hAg : g (A v) v =
        g ((A + ContinuousLinearMap.id Real E) v) v - g v v := by
      have hsum :
          (A + ContinuousLinearMap.id Real E) v = A v + v := by
        simp only [add_apply,
          ContinuousLinearMap.id_apply]
      rw [hsum, map_add, add_apply]
      ring
    calc
      -g (A v + K) v = -(g (A v) v + g K v) := by
        rw [map_add, add_apply]
      _ = -(g ((A + ContinuousLinearMap.id Real E) v) v -
          g v v + g K v) := by rw [hAg]
      _ = g v v - g ((A + ContinuousLinearMap.id Real E) v) v -
          g K v := by ring
  have hhess := d.hess_coord k hcomplete hconn x hq he hf mb hw v v
    hzInner hmb hρ hρq hρInner hpairs
  have hcov := d.cov_expand k hcomplete hconn x he mb hw v hzInner hmb
  have hhess' :
      hessFun (I := I) (X.obj k).metric
          (CenterOfMass.halfSqDist (c.hom xi)) (c.hom z)
          (dHom v) (dHom v) =
        -g (A v + K) v := by
    rw [hhess, hcov]
  rw [hhess', hdecomp]
  have hAupper : g ((A + ContinuousLinearMap.id Real E) v) v ≤
      4 * (eta : Real) * g v v := (le_abs_self _).trans hAabs
  have hKupper : g K v ≤
      12 * CB * (q : Real) * g v v :=
    (le_abs_self _).trans hKabs
  nlinarith

theorem hess_sixth
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : SeqBallNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < (1 / 24 : NNReal))
    (mb :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      (d.chart k x).MetricBounds (X.obj k).metric)
    (CB : Real)
    (hqAcc : 3 * CB * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real))
    {z xi : E} (hw : (z, xi) ∈ e.target) (v : E) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let c := d.chart k x
    z ∈ Metric.ball (0 : E) (c.radius / 4) →
    (hmb : mb.radius = (d.chart k x).radius / 4) →
    (hCB : mb.C 1 ≤ CB) →
    0 < ρ →
    2 * ρ < (q : Real) →
    ρ ≤ c.radius / 4 →
    max (riemannianEDist I x (c.hom z))
        (riemannianEDist I x (c.hom xi)) <
      ENNReal.ofReal (ρ / 2) →
    let dHom := mfderiv 𝓘(Real, E) I c.hom z
    (1 / 6 : Real) * c.metric (X.obj k).metric z v v ≤
      hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist (c.hom xi)) (c.hom z)
        (dHom v) (dHom v) := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro hzInner hmb hCB hρ hρq hρInner hpairs
  have hlower := d.hess_lower k hcomplete hconn x hq he hf happrox mb CB
    hw v hzInner hmb hCB hρ hρq hρInner hpairs
  have hqReal : 0 < (q : Real) := by exact_mod_cast hq
  have hqCoef : 12 * CB * (q : Real) ≤ (2 / 3 : Real) := by
    refine le_of_mul_le_mul_right ?_ hqReal
    nlinarith [hqAcc]
  have hetaReal : (eta : Real) < (1 / 24 : Real) := by
    exact_mod_cast heta
  have hcoef : (1 / 6 : Real) ≤
      1 - 4 * (eta : Real) - 12 * CB * (q : Real) := by
    nlinarith
  let c := d.chart k x
  have hzMetric : z ∈ Metric.ball (0 : E) mb.radius := by
    rw [hmb]
    exact hzInner
  have hquad := mb.equiv z hzMetric v
  have hg0 : 0 ≤ c.metric (X.obj k).metric z v v :=
    (mul_nonneg (by norm_num) (sq_nonneg ‖v‖)).trans hquad.1
  exact (mul_le_mul_of_nonneg_right hcoef hg0).trans hlower

theorem hess_pos
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : SeqBallNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < (1 / 24 : NNReal))
    (mb :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      (d.chart k x).MetricBounds (X.obj k).metric)
    (CB : Real)
    (hqAcc : 3 * CB * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real)) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let c := d.chart k x
    (hmb : mb.radius = (d.chart k x).radius / 4) →
    (hCB : mb.C 1 ≤ CB) →
    ρ ≤ c.radius / 4 →
    0 < ρ →
    2 * ρ < (q : Real) →
    ∀ {y pt : (X.obj k).M},
      max (riemannianEDist I x y) (riemannianEDist I x pt) <
          ENNReal.ofReal (ρ / 2) →
      ∀ {v : TangentSpace I y}, v ≠ 0 →
        0 < hessFun (I := I) (X.obj k).metric
          (CenterOfMass.halfSqDist pt) y v v := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro hmb hCB hρInner hρ hρq y pt hpairs v hv
  let c := d.chart k x
  have hρm : ρ ≤ mb.radius := by
    rw [hmb]
    exact hρInner
  have hρChart : ρ ≤ c.radius := by
    have hc : c.radius / 4 ≤ c.radius := by
      nlinarith [c.radius_pos]
    exact hρInner.trans hc
  have hyCtrl := d.halfCage_ctrl k hcomplete hconn x
    hρ hρChart hpairs
  have hpairs' :
      max (riemannianEDist I x pt) (riemannianEDist I x y) <
        ENNReal.ofReal (ρ / 2) := by
    simpa only [max_comm] using hpairs
  have hptCtrl := d.halfCage_ctrl k hcomplete hconn x
    hρ hρChart hpairs'
  let z : E := c.inv y
  let xi : E := c.inv pt
  have hzInner : z ∈ Metric.ball (0 : E) (c.radius / 4) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hyCtrl.2.1.trans_le hρInner
  have hzBall : z ∈ Metric.ball (0 : E) mb.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hyCtrl.2.1.trans_le hρm
  have hdom :
      (y, pt) ∈ (IsNormalDiag.toBranch
        (I := I) (X.obj k) hcomplete hconn x hq he).dom :=
    (IsNormalDiag.inv_is_min_ctrl (I := I) (X.obj k)
      hcomplete hconn x mb hq he hf
      hρ hρq hρm
      hyCtrl.1 hyCtrl.2.1 hyCtrl.2.2).choose_spec.1
  have hw : (z, xi) ∈ e.target := by
    simpa only [z, xi, c] using
      IsNormalDiag.target_of_inv_dom (I := I) (X.obj k)
        hcomplete hconn x hq he hyCtrl.1 hptCtrl.1 hdom
  have hzSource : z ∈ c.hom.source :=
    c.ball_subset (c.inner_subset hzInner)
  let hloc : IsLocalDiffeomorphAt 𝓘(Real, E) I 1 c.hom z :=
    PartialDiffeomorph.isLocalDiffeomorphAt
      (I := 𝓘(Real, E)) (J := I) (n := 1) c.hom hzSource
  let dHomEquiv : E ≃L[Real] TangentSpace I (c.hom z) :=
    hloc.mfderivToContinuousLinearEquiv (by norm_num)
  let u : E := dHomEquiv.symm v
  have hu : u ≠ 0 := by
    intro hu0
    apply hv
    change dHomEquiv.symm v = 0 at hu0
    have hzero := congrArg (fun w => dHomEquiv w) hu0
    have happly : dHomEquiv (dHomEquiv.symm v) = v :=
      dHomEquiv.apply_symm_apply v
    have hzero' : dHomEquiv (dHomEquiv.symm v) = 0 :=
      hzero.trans (map_zero dHomEquiv)
    exact happly.symm.trans hzero'
  have hdHom : mfderiv 𝓘(Real, E) I c.hom z u = v := by
    have hcoe := hloc.mfderivToContinuousLinearEquiv_coe (by norm_num)
    change (mfderiv 𝓘(Real, E) I c.hom z) u = v
    rw [← hcoe, ContinuousLinearEquiv.coe_coe]
    change dHomEquiv (dHomEquiv.symm v) = v
    exact dHomEquiv.apply_symm_apply v
  have hyDecode : c.hom z = y := by
    with_unfolding_all
      exact c.restrictBall.right_inv hyCtrl.1
  have hptDecode : c.hom xi = pt := by
    with_unfolding_all
      exact c.restrictBall.right_inv hptCtrl.1
  have hmetric := mb.equiv z hzBall u
  have hnorm : 0 < ‖u‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hgpos : 0 < c.metric (X.obj k).metric z u u := by
    nlinarith [hmetric.1]
  have hpairsModel :
      max (riemannianEDist I x (c.hom z))
          (riemannianEDist I x (c.hom xi)) <
        ENNReal.ofReal (ρ / 2) := by
    simpa only [hyDecode, hptDecode] using hpairs
  have hhess := d.hess_sixth k hcomplete hconn x hq he hf
    happrox heta mb CB hqAcc hw u hzInner hmb hCB hρ hρq hρInner hpairsModel
  dsimp only at hhess
  have hdHom' :
      mfderiv 𝓘(Real, E) I (d.chart k x).hom z u = v := by
    simpa only [c] using hdHom
  have hyDecode' : (d.chart k x).hom z = y := by
    simpa only [c] using hyDecode
  rw [hdHom', hyDecode'] at hhess
  have hhess' : (1 / 6 : Real) *
        c.metric (X.obj k).metric z u u ≤
      hessFun (I := I) (X.obj k).metric
        (CenterOfMass.halfSqDist pt) y v v := by
    simpa only [c, hptDecode] using hhess
  nlinarith

omit [CompleteSpace E] in
theorem center_of_mass_normal_coordinate_equation
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : SeqBallNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (mb :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      (d.chart k x).MetricBounds (X.obj k).metric)
    {ι : Type} [Fintype ι] (mu : ι → Real)
    (points : ι → (X.obj k).M)
    (join : (X.obj k).M → (X.obj k).M → Real → (X.obj k).M)
    (p : (X.obj k).M) (r : Real) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    ∀ h : CenterOfMassConditions (I := I) (X.obj k).metric mu points join p r,
      (hmb : mb.radius = (d.chart k x).radius / 4) →
      0 < ρ →
      2 * ρ < (q : Real) →
      ρ ≤ (d.chart k x).radius / 4 →
      let y := centerOfMass (I := I) (X.obj k).metric mu points join p r h
      (∀ i, max (riemannianEDist I x y)
          (riemannianEDist I x (points i)) < ENNReal.ofReal (ρ / 2)) →
      let c := d.chart k x
      let B := IsNormalDiag.toBranch
        (I := I) (X.obj k) hcomplete hconn x hq he
      let z := c.inv y
      let xi : ι → E := fun i => c.inv (points i)
      y ∈ c.restrictBall.target ∧
        z ∈ Metric.ball (0 : E) c.radius ∧
        (∀ i, xi i ∈ Metric.ball (0 : E) c.radius) ∧
        (∀ i, (z, xi i) ∈ e.target) ∧
        (∀ i, (c.hom z, c.hom (xi i)) ∈ B.chartCoordinateDomain c) ∧
        chartCenterOfMassEquation (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k)) x c B z (mu, xi) = 0 := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro h hmb hρ hρq hρInner
  have hρm : ρ ≤ mb.radius := by
    rw [hmb]
    exact hρInner
  have hρChart : ρ ≤ (d.chart k x).radius := by
    have h4 : (d.chart k x).radius / 4 ≤ (d.chart k x).radius := by
      linarith [(d.chart k x).radius_pos]
    exact hρInner.trans h4
  dsimp only
  let y := centerOfMass (I := I) (X.obj k).metric mu points join p r h
  intro hpairs
  let c := d.chart k x
  let B := IsNormalDiag.toBranch
    (I := I) (X.obj k) hcomplete hconn x hq he
  let z := c.inv y
  let xi : ι → E := fun i => c.inv (points i)
  obtain ⟨i₀, _hi₀⟩ := h.μ_pos
  have hyCtrl :
      y ∈ c.restrictBall.target ∧ ‖c.inv y‖ < ρ ∧
        riemannianEDist I y (points i₀) < ENNReal.ofReal ρ := by
    simpa only [c] using
      d.halfCage_ctrl k hcomplete hconn x hρ hρChart (hpairs i₀)
  have hptCtrl (i : ι) :
      points i ∈ c.restrictBall.target ∧ ‖c.inv (points i)‖ < ρ ∧
        riemannianEDist I (points i) y < ENNReal.ofReal ρ := by
    have hpairs' :
        max (riemannianEDist I x (points i)) (riemannianEDist I x y) <
          ENNReal.ofReal (ρ / 2) := by
      simpa only [max_comm] using hpairs i
    simpa only [c] using
      d.halfCage_ctrl k hcomplete hconn x hρ hρChart hpairs'
  have hzBall : z ∈ Metric.ball (0 : E) c.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hyCtrl.2.1.trans_le hρChart
  have hxiBall (i : ι) : xi i ∈ Metric.ball (0 : E) c.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (hptCtrl i).2.1.trans_le hρChart
  have hdiff (i : ι) : MDifferentiableAt I 𝓘(Real, Real)
      (CenterOfMass.halfSqDist (points i)) y := by
    let S : Set (X.obj k).M :=
      {w | max (riemannianEDist I x w)
        (riemannianEDist I x (points i)) < ENNReal.ofReal (ρ / 2)}
    have hSopen : IsOpen S := by
      dsimp only [S]
      exact isOpen_lt
        ((continuous_riemannianEDist (I := I) (X.obj k).metric x).max
          continuous_const) continuous_const
    have hsmooth : ContMDiffOn I 𝓘(Real) ∞
        (CenterOfMass.halfSqDist (points i)) S := by
      simpa only [S] using
        d.halfSqDist_contMDiffOn k hcomplete hconn x hq he hf mb hmb
          hρ hρq hρInner
    have hyS : y ∈ S := by
      change max (riemannianEDist I x y) (riemannianEDist I x (points i)) <
        ENNReal.ofReal (ρ / 2)
      exact hpairs i
    exact (hsmooth.contMDiffAt
      (hSopen.mem_nhds hyS)).mdifferentiableAt (by simp)
  have hgrad (i : ι) :
      gradientFun (I := I) (X.obj k).metric
          (CenterOfMass.halfSqDist (points i)) y =
        -(show TangentSpace I y from (B.inv (y, points i)).snd) := by
    simpa only [B, y] using
      d.grad_half k hcomplete hconn x hq he hf mb hmb hρ hρq hρInner
        (hpairs i)
  have hsum : ∑ i : ι, mu i •
      (show TangentSpace I y from (B.inv (y, points i)).snd) = 0 := by
    simpa only [y] using
      centerOfMass.invB_equation (I := I) h
        (fun i => show TangentSpace I y from (B.inv (y, points i)).snd)
        hdiff hgrad
  have hdom (i : ι) : (y, points i) ∈ B.dom := by
    have hctrl := d.halfCage_ctrl k hcomplete hconn x
      hρ hρChart (hpairs i)
    exact
      (IsNormalDiag.inv_is_min_ctrl (I := I) (X.obj k)
        hcomplete hconn x mb hq he hf
        hρ hρq hρm
        hctrl.1 hctrl.2.1 hctrl.2.2).choose_spec.1
  have htgt (i : ι) : (z, xi i) ∈ e.target := by
    simpa only [z, xi, c] using
      IsNormalDiag.target_of_inv_dom (I := I) (X.obj k)
        hcomplete hconn x hq he hyCtrl.1 (hptCtrl i).1 (hdom i)
  have hyDecode : c.hom z = y := by
    with_unfolding_all
      exact c.restrictBall.right_inv hyCtrl.1
  have hptDecode (i : ι) : c.hom (xi i) = points i := by
    with_unfolding_all
      exact c.restrictBall.right_inv (hptCtrl i).1
  have hreadDom (i : ι) :
      (c.hom z, c.hom (xi i)) ∈ B.chartCoordinateDomain c := by
    change (c.hom z, c.hom (xi i)) ∈ B.dom ∧
      c.hom z ∈ c.restrictBall.target
    rw [hyDecode, hptDecode]
    exact ⟨hdom i, hyCtrl.1⟩
  have hsum' : ∑ i : ι, mu i •
      (show TangentSpace I (c.hom z) from
        (B.inv (c.hom z, c.hom (xi i))).snd) = 0 := by
    rw [hyDecode]
    calc
      ∑ i : ι, mu i •
          (show TangentSpace I y from
            (B.inv (y, c.hom (xi i))).snd) =
          ∑ i : ι, mu i •
            (show TangentSpace I y from (B.inv (y, points i)).snd) := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [hptDecode i]
      _ = 0 := hsum
  have hzero :
      chartCenterOfMassEquation (I := I) (X.obj k).metric
        (normal_enorm (I := I) (X.obj k)) x c B z (mu, xi) = 0 :=
    chartCenterOfMassEquation_zero_of_sum (I := I) (X.obj k).metric
      (normal_enorm (I := I) (X.obj k)) x c B z mu xi
      hzBall hreadDom hsum'
  exact ⟨hyCtrl.1, hzBall, hxiBall, htgt, hreadDom, hzero⟩

theorem center_of_mass_satisfies_normal_coordinate_equation
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : SeqBallNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    {eta : NNReal}
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < 1)
    (mb :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      (d.chart k x).MetricBounds (X.obj k).metric)
    {ι : Type} [Fintype ι] (mu : ι → Real)
    (points : ι → (X.obj k).M)
    (join : (X.obj k).M → (X.obj k).M → Real → (X.obj k).M)
    (p : (X.obj k).M) (r : Real)
    (hsum : ∑ i, mu i = 1) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    ∀ h : CenterOfMassConditions (I := I) (X.obj k).metric mu points join p r,
      (hmb : mb.radius = (d.chart k x).radius / 4) →
      0 < ρ →
      2 * ρ < (q : Real) →
      ρ ≤ (d.chart k x).radius / 4 →
      let y := centerOfMass (I := I) (X.obj k).metric mu points join p r h
      (∀ i, max (riemannianEDist I x y)
          (riemannianEDist I x (points i)) < ENNReal.ofReal (ρ / 2)) →
      let c := d.chart k x
      let B := IsNormalDiag.toBranch
        (I := I) (X.obj k) hcomplete hconn x hq he
      let z := c.inv y
      let xi : ι → E := fun i => c.inv (points i)
      y ∈ c.restrictBall.target ∧
        HasCenterOfMassChartSolution (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k)) x c B z (mu, xi) := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  intro h hmb hρ hρq hρInner
  dsimp only
  let y := centerOfMass (I := I) (X.obj k).metric mu points join p r h
  intro hpairs
  let c := d.chart k x
  let B := IsNormalDiag.toBranch
    (I := I) (X.obj k) hcomplete hconn x hq he
  let z := c.inv y
  let xi : ι → E := fun i => c.inv (points i)
  have hdata := d.center_of_mass_normal_coordinate_equation
    k hcomplete hconn x hq he hf mb
    mu points join p r h hmb hρ hρq hρInner hpairs
  rcases hdata with ⟨hy, hz, hxi, htgt, hdom, hzero⟩
  have hsol := IsNormalDiag.chartCenterOfMassEquation_has_strict_solution (I := I) (X.obj k)
    hcomplete hconn x hq he hf happrox heta z mu xi
    htgt h.μ_nonneg hsum ⟨hz, hxi, hdom, hzero⟩
  exact ⟨hy, hz, hxi, hdom, hzero, hsol⟩

end SeqBallNormalChartData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/NormalCoordinates/BoundedGeometryReplay.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/StrictDistance/BoundedGeometry.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold NNReal Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

namespace BoundedGeometryNormalChartData

theorem strict_distance_convexity
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q eta : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
      x q δ e (c := d.chart k x))
    (hf : NormalDiagFence (I := I) (X.obj k) x q e
      (c := d.chart k x))
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) e.target eta)
    (heta : eta < (1 / 24 : NNReal))
    (hqAcc : 3 * d.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real))
    {ι : Type} [Fintype ι] (points : ι → (X.obj k).M)
    (p : (X.obj k).M) (r R : Real) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    letI : MetricSpace (X.obj k).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
    let c := d.chart k x
    ρ ≤ c.radius / 4 →
    0 < ρ →
    2 * ρ < (q : Real) →
    0 < r →
    dist x p ≤ R →
    (∀ i, dist p (points i) < r) →
    ENNReal.ofReal (R + 6 * r) < ENNReal.ofReal (ρ / 2) →
    StrictDistanceConvexity (I := I) (X.obj k).metric points
      (minJoin (I := I) (X.obj k).metric
        (normal_enorm (I := I) (X.obj k))) p r := by
  classical
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : MetricSpace (X.obj k).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj k).M)
  dsimp only
  intro hρInner hρ hρq hr hxp hpts hcage
  let hEnorm := normal_enorm (I := I) (X.obj k)
  let join := minJoin (I := I) (X.obj k).metric hEnorm
  let c := d.chart k x
  have hc4 : c.radius / 4 ≤ c.radius := by
    nlinarith [c.radius_pos]
  have hsub4 : Metric.ball (0 : E) (c.radius / 4) ⊆
      Metric.ball (0 : E) c.radius :=
    Metric.ball_subset_ball hc4
  let mb : (d.chart k x).MetricBounds (X.obj k).metric :=
    { C := d.metricC
      C_nonneg := d.metricC_nonneg
      radius := c.radius / 4
      radius_pos := by linarith [c.radius_pos]
      equiv := fun z hz v => (d.metricBounds k x).equiv z (hsub4 hz) v
      deriv := fun q z hz => (d.metricBounds k x).deriv q z (hsub4 hz) }
  have hmb : mb.radius = (d.chart k x).radius / 4 := rfl
  have hR6pos : 0 < R + 6 * r := by
    nlinarith [show 0 ≤ dist x p from dist_nonneg]
  have hjoin_dist (a b : (X.obj k).M) {t : Real} (ht : 0 ≤ t) :
      dist a (join a b t) ≤ dist a b * t := by
    have hed := minJoin_edist_le
      (I := I) (X.obj k).metric hEnorm a b ht
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    have hmul : 0 ≤ (riemannianEDist I a b).toReal * t :=
      mul_nonneg ENNReal.toReal_nonneg ht
    rw [ENNReal.toReal_ofReal hmul] at hmono
    simpa only [join, ← HopfRinow.riemMetric_dist_eq] using hmono
  have hjoin_cage (a : (X.obj k).M)
      (ha : a ∈ Metric.closedBall p (2 * r)) (b : (X.obj k).M)
      (hbmem : b ∈ Metric.closedBall p (2 * r)) {t : Real}
      (ht : t ∈ unitInterval) :
      dist x (join a b t) ≤ R + 6 * r := by
    have ha' : dist p a ≤ 2 * r := by
      simpa only [dist_comm] using Metric.mem_closedBall.mp ha
    have hb' : dist p b ≤ 2 * r := by
      simpa only [dist_comm] using Metric.mem_closedBall.mp hbmem
    have hab : dist a b ≤ 4 * r := by
      calc
        dist a b ≤ dist a p + dist p b := dist_triangle _ _ _
        _ ≤ 4 * r := by
          have hap : dist a p ≤ 2 * r := Metric.mem_closedBall.mp ha
          linarith
    have hajoin : dist a (join a b t) ≤ 4 * r := by
      have hraw := hjoin_dist a b ht.1
      have habt : dist a b * t ≤ 4 * r := by
        calc
          dist a b * t ≤ dist a b * 1 :=
            mul_le_mul_of_nonneg_left ht.2 dist_nonneg
          _ ≤ 4 * r := by simpa only [mul_one] using hab
      exact hraw.trans habt
    calc
      dist x (join a b t) ≤
          dist x p + dist p a + dist a (join a b t) :=
        dist_triangle4 _ _ _ _
      _ ≤ R + 6 * r := by linarith
  have hriem_eq (a b : (X.obj k).M) :
      riemannianEDist I a b = ENNReal.ofReal (dist a b) := by
    rw [HopfRinow.riemMetric_dist_eq]
    exact (ENNReal.ofReal_toReal
      (riemannianEDist_ne_top (I := I) a b)).symm
  have hpair_cage (pt : (X.obj k).M) (hpt : dist x pt < R + 6 * r)
      (a : (X.obj k).M) (ha : a ∈ Metric.closedBall p (2 * r))
      (b : (X.obj k).M) (hbmem : b ∈ Metric.closedBall p (2 * r))
      {t : Real} (ht : t ∈ unitInterval) :
      max (riemannianEDist I x (join a b t))
          (riemannianEDist I x pt) <
        ENNReal.ofReal (ρ / 2) := by
    rw [max_lt_iff]
    constructor
    · have hjoinEd : riemannianEDist I x (join a b t) ≤
          ENNReal.ofReal (R + 6 * r) := by
        rw [hriem_eq]
        exact ENNReal.ofReal_le_ofReal (hjoin_cage a ha b hbmem ht)
      exact hjoinEd.trans_lt hcage
    · have hptEd : riemannianEDist I x pt <
          ENNReal.ofReal (R + 6 * r) := by
        rw [hriem_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hR6pos).2 hpt
      exact hptEd.trans hcage
  have hpCage : dist x p < R + 6 * r := by
    linarith
  have hptsCage (i : ι) : dist x (points i) < R + 6 * r := by
    calc
      dist x (points i) ≤ dist x p + dist p (points i) :=
        dist_triangle _ _ _
      _ < R + r := add_lt_add_of_le_of_lt hxp (hpts i)
      _ < R + 6 * r := by nlinarith
  have hstrict_pt (pt : (X.obj k).M) (hpt : dist x pt < R + 6 * r)
      (a : (X.obj k).M) (ha : a ∈ Metric.closedBall p (2 * r))
      (b : (X.obj k).M) (hbmem : b ∈ Metric.closedBall p (2 * r))
      (hab : a ≠ b) :
      StrictConvexOn Real unitInterval
        (fun t : Real => CenterOfMass.halfSqDist pt (join a b t)) := by
    let S : Set (X.obj k).M :=
      {y | max (riemannianEDist I x y) (riemannianEDist I x pt) <
        ENNReal.ofReal (ρ / 2)}
    let γ : Real → (X.obj k).M := join a b
    let v₀ : TangentSpace I a := minimizingVec
      (I := I) (X.obj k).metric hEnorm a b
    have hSopen : IsOpen S := by
      dsimp only [S]
      exact isOpen_lt
        ((continuous_riemannianEDist (I := I) (X.obj k).metric x).max
          continuous_const) continuous_const
    have hsmooth : ContMDiffOn I 𝓘(Real) ∞
        (CenterOfMass.halfSqDist pt) S := by
      simpa only [S] using
        SeqBallNormalChartData.halfSqDist_contMDiffOn
          (SeqBallNormalChartData.ofBoundedGeometryNormalChartData d)
          k hcomplete hconn x hq he hf mb hmb hρ hρq hρInner
    have hmap : MapsTo γ unitInterval S := by
      intro t ht
      with_unfolding_all
        exact hpair_cage pt hpt a ha b hbmem ht
    have hgeo : IsGeodesic (I := I) (X.obj k).metric γ := by
      with_unfolding_all
        exact intrinsicGeodesic_isGeodesic
          (I := I) (X.obj k).metric hEnorm a v₀
    have hγcont : Continuous γ := by
      simpa only [γ, join] using
        minJoin_cont (I := I) (X.obj k).metric hEnorm a b
    have hγsmooth : ContMDiff 𝓘(Real) I ∞ γ :=
      isGeodesic_contMDiff (I := I) (X.obj k).metric hgeo hγcont
    have hv₀ : v₀ ≠ 0 := by
      intro hvzero
      apply hab
      calc
        a = expMapIntrinsic (I := I) (X.obj k).metric hEnorm a 0 :=
          (expMapIntrinsic_zero
            (I := I) (X.obj k).metric hEnorm a).symm
        _ = expMapIntrinsic (I := I) (X.obj k).metric hEnorm a v₀ := by
          rw [hvzero]
        _ = b := by
          simpa only [v₀] using
            minimizingVec_exp (I := I) (X.obj k).metric hEnorm a b
    have hvel (t : Real) :
        mfderiv 𝓘(Real) I γ t 1 ≠ 0 := by
      intro hzero
      have hspeed := intrinsicGeodesic_speedSq_eq
        (I := I) (X.obj k).metric hEnorm a v₀ t
      have hspeed' : (X.obj k).metric.inner (γ t)
          (mfderiv 𝓘(Real) I γ t 1) (mfderiv 𝓘(Real) I γ t 1) =
          (X.obj k).metric.inner a v₀ v₀ := by
        with_unfolding_all
          exact hspeed
      have hlaunch : 0 < (X.obj k).metric.inner a v₀ v₀ :=
        (X.obj k).metric.pos a v₀ hv₀
      apply ne_of_gt hlaunch
      rw [← hspeed', hzero]
      simp
    have hcont : ContinuousOn
        ((CenterOfMass.halfSqDist pt) ∘ γ) unitInterval :=
      hsmooth.continuousOn.comp hγsmooth.continuous.continuousOn hmap
    have hmem : MapsTo γ (interior unitInterval) S :=
      fun t ht => hmap (interior_subset ht)
    have hpos : ∀ t ∈ interior unitInterval,
        0 < hessFun (I := I) (X.obj k).metric
          (CenterOfMass.halfSqDist pt) (γ t)
          (mfderiv 𝓘(Real) I γ t 1)
          (mfderiv 𝓘(Real) I γ t 1) := by
      intro t ht
      exact SeqBallNormalChartData.hess_pos
        (SeqBallNormalChartData.ofBoundedGeometryNormalChartData d)
        k hcomplete hconn x hq he hf happrox heta mb (d.metricC 1) hqAcc
        hmb le_rfl hρInner hρ hρq
        (by
          with_unfolding_all
            exact hmem ht) (hvel t)
    with_unfolding_all
      exact strictConvex_geo (I := I) (X.obj k).metric hSopen hsmooth
        hγsmooth hgeo (convex_Icc (0 : Real) 1) hcont hmem hpos
  change StrictDistanceConvexity (I := I) (X.obj k).metric points join p r
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha b hbmem hab
    have hstrictP := hstrict_pt p hpCage a ha b hbmem hab
    have hlt := hstrictP.2 unitInterval.zero_mem unitInterval.one_mem
      (by norm_num : (0 : Real) ≠ 1)
      (by norm_num : (0 : Real) < 1 / 2)
      (by norm_num : (0 : Real) < 1 / 2)
      (by norm_num : (1 / 2 : Real) + 1 / 2 = 1)
    norm_num at hlt
    have hltMid :
        CenterOfMass.halfSqDist p (join a b (1 / 2 : Real)) <
          (1 / 2 : Real) * CenterOfMass.halfSqDist p a +
            (1 / 2 : Real) * CenterOfMass.halfSqDist p b := by
      simpa only [join, minJoin_zero, minJoin_one, one_smul,
        Function.comp_apply, smul_eq_mul] using hlt
    have hRnonneg : 0 ≤ 2 * r := by positivity
    have haDist : dist a p ≤ 2 * r := Metric.mem_closedBall.mp ha
    have hbDist : dist b p ≤ 2 * r := Metric.mem_closedBall.mp hbmem
    have haSq : dist a p ^ 2 ≤ (2 * r) ^ 2 :=
      (sq_le_sq₀ dist_nonneg hRnonneg).2 haDist
    have hbSq : dist b p ^ 2 ≤ (2 * r) ^ 2 :=
      (sq_le_sq₀ dist_nonneg hRnonneg).2 hbDist
    have hsq : dist (join a b (1 / 2 : Real)) p ^ 2 ≤
        (2 * r) ^ 2 := by
      simp only [CenterOfMass.halfSqDist] at hltMid
      nlinarith
    exact Metric.mem_closedBall.2
      ((sq_le_sq₀ dist_nonneg hRnonneg).1 hsq)
  · intro a _ha b _hb
    exact minJoin_zero (I := I) (X.obj k).metric hEnorm a b
  · intro a _ha b _hb
    exact minJoin_one (I := I) (X.obj k).metric hEnorm a b
  · intro i a ha b hbmem hab
    exact hstrict_pt (points i) (hptsCage i) a ha b hbmem hab

end BoundedGeometryNormalChartData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/StrictDistance/BoundedGeometry.lean ======
