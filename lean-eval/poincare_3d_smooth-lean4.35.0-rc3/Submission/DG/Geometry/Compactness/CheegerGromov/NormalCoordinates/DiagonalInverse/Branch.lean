-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/Existence.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalChart/Intrinsic.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalChart/Defs.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalCoordinates/Phase.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/Branch.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Bounds
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.Endpoint
import Submission.DG.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalCoordinates.IntrinsicGeometry
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.ChartFamily
import Submission.DG.Geometry.Exponential.DiagonalExponential.InverseCoordinates
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.Flow

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/Existence.lean ======
section


open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff ENNReal NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

theorem exists_normalDiagonal
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X)
    (k : Nat) (x : (X.obj k).M) {r : Real}
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (hrMetric : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (h.radius k x))
    (hrQuarter :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric x / 4))
    (q : NNReal) (hq : 0 < q)
    (hqWide : 6 * (q : Real) < r)
    (hqAccel : 3 * h.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real))
    (herr : PhaseFlow.phaseErr (normalPhaseK h (2 * q)) <
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹) :
    ∃ (δ : Real) (e : OpenPartialHomeomorph (E × E) (E × E)),
      0 < δ ∧
      δ = ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ -
          PhaseFlow.phaseErr (normalPhaseK h (2 * q)) : NNReal) : Real) *
        ((q : Real) / 2) ∧
      IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e ∧
      NormalDiagFence (I := I) (X.obj k) x q e ∧
      ApproximatesLinearOn
        (e.symm : E × E → E × E)
        ((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))
        e.target
        (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊ *
          (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))‖₊⁻¹ -
            PhaseFlow.phaseErr (normalPhaseK h (2 * q)))⁻¹ *
          PhaseFlow.phaseErr (normalPhaseK h (2 * q))) := by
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
  let : RiemannianBundle (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  obtain ⟨Φ, hΦ0, hΦcont, hΦwithin, _hΦat, hΦbox, hΦzero,
      happrox, hΦsmooth⟩ :=
    exists_normal_biflow (I := I) h k x hrMetric hrQuarter q hq
      hqWide hqAccel
  obtain ⟨e, δ, hδ, hsource, hcoe, htarget, hδeq, hinvApprox⟩ :=
    PhaseFlow.exists_quant_inv_bi hq happrox herr
  have heSmooth : ContDiffOn Real ∞ (e : E × E → E × E) e.source := by
    rw [hsource, hcoe]
    exact hΦsmooth
  have heZero : e 0 = 0 := by
    rw [hcoe]
    simp only [Prod.fst_zero, hΦzero]
    rfl
  have htargetE : Metric.closedBall (e 0) δ ⊆ e.target := by
    simpa only [hcoe] using htarget
  have htarget' : Metric.closedBall (0 : E × E) δ ⊆ e.target := by
    simpa only [heZero] using htargetE
  have happroxOpen : ApproximatesLinearOn
      (fun z ↦ (z.1, (Φ z 1).1))
      (PhaseFlow.freeDiagCLE (E := E) : (E × E) →L[Real] (E × E))
      (Metric.ball (0 : E × E) q)
      (PhaseFlow.phaseErr (normalPhaseK h (2 * q))) := by
    simpa only [PhaseFlow.freeDiagCLE_coe] using
      happrox.mono_set Metric.ball_subset_closedBall
  have hinvSmooth : ContDiffOn Real ∞ e.symm e.target :=
    PhaseFlow.inv_smooth_of_approx happroxOpen (Or.inr herr)
      Metric.isOpen_ball hΦsmooth e hsource hcoe
  have hdiag : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) (X.obj k) x (e z) =
        diagExp (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k))
          (normalTangent (I := I) (X.obj k) x z) := by
    intro z hz
    have hzdiag := normal_end_eq_diag (I := I) (X.obj k)
      hcomplete hconn x hrQuarter
      (hΦcont z hz) (hΦwithin z hz) (hΦbox z hz)
    rw [hcoe]
    simpa only [hΦ0 z hz] using hzdiag
  refine ⟨δ, e, hδ, hδeq, ?_, ?_, hinvApprox⟩
  · change e.source = Metric.ball (0 : E × E) q ∧
      e 0 = 0 ∧
      ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
      Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
      ContDiffOn Real ∞ e.symm e.target ∧
      ∀ z ∈ Metric.closedBall (0 : E × E) q,
        normalPair (I := I) (X.obj k) x (e z) =
          diagExp (I := I) (X.obj k).metric
            (normal_enorm (I := I) (X.obj k))
            (normalTangent (I := I) (X.obj k) x z)
    exact ⟨hsource, heZero, heSmooth, htarget', hinvSmooth, hdiag⟩
  · intro z hz
    have hzNorm : ‖z‖ ≤ (q : Real) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hqr : (q : Real) < r := by nlinarith [hqWide]
    have hzFirst : z.1 ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_fst_le z).trans_lt (hzNorm.trans_lt hqr)
    have htime : (1 : Real) ∈ Set.Icc (-1) 1 := by norm_num
    have hzEnd : (Φ z 1).1 ∈ Metric.ball (0 : E) r :=
      (hΦbox z hz 1 htime).1
    have hExpPos := expMapC2Radius_pos (I := I) (X.obj k).metric x
    have hrNormal : Metric.ball (0 : E) r ⊆ normalBall (I := I) (X.obj k) x := by
      intro v hv
      have hvQuarter := hrQuarter hv
      change v ∈ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric x)
      exact Metric.ball_subset_ball (by nlinarith) hvQuarter
    have hzFirst' := hrNormal hzFirst
    have hzEnd' := hrNormal hzEnd
    rw [hcoe]
    exact ⟨hzFirst', hzFirst', hzEnd'⟩

theorem normalDiagAt
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X)
    (k : Nat) (x : (X.obj k).M) {r : Real}
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (hrMetric : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (h.radius k x))
    (hrQuarter :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric x / 4))
    (q : NNReal) (hq : 0 < q)
    (hqWide : 6 * (q : Real) < r)
    (hqAccel : 3 * h.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real))
    (herr : PhaseFlow.phaseErr (normalPhaseK h (2 * q)) <
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹) :
    ∃ (δ : Real) (e : OpenPartialHomeomorph (E × E) (E × E)),
      0 < δ ∧
      δ = ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ -
          PhaseFlow.phaseErr (normalPhaseK h (2 * q)) : NNReal) : Real) *
        ((q : Real) / 2) ∧
      IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e := by
  obtain ⟨δ, e, hδ, hδeq, he, _hfence, _hinvApprox⟩ :=
    exists_normalDiagonal (I := I) h k x hcomplete hconn hrMetric hrQuarter
      q hq hqWide hqAccel herr
  exact ⟨δ, e, hδ, hδeq, he⟩

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/Existence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalChart/Intrinsic.lean ======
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

namespace InjectivityRadiusDecay

def normalChartRatio {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) (r₀ : Real) : Real :=
  min (1 / 2) (r₀ / (2 * hd.mu 0))

def normalChartRadius {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) (r₀ : Real)
    (k : Nat) (x : (X.obj k).M) : Real :=
  hd.normalChartRatio r₀ * hd.mu (hd.dist k x (X.obj k).basepoint)

omit [CompleteSpace E] in
theorem normal_chart_ratio_pos {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {r₀ : Real} (hr₀ : 0 < r₀) :
    0 < hd.normalChartRatio r₀ := by
  rw [normalChartRatio]
  exact lt_min (by norm_num)
    (div_pos hr₀ (mul_pos (by norm_num) (hd.mu_pos 0)))

omit [CompleteSpace E] in
theorem normal_chart_ratio_lt_one {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) (r₀ : Real) :
    hd.normalChartRatio r₀ < 1 :=
  lt_of_le_of_lt (min_le_left _ _) (by norm_num)

omit [CompleteSpace E] in
theorem normal_chart_ratio_mul_mu_zero_le_half
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {r₀ : Real} (hr₀ : r₀ ≤ 1) :
    hd.normalChartRatio r₀ * hd.mu 0 ≤ 1 / 2 := by
  have hmu₀ : 0 < hd.mu 0 := hd.mu_pos 0
  calc
    hd.normalChartRatio r₀ * hd.mu 0
        ≤ (r₀ / (2 * hd.mu 0)) * hd.mu 0 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hmu₀.le
    _ = r₀ / 2 := by field_simp [ne_of_gt hmu₀]
    _ ≤ 1 / 2 := by linarith

omit [CompleteSpace E] in
theorem normal_chart_radius_pos {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {r₀ : Real} (hr₀ : 0 < r₀)
    (k : Nat) (x : (X.obj k).M) :
    0 < hd.normalChartRadius r₀ k x :=
  mul_pos (hd.normal_chart_ratio_pos hr₀)
    (hd.mu_pos (hd.dist k x (X.obj k).basepoint))

omit [CompleteSpace E] in
theorem normal_chart_radius_lt {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) (hreal : hd.RealizesDistance)
    {r₀ : Real} (hr₀ : 0 < r₀) (k : Nat) (x : (X.obj k).M) :
    hd.normalChartRadius r₀ k x < r₀ := by
  have hmu₀ : 0 < hd.mu 0 := hd.mu_pos 0
  have hmu :
      hd.mu (hd.dist k x (X.obj k).basepoint) ≤ hd.mu 0 :=
    hd.mu_antitone (hreal.dist_nonneg k x (X.obj k).basepoint)
  calc
    hd.normalChartRadius r₀ k x
        ≤ hd.normalChartRatio r₀ * hd.mu 0 :=
      mul_le_mul_of_nonneg_left hmu (hd.normal_chart_ratio_pos hr₀).le
    _ ≤ (r₀ / (2 * hd.mu 0)) * hd.mu 0 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hmu₀.le
    _ = r₀ / 2 := by field_simp [ne_of_gt hmu₀]
    _ < r₀ := by linarith

omit [CompleteSpace E] in
theorem normal_chart_radius_lt_decay_scale {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) (r₀ : Real)
    (k : Nat) (x : (X.obj k).M) :
    hd.normalChartRadius r₀ k x <
      hd.mu (hd.dist k x (X.obj k).basepoint) := by
  rw [normalChartRadius]
  simpa only [one_mul] using
    mul_lt_mul_of_pos_right (hd.normal_chart_ratio_lt_one r₀)
      (hd.mu_pos (hd.dist k x (X.obj k).basepoint))

end InjectivityRadiusDecay

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
structure IntrinsicBallChartData
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hd : InjectivityRadiusDecay (I := I) X)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k : Nat,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) where
  ratio : Real
  ratio_pos : 0 < ratio
  ratio_mu0_le : ratio * hd.mu 0 ≤ 1 / 2
  chart : ∀ (k : Nat) (x : (X.obj k).M),
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M :=
      IsManifold.of_le (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M => TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M => TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) (hcomplete.complete k)
    letI : ConnectedSpace (X.obj k).M := hconn k
    let hEnorm : ∀ (y : (X.obj k).M) (w : TangentSpace I y),
        ‖w‖ₑ =
          ENNReal.ofReal (Real.sqrt ((X.obj k).metric.inner y w w)) := by
      intro y w
      with_unfolding_all
        exact tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) (X.obj k).metric y w
    IntrinsicBallChart (I := I) (X.obj k).metric hEnorm x
      (ratio * hd.mu (hd.dist k x (X.obj k).basepoint))
  intrinsic_equiv : ∀ (k : Nat) (x : (X.obj k).M),
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M :=
      IsManifold.of_le (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M => TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M => TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) (hcomplete.complete k)
    letI : ConnectedSpace (X.obj k).M := hconn k
    let hEnorm : ∀ (y : (X.obj k).M) (w : TangentSpace I y),
        ‖w‖ₑ =
          ENNReal.ofReal (Real.sqrt ((X.obj k).metric.inner y w w)) := by
      intro y w
      with_unfolding_all
        exact tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) (X.obj k).metric y w
    ∀ z ∈ Metric.ball (0 : E)
        (ratio * hd.mu (hd.dist k x (X.obj k).basepoint)), ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤
          intrinsicFrameMetric (I := I) (X.obj k).metric hEnorm x z v v ∧
        intrinsicFrameMetric (I := I) (X.obj k).metric hEnorm x z v v ≤
          2 * ‖v‖ ^ 2

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
noncomputable def IntrinsicBallChartData.normalChart
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hcomplete : SeqMetricComplete (I := I) X}
    {hconn : ∀ k : Nat,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M}
    (d : IntrinsicBallChartData (I := I) X hd hcomplete hconn)
    (k : Nat) (x : (X.obj k).M) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M :=
      IsManifold.of_le (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M => TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M => TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) (hcomplete.complete k)
    letI : ConnectedSpace (X.obj k).M := hconn k
    NormalBallChart (I := I) x := by
  letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
  letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
  letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  letI : IsManifold I 1 (X.obj k).M :=
    IsManifold.of_le (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  letI : T2Space (X.obj k).M := (X.obj k).t2
  letI : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  letI : T3Space (X.obj k).M := inferInstance
  letI : RiemannianBundle
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  letI : (y : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  letI : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  letI : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  letI : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) (hcomplete.complete k)
  letI : ConnectedSpace (X.obj k).M := hconn k
  let hEnorm : ∀ (y : (X.obj k).M) (w : TangentSpace I y),
      ‖w‖ₑ =
        ENNReal.ofReal (Real.sqrt ((X.obj k).metric.inner y w w)) := by
    intro y w
    with_unfolding_all
      exact tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := I) (X.obj k).metric y w
  exact IntrinsicBallChart.toNormalBallChart
    (I := I) (X.obj k).metric hEnorm x (d.chart k x)
    (mul_pos d.ratio_pos
      (hd.mu_pos (hd.dist k x (X.obj k).basepoint)))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
@[simp] theorem IntrinsicBallChartData.normal_chart_radius
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hcomplete : SeqMetricComplete (I := I) X}
    {hconn : ∀ k : Nat,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M}
    (d : IntrinsicBallChartData (I := I) X hd hcomplete hconn)
    (k : Nat) (x : (X.obj k).M) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M :=
      IsManifold.of_le (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M => TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M => TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) (hcomplete.complete k)
    letI : ConnectedSpace (X.obj k).M := hconn k
    (d.normalChart k x).radius =
      d.ratio * hd.mu (hd.dist k x (X.obj k).basepoint) := by
  rfl

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalChart/Intrinsic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalChart/Defs.lean ======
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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
structure NormalChartData
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hd : InjectivityRadiusDecay (I := I) X) where
  ratio : Real
  ratio_pos : 0 < ratio
  ratio_mu0_le : ratio * hd.mu 0 ≤ 1 / 2
  chart : ∀ (k : Nat) (x : (X.obj k).M),
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    NormalBallChart (I := I) x
  radius_eq : ∀ (k : Nat) (x : (X.obj k).M),
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    (chart k x).radius =
      ratio * hd.mu (hd.dist k x (X.obj k).basepoint)
  hom_eq : ∀ (k : Nat) (x : (X.obj k).M)
      (hcomplete : MetricComplete (I := I) (X.obj k)),
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M => TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M => TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    let hEnorm : ∀ (y : (X.obj k).M) (w : TangentSpace I y),
        ‖w‖ₑ =
          ENNReal.ofReal (Real.sqrt ((X.obj k).metric.inner y w w)) := by
      intro y w
      with_unfolding_all
        exact tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) (X.obj k).metric y w
    EqOn (chart k x).hom
      (intrinsicFramedExp (I := I) (X.obj k).metric hEnorm x)
      (Metric.ball (0 : E) (chart k x).radius)

namespace NormalChartData

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem radius_le_global
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : NormalChartData (I := I) X hd) (hreal : hd.RealizesDistance)
    (k : Nat) (x : (X.obj k).M) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    (d.chart k x).radius ≤ d.ratio * hd.mu 0 := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  rw [d.radius_eq k x]
  exact mul_le_mul_of_nonneg_left
    (hd.mu_antitone (hreal.dist_nonneg k x (X.obj k).basepoint))
    d.ratio_pos.le

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem metric_eq_intrinsic_frame_metric
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : NormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (x : (X.obj k).M) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M => TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M => TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    let hEnorm : ∀ (y : (X.obj k).M) (w : TangentSpace I y),
        ‖w‖ₑ =
          ENNReal.ofReal (Real.sqrt ((X.obj k).metric.inner y w w)) := by
      intro y w
      with_unfolding_all
        exact tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) (X.obj k).metric y w
    EqOn ((d.chart k x).metric (X.obj k).metric)
      (intrinsicFrameMetric (I := I) (X.obj k).metric hEnorm x)
      (Metric.ball (0 : E) (d.chart k x).radius) := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let hEnorm : ∀ (y : (X.obj k).M) (w : TangentSpace I y),
      ‖w‖ₑ =
        ENNReal.ofReal (Real.sqrt ((X.obj k).metric.inner y w w)) := by
    intro y w
    with_unfolding_all
      exact tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := I) (X.obj k).metric y w
  change EqOn ((d.chart k x).metric (X.obj k).metric)
    (intrinsicFrameMetric (I := I) (X.obj k).metric hEnorm x)
    (Metric.ball (0 : E) (d.chart k x).radius)
  intro z hz
  have hev : Filter.EventuallyEq (nhds z)
      (d.chart k x).hom
      (intrinsicFramedExp (I := I) (X.obj k).metric hEnorm x) :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz)
      fun q hq => d.hom_eq k x hcomplete hq
  have hD : mfderiv (modelWithCornersSelf Real E) I
      (d.chart k x).hom z =
      mfderiv (modelWithCornersSelf Real E) I
        (intrinsicFramedExp (I := I) (X.obj k).metric hEnorm x) z :=
    Filter.EventuallyEq.mfderiv_eq
      (I := modelWithCornersSelf Real E) (I' := I) hev
  ext v w
  rw [NormalBallChart.metric_apply, intrinsicFrameMetric_apply,
    d.hom_eq k x hcomplete hz, hD]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem mem_image_and_norm_inv_eq_riemannian_distance
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : NormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x y : (X.obj k).M) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj k).M => TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : (z : (X.obj k).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M => TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M :=
      (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    Manifold.riemannianEDist I x y <
        ENNReal.ofReal (d.chart k x).radius →
      y ∈ (d.chart k x).hom '' Metric.ball (0 : E) (d.chart k x).radius ∧
        ‖(d.chart k x).inv y‖ =
          (Manifold.riemannianEDist I x y).toReal := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj k).M => TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : (z : (X.obj k).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M => TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M :=
    (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  let : ConnectedSpace (X.obj k).M := hconn
  let hEnorm : ∀ (z : (X.obj k).M) (w : TangentSpace I z),
      ‖w‖ₑ =
        ENNReal.ofReal (Real.sqrt ((X.obj k).metric.inner z w w)) := by
    intro z w
    with_unfolding_all
      exact tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := I) (X.obj k).metric z w
  intro hy
  obtain ⟨v, hvExp, hvLen⟩ :=
    hopf_rinow_expMapIntrinsic_surjective_minimizing
      (I := I) (X.obj k).metric hEnorm x y
  let z : E := (normalFrame (I := I) (X.obj k).metric x).symm v
  have hzFrame : normalFrame (I := I) (X.obj k).metric x z = v := by
    exact (normalFrame (I := I) (X.obj k).metric x).apply_symm_apply v
  have hzNorm :
      ‖z‖ = Real.sqrt ((X.obj k).metric.inner x v v) := by
    have h := normalFrame_sqrt (I := I) (X.obj k).metric x z
    rw [hzFrame] at h
    exact h.symm
  have hyFin : Manifold.riemannianEDist I x y ≠ (⊤ : ENNReal) :=
    ne_of_lt (hy.trans ENNReal.ofReal_lt_top)
  have hyReal :
      (Manifold.riemannianEDist I x y).toReal < (d.chart k x).radius :=
    (ENNReal.lt_ofReal_iff_toReal_lt hyFin).mp hy
  have hzBall : z ∈ Metric.ball (0 : E) (d.chart k x).radius := by
    rw [Metric.mem_ball, dist_zero_right, hzNorm, hvLen]
    exact hyReal
  have hmap : (d.chart k x).hom z = y := by
    calc
      (d.chart k x).hom z =
          intrinsicFramedExp (I := I) (X.obj k).metric hEnorm x z :=
        d.hom_eq k x hcomplete hzBall
      _ = expMapIntrinsic (I := I) (X.obj k).metric hEnorm x
          (normalFrame (I := I) (X.obj k).metric x z) := by
        rw [intrinsicFrame_apply]
      _ = expMapIntrinsic (I := I) (X.obj k).metric hEnorm x v := by
        rw [hzFrame]
      _ = y := hvExp
  refine ⟨⟨z, hzBall, hmap⟩, ?_⟩
  change ‖(d.chart k x).hom.symm y‖ =
    (Manifold.riemannianEDist I x y).toReal
  have hinv : (d.chart k x).hom.symm y = z := by
    rw [← hmap]
    exact (d.chart k x).hom.left_inv
      ((d.chart k x).ball_subset hzBall)
  rw [hinv, hzNorm, hvLen]

end NormalChartData


structure BoundedGeometryNormalChartData
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hd : InjectivityRadiusDecay (I := I) X)
    extends NormalChartData (I := I) X hd where
  metricC : Nat → Real
  metricC_nonneg : ∀ p : Nat, 0 ≤ metricC p
  metric_equiv : ∀ (k : Nat) (x : (X.obj k).M),
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    (chart k x).MetricEquivOn (X.obj k).metric
      (Metric.ball (0 : E) (chart k x).radius)
  metric_deriv : ∀ (k p : Nat) (x : (X.obj k).M),
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    (chart k x).MetricDerivBound (X.obj k).metric
      (Metric.ball (0 : E) (chart k x).radius) p (metricC p)

namespace BoundedGeometryNormalChartData

def subseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (f : Nat → Nat) :
    BoundedGeometryNormalChartData (I := I) (X.subseq f) (hd.subseq f) where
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
    intro k p x
    with_unfolding_all
      exact d.metric_deriv (f k) p x

def chartMetric
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat) (x : (X.obj k).M) :
    E → E →L[Real] E →L[Real] Real :=
  letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
  letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
  letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  letI : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  (d.chart k x).metric (X.obj k).metric

def metricBounds
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat) (x : (X.obj k).M) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    (d.chart k x).MetricBounds (X.obj k).metric := by
  letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
  letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
  letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  letI : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  exact
    { C := d.metricC
      C_nonneg := d.metricC_nonneg
      radius := (d.chart k x).radius
      radius_pos := (d.chart k x).radius_pos
      equiv := d.metric_equiv k x
      deriv := fun p => d.metric_deriv k p x }

def chartMap
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat)
    (x : (X.obj k).M) : E → (X.obj k).M :=
  letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
  letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
  letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  letI : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  (d.chart k x).hom

def chartTransition
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat)
    (x y : (X.obj k).M) : E → E :=
  letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
  letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
  letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  letI : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  (d.chart k x).transition (d.chart k y)

def chartOverlapOn
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat)
    (x y : (X.obj k).M) (U : Set E) : Prop :=
  letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
  letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
  letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  letI : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  (d.chart k x).OverlapOn (d.chart k y) U

end BoundedGeometryNormalChartData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalChart/Defs.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalCoordinates/Phase.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Set
open scoped Manifold ContDiff ENNReal NNReal Topology Bundle

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]

namespace BoundedGeometryNormalChartData

def phaseRadius
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (R : Real) : Real :=
  d.ratio * hd.mu R / 4


theorem phaseRadius_pos
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (R : Real) :
    0 < d.phaseRadius R := by
  exact div_pos (mul_pos d.ratio_pos (hd.mu_pos R)) (by norm_num)


theorem phaseRadius_metric
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) {k : Nat} {x : (X.obj k).M}
    {R : Real} (hx : hd.dist k x (X.obj k).basepoint ≤ R) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    Metric.ball (0 : E) (d.phaseRadius R) ⊆
      Metric.ball (0 : E) (d.metricBounds k x).radius := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  apply Metric.ball_subset_ball
  change d.phaseRadius R ≤ (d.chart k x).radius
  rw [d.radius_eq]
  exact (div_le_self (mul_nonneg d.ratio_pos.le (hd.mu_nonneg R))
    (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (hd.mu_antitone hx) d.ratio_pos.le)


theorem phaseRadius_chart
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) {k : Nat} {x : (X.obj k).M}
    {R : Real} (hx : hd.dist k x (X.obj k).basepoint ≤ R) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    Metric.ball (0 : E) (d.phaseRadius R) ⊆
      Metric.ball (0 : E) ((d.chart k x).radius / 4) := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  apply Metric.ball_subset_ball
  rw [d.radius_eq]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hd.mu_antitone hx) d.ratio_pos.le)
    (by norm_num)

def phaseK
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (R : NNReal) : NNReal where
  val := (6 * (d.metricC 1) ^ 2 + 3 * d.metricC 2) * (R : Real) ^ 2 +
    6 * d.metricC 1 * (R : Real)
  property := by
    have hA : 0 ≤ 6 * (d.metricC 1) ^ 2 + 3 * d.metricC 2 :=
      add_nonneg
        (mul_nonneg (by norm_num) (sq_nonneg (d.metricC 1)))
        (mul_nonneg (by norm_num) (d.metricC_nonneg 2))
    exact add_nonneg
      (mul_nonneg hA (sq_nonneg (R : Real)))
      (mul_nonneg (mul_nonneg (by norm_num) (d.metricC_nonneg 1))
        R.coe_nonneg)


theorem chartPhaseK_eq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (k : Nat) (x : (X.obj k).M)
    (R : NNReal) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    chartPhaseK (X.obj k).metric (d.metricBounds k x) R = d.phaseK R := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  apply NNReal.eq
  rfl


theorem phaseErr_lt_ev
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    {eps : NNReal} (heps : 0 < eps) :
    ∀ᶠ R in nhds 0, PhaseFlow.phaseErr (d.phaseK R) < eps := by
  let Y := X.obj 0
  let x₀ := Y.basepoint
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let b₀ := d.metricBounds 0 x₀
  with_unfolding_all
    exact chartPhaseErr_lt_ev (I := I) Y.metric b₀ heps


theorem exists_phase_scale
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) :
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    let T : NNReal := N⁻¹
    ∃ aq aδ : Real,
      0 < aq ∧ 0 < aδ ∧
      ∀ R, 0 ≤ R →
        ∃ q : NNReal,
          (q : Real) = aq * hd.mu R ∧
          6 * (q : Real) < d.phaseRadius R ∧
          3 * d.metricC 1 * (2 * (q : Real)) ^ 2 ≤
            (2 / 3 : Real) * (q : Real) ∧
          PhaseFlow.phaseErr (d.phaseK (2 * q)) < T ∧
          N * (T - PhaseFlow.phaseErr (d.phaseK (2 * q)))⁻¹ *
              PhaseFlow.phaseErr (d.phaseK (2 * q)) < 1 / 24 ∧
          aδ * hd.mu R ≤
            ((T - PhaseFlow.phaseErr (d.phaseK (2 * q)) : NNReal) : Real) *
              ((q : Real) / 2) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E)))
  let N : NNReal :=
    ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊
  let T : NNReal := N⁻¹
  have hT : 0 < T := PhaseFlow.freeDiagInv_pos (E := E)
  have hTReal : (0 : Real) < T := by exact_mod_cast hT
  let epsInv : NNReal := T / (48 * (N + 1))
  have hepsInv : 0 < epsInv := by
    dsimp only [epsInv]
    exact div_pos hT (mul_pos (by norm_num) (by positivity))
  have htwo : Filter.Tendsto (fun q : NNReal ↦ 2 * q) (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun q : NNReal ↦ 2 * q) :=
      continuous_const.mul continuous_id
    have hAt : Filter.Tendsto (fun q : NNReal ↦ 2 * q) (nhds (0 : NNReal))
        (nhds ((fun q : NNReal ↦ 2 * q) 0)) := hcont.continuousAt
    simpa using hAt
  have herrEv : ∀ᶠ q : NNReal in nhds 0,
      PhaseFlow.phaseErr (d.phaseK (2 * q)) < epsInv :=
    htwo (d.phaseErr_lt_ev hepsInv)
  obtain ⟨eps, heps, herr⟩ := Metric.eventually_nhds_iff_ball.mp herrEv
  let C : Real := d.metricC 1
  have hC : 0 ≤ C := d.metricC_nonneg 1
  have hμ0 : 0 < hd.mu 0 := hd.mu_pos 0
  let accelBound : Real := 1 / (36 * (C + 1))
  have hden : 0 < 36 * (C + 1) := mul_pos (by norm_num) (by linarith)
  have haccel : 0 < accelBound := one_div_pos.mpr hden
  let aq : Real := min (d.ratio / 48)
    (min (eps / (2 * hd.mu 0)) (accelBound / hd.mu 0))
  have haq : 0 < aq := by
    dsimp only [aq]
    exact lt_min (div_pos d.ratio_pos (by norm_num))
      (lt_min (div_pos heps (mul_pos (by norm_num) hμ0))
        (div_pos haccel hμ0))
  let aδ : Real := (T : Real) * aq / 4
  have haδ : 0 < aδ := by
    dsimp only [aδ]
    exact div_pos (mul_pos hTReal haq) (by norm_num)
  refine ⟨aq, aδ, haq, haδ, ?_⟩
  intro R hR
  have hμR : 0 < hd.mu R := hd.mu_pos R
  have hμle : hd.mu R ≤ hd.mu 0 := hd.mu_antitone hR
  let qReal : Real := aq * hd.mu R
  have hqReal : 0 < qReal := mul_pos haq hμR
  let q : NNReal := ⟨qReal, hqReal.le⟩
  have haqRatio : aq ≤ d.ratio / 48 := min_le_left _ _
  have haqEps : aq ≤ eps / (2 * hd.mu 0) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have haqAccel : aq ≤ accelBound / hd.mu 0 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hqEps : qReal ≤ eps / 2 := by
    calc
      qReal = aq * hd.mu R := rfl
      _ ≤ aq * hd.mu 0 := mul_le_mul_of_nonneg_left hμle haq.le
      _ ≤ (eps / (2 * hd.mu 0)) * hd.mu 0 :=
        mul_le_mul_of_nonneg_right haqEps hμ0.le
      _ = eps / 2 := by field_simp [ne_of_gt hμ0]
  have hqAccel : qReal ≤ accelBound := by
    calc
      qReal = aq * hd.mu R := rfl
      _ ≤ aq * hd.mu 0 := mul_le_mul_of_nonneg_left hμle haq.le
      _ ≤ (accelBound / hd.mu 0) * hd.mu 0 :=
        mul_le_mul_of_nonneg_right haqAccel hμ0.le
      _ = accelBound := by field_simp [ne_of_gt hμ0]
  have hqBall : q ∈ Metric.ball (0 : NNReal) eps := by
    rw [Metric.mem_ball, NNReal.dist_eq]
    change |qReal - 0| < eps
    rw [sub_zero, abs_of_pos hqReal]
    exact hqEps.trans_lt (half_lt_self heps)
  have herrQ : PhaseFlow.phaseErr (d.phaseK (2 * q)) < epsInv :=
    herr q hqBall
  have hN1 : (1 : NNReal) ≤ N + 1 := le_add_of_nonneg_left N.2
  have hden_ge : (2 : NNReal) ≤ 48 * (N + 1) := by
    calc
      (2 : NNReal) = 2 * 1 := by norm_num
      _ ≤ 2 * (N + 1) := mul_le_mul_of_nonneg_left hN1 (by norm_num)
      _ ≤ 48 * (N + 1) :=
        mul_le_mul_of_nonneg_right (by norm_num) (N + 1).2
  have heps_le : epsInv ≤ T / 2 := by
    dsimp only [epsInv]
    exact div_le_div_of_nonneg_left T.2 (by norm_num) hden_ge
  have herrHalf : PhaseFlow.phaseErr (d.phaseK (2 * q)) < T / 2 :=
    herrQ.trans_le heps_le
  have hqRadius : 6 * (q : Real) < d.phaseRadius R := by
    have haRatio : 6 * aq < d.ratio / 4 := by
      nlinarith [d.ratio_pos]
    calc
      6 * (q : Real) = (6 * aq) * hd.mu R := by
        change 6 * qReal = _
        dsimp only [qReal]
        ring
      _ < (d.ratio / 4) * hd.mu R :=
        mul_lt_mul_of_pos_right haRatio hμR
      _ = d.phaseRadius R := by
        dsimp only [phaseRadius]
        ring
  have hqProd : qReal * (36 * (C + 1)) ≤ 1 := by
    calc
      qReal * (36 * (C + 1)) ≤ accelBound * (36 * (C + 1)) :=
        mul_le_mul_of_nonneg_right hqAccel hden.le
      _ = 1 := by
        dsimp only [accelBound]
        field_simp [ne_of_gt hden]
  have hlinear : 18 * C * qReal ≤ 1 := by
    nlinarith [mul_nonneg hC hqReal.le]
  have hmul : 0 ≤ qReal * (1 - 18 * C * qReal) :=
    mul_nonneg hqReal.le (sub_nonneg.mpr hlinear)
  have hqAcc : 3 * d.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real) := by
    change 3 * C * (2 * qReal) ^ 2 ≤ (2 / 3 : Real) * qReal
    nlinarith
  have herrOut : PhaseFlow.phaseErr (d.phaseK (2 * q)) < T := by
    calc
      PhaseFlow.phaseErr (d.phaseK (2 * q)) < T / 2 := herrHalf
      _ < T := by exact_mod_cast (half_lt_self hTReal)
  have hinvErr :
      N * (T - PhaseFlow.phaseErr (d.phaseK (2 * q)))⁻¹ *
          PhaseFlow.phaseErr (d.phaseK (2 * q)) < 1 / 24 := by
    let c : NNReal := PhaseFlow.phaseErr (d.phaseK (2 * q))
    have hdenInv : 0 < 48 * (N + 1) :=
      mul_pos (by norm_num) (by positivity)
    have hsmall : c * (48 * (N + 1)) < T := by
      apply (lt_div_iff₀ hdenInv).mp
      simpa only [c, epsInv] using herrQ
    have hfac : 24 * N + 1 ≤ 48 * (N + 1) := by
      nlinarith [N.2]
    have hcFac : c * (24 * N + 1) < T :=
      (mul_le_mul_of_nonneg_left hfac c.2).trans_lt hsmall
    have honeFac : (1 : NNReal) ≤ 24 * N + 1 :=
      le_add_of_nonneg_left (mul_nonneg (by norm_num) N.2)
    have hct : c < T := by
      calc
        c = c * 1 := by rw [mul_one]
        _ ≤ c * (24 * N + 1) :=
          mul_le_mul_of_nonneg_left honeFac c.2
        _ < T := hcFac
    have hdiff : 0 < T - c := tsub_pos_iff_lt.mpr hct
    have hnum : 24 * (N * c) < T - c := by
      rw [lt_tsub_iff_right]
      calc
        24 * (N * c) + c = c * (24 * N + 1) := by ring
        _ < T := hcFac
    rw [show N * (T - c)⁻¹ * c = (N * c) / (T - c) by
      rw [div_eq_mul_inv]
      ring]
    rw [div_lt_iff₀ hdiff]
    rw [show (1 / 24 : NNReal) * (T - c) = (T - c) / 24 by ring]
    exact (lt_div_iff₀ (by norm_num : (0 : NNReal) < 24)).2 <| by
      simpa only [mul_comm] using hnum
  have herrReal :
      (PhaseFlow.phaseErr (d.phaseK (2 * q)) : Real) < (T : Real) / 2 := by
    exact_mod_cast herrHalf
  have hmargin : (T : Real) / 2 ≤
      ((T - PhaseFlow.phaseErr (d.phaseK (2 * q)) : NNReal) : Real) := by
    rw [NNReal.coe_sub herrOut.le]
    linarith
  have hδlower : aδ * hd.mu R ≤
      ((T - PhaseFlow.phaseErr (d.phaseK (2 * q)) : NNReal) : Real) *
        ((q : Real) / 2) := by
    calc
      aδ * hd.mu R = ((T : Real) / 2) * (qReal / 2) := by
        dsimp only [aδ, qReal]
        ring
      _ ≤ ((T - PhaseFlow.phaseErr (d.phaseK (2 * q)) : NNReal) : Real) *
          (qReal / 2) :=
        mul_le_mul_of_nonneg_right hmargin (div_nonneg hqReal.le (by norm_num))
      _ = ((T - PhaseFlow.phaseErr (d.phaseK (2 * q)) : NNReal) : Real) *
          ((q : Real) / 2) := rfl
  exact ⟨q, rfl, hqRadius, hqAcc, herrOut, hinvErr, hδlower⟩

theorem exists_min_scale
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    let T : NNReal := N⁻¹
    ∃ aq aδ aMin : Real,
      0 < aq ∧ 0 < aδ ∧ 0 < aMin ∧
      ∀ R, 0 ≤ R →
        ∃ (q : NNReal) (δ : Real),
          0 < q ∧ 0 < δ ∧
          (q : Real) = aq * hd.mu R ∧
          aδ * hd.mu R ≤ δ ∧
          6 * (q : Real) < d.phaseRadius R ∧
          3 * d.metricC 1 * (2 * (q : Real)) ^ 2 ≤
            (2 / 3 : Real) * (q : Real) ∧
          PhaseFlow.phaseErr (d.phaseK (2 * q)) < T ∧
          N * (T - PhaseFlow.phaseErr (d.phaseK (2 * q)))⁻¹ *
              PhaseFlow.phaseErr (d.phaseK (2 * q)) < 1 / 24 ∧
          2 * (aMin * hd.mu R) < (q : Real) ∧
          ∀ k (x : (X.obj k).M),
            hd.dist k x (X.obj k).basepoint ≤ R →
            letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
            letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
            letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
            letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
            letI : T2Space (X.obj k).M := (X.obj k).t2
            letI : T2Space (TangentBundle I (X.obj k).M) :=
              (X.obj k).t2TangentBundle
            ∃ e : OpenPartialHomeomorph (E × E) (E × E),
              IsNormalDiag (I := I) (X.obj k) (hcomplete.complete k)
                  (hconn k) x q δ e (c := d.chart k x) ∧
                NormalDiagFence (I := I) (X.obj k) x q e
                  (c := d.chart k x) ∧
                ApproximatesLinearOn
                  (e.symm : E × E → E × E)
                  ((PhaseFlow.freeDiagCLE (E := E)).symm :
                    (E × E) →L[Real] (E × E))
                  e.target
                  (N * (T - PhaseFlow.phaseErr (d.phaseK (2 * q)))⁻¹ *
                    PhaseFlow.phaseErr (d.phaseK (2 * q))) ∧
                aMin * hd.mu R ≤ (d.chart k x).radius := by
  let N : NNReal :=
    ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊
  let T : NNReal := N⁻¹
  obtain ⟨aq, aδ, haq, haδ, hscale⟩ := d.exists_phase_scale
  let aMin : Real := min (aq / 4) d.ratio
  have haMin : 0 < aMin := by
    dsimp only [aMin]
    exact lt_min (div_pos haq (by norm_num)) d.ratio_pos
  have haMinq : aMin ≤ aq / 4 := by
    dsimp only [aMin]
    exact min_le_left _ _
  have haMinRatio : aMin ≤ d.ratio := by
    dsimp only [aMin]
    exact min_le_right _ _
  refine ⟨aq, aδ, aMin, haq, haδ, haMin, ?_⟩
  intro R hR
  obtain ⟨q, hqeq, hqWide, hqAcc, herr, hinvErr, hδlower⟩ :=
    hscale R hR
  have hqReal : (0 : Real) < q := by
    rw [hqeq]
    exact mul_pos haq (hd.mu_pos R)
  have hq : 0 < q := by exact_mod_cast hqReal
  let δ : Real :=
    ((T - PhaseFlow.phaseErr (d.phaseK (2 * q)) : NNReal) : Real) *
      ((q : Real) / 2)
  have hδ : 0 < δ :=
    (mul_pos haδ (hd.mu_pos R)).trans_le (by
      simpa only [δ] using hδlower)
  have hMinq : 2 * (aMin * hd.mu R) < (q : Real) := by
    calc
      2 * (aMin * hd.mu R) ≤ 2 * ((aq / 4) * hd.mu R) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right haMinq (hd.mu_nonneg R)) (by norm_num)
      _ = (q : Real) / 2 := by rw [hqeq]; ring
      _ < (q : Real) := half_lt_self hqReal
  refine ⟨q, δ, hq, hδ, hqeq, ?_, hqWide, hqAcc, herr, hinvErr,
    hMinq, ?_⟩
  · simpa only [δ] using hδlower
  intro k x hx
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let c := d.chart k x
  let b := d.metricBounds k x
  have hrMetric : Metric.ball (0 : E) (d.phaseRadius R) ⊆
      Metric.ball (0 : E) b.radius := by
    simpa only [b] using d.phaseRadius_metric hx
  have hrQuarter : Metric.ball (0 : E) (d.phaseRadius R) ⊆
      Metric.ball (0 : E) (c.radius / 4) := by
    simpa only [c] using d.phaseRadius_chart hx
  have hqAcc' :
      3 * b.C 1 * (2 * (q : Real)) ^ 2 ≤
        (2 / 3 : Real) * (q : Real) := by
    simpa only [b, metricBounds] using hqAcc
  have herr' : PhaseFlow.phaseErr
      (chartPhaseK (X.obj k).metric b (2 * q)) <
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ := by
    simpa only [b, d.chartPhaseK_eq] using herr
  obtain ⟨δ', e, _hδ', hδ'eq, hdiag, hfence, hinvApprox⟩ :=
    exists_chart_diag_of (I := I) (X.obj k) (hcomplete.complete k)
      (hconn k) x c b hrMetric hrQuarter q hq hqWide hqAcc' herr'
  have hδ'eq' : δ' = δ := by
    simpa only [δ, b, d.chartPhaseK_eq] using hδ'eq
  subst δ'
  have hμ : hd.mu R ≤ hd.mu (hd.dist k x (X.obj k).basepoint) :=
    hd.mu_antitone hx
  have hradius : aMin * hd.mu R ≤ (d.chart k x).radius := by
    calc
      aMin * hd.mu R ≤ d.ratio * hd.mu R :=
        mul_le_mul_of_nonneg_right haMinRatio (hd.mu_nonneg R)
      _ ≤ d.ratio * hd.mu (hd.dist k x (X.obj k).basepoint) :=
        mul_le_mul_of_nonneg_left hμ d.ratio_pos.le
      _ = (d.chart k x).radius := by rw [d.radius_eq]
  refine ⟨e, hdiag, hfence, ?_, hradius⟩
  simpa only [b, d.chartPhaseK_eq] using hinvApprox

theorem exists_diag_inv
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (R : Real) :
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    let T : NNReal := N⁻¹
    ∃ (q : NNReal) (δ : Real),
      0 < q ∧
      4 * (q : Real) < d.phaseRadius R ∧
      0 < δ ∧
      δ = ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ -
          PhaseFlow.phaseErr (d.phaseK (2 * q)) : NNReal) : Real) *
        ((q : Real) / 2) ∧
      N * (T - PhaseFlow.phaseErr (d.phaseK (2 * q)))⁻¹ *
          PhaseFlow.phaseErr (d.phaseK (2 * q)) < 1 / 24 ∧
      ∀ k (x : (X.obj k).M),
        hd.dist k x (X.obj k).basepoint ≤ R →
        letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
        letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
        letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
        letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
        letI : T2Space (X.obj k).M := (X.obj k).t2
        letI : T2Space (TangentBundle I (X.obj k).M) :=
          (X.obj k).t2TangentBundle
        ∃ e : OpenPartialHomeomorph (E × E) (E × E),
          IsNormalDiag (I := I) (X.obj k) (hcomplete.complete k) (hconn k)
              x q δ e (c := d.chart k x) ∧
            NormalDiagFence (I := I) (X.obj k) x q e
              (c := d.chart k x) ∧
            ApproximatesLinearOn
              (e.symm : E × E → E × E)
              ((PhaseFlow.freeDiagCLE (E := E)).symm :
                (E × E) →L[Real] (E × E))
              e.target
              (N * (T - PhaseFlow.phaseErr (d.phaseK (2 * q)))⁻¹ *
                PhaseFlow.phaseErr (d.phaseK (2 * q))) := by
  let N : NNReal :=
    ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊
  let T : NNReal := N⁻¹
  let Y := X.obj 0
  let x₀ := Y.basepoint
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let b₀ := d.metricBounds 0 x₀
  obtain ⟨q, hq, hqWide, hqAccel₀, herr₀, hinvErr⟩ :=
    exists_chart_biq_inv (I := I) Y.metric b₀ (d.phaseRadius_pos R)
  have hqAccel :
      3 * d.metricC 1 * (2 * (q : Real)) ^ 2 ≤
        (2 / 3 : Real) * (q : Real) := by
    simpa only [b₀, metricBounds] using hqAccel₀
  have herr : PhaseFlow.phaseErr (d.phaseK (2 * q)) <
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ := by
    with_unfolding_all
      exact herr₀
  let δ : Real := ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊⁻¹ -
        PhaseFlow.phaseErr (d.phaseK (2 * q)) : NNReal) : Real) *
    ((q : Real) / 2)
  have hmargin : 0 <
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ -
          PhaseFlow.phaseErr (d.phaseK (2 * q)) :=
    tsub_pos_iff_lt.mpr herr
  have hqReal : (0 : Real) < q := by exact_mod_cast hq
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact mul_pos (by exact_mod_cast hmargin)
      (div_pos hqReal (by norm_num))
  refine ⟨q, δ, hq, by nlinarith [hqWide], hδ, rfl, ?_, ?_⟩
  · with_unfolding_all
      exact hinvErr
  intro k x hx
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let c := d.chart k x
  let b := d.metricBounds k x
  have hrMetric : Metric.ball (0 : E) (d.phaseRadius R) ⊆
      Metric.ball (0 : E) b.radius := by
    simpa only [b] using d.phaseRadius_metric hx
  have hrQuarter : Metric.ball (0 : E) (d.phaseRadius R) ⊆
      Metric.ball (0 : E) (c.radius / 4) := by
    simpa only [c] using d.phaseRadius_chart hx
  have hqAccel' :
      3 * b.C 1 * (2 * (q : Real)) ^ 2 ≤
        (2 / 3 : Real) * (q : Real) := by
    simpa only [b, metricBounds] using hqAccel
  have herr' : PhaseFlow.phaseErr
      (chartPhaseK (X.obj k).metric b (2 * q)) <
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ := by
    simpa only [b, d.chartPhaseK_eq] using herr
  obtain ⟨δ', e, hδ', hδ'eq, hdiag, hfence, hinvApprox⟩ :=
    exists_chart_diag_of (I := I) (X.obj k) (hcomplete.complete k)
      (hconn k) x c b hrMetric hrQuarter q hq hqWide hqAccel' herr'
  have hδ'eq' : δ' = δ := by
    simpa only [δ, b, d.chartPhaseK_eq] using hδ'eq
  refine ⟨e, ?_, hfence, ?_⟩
  · simpa only [hδ'eq'] using hdiag
  · simpa only [b, d.chartPhaseK_eq] using hinvApprox

theorem exists_uniform_diag
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (R : Real) :
    ∃ (q : NNReal) (δ : Real),
      0 < q ∧
      4 * (q : Real) < d.phaseRadius R ∧
      0 < δ ∧
      δ = ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ -
          PhaseFlow.phaseErr (d.phaseK (2 * q)) : NNReal) : Real) *
        ((q : Real) / 2) ∧
      ∀ k (x : (X.obj k).M),
        hd.dist k x (X.obj k).basepoint ≤ R →
        letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
        letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
        letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
        letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
        letI : T2Space (X.obj k).M := (X.obj k).t2
        letI : T2Space (TangentBundle I (X.obj k).M) :=
          (X.obj k).t2TangentBundle
        ∃ e : OpenPartialHomeomorph (E × E) (E × E),
          IsNormalDiag (I := I) (X.obj k) (hcomplete.complete k) (hconn k)
              x q δ e (c := d.chart k x) ∧
            NormalDiagFence (I := I) (X.obj k) x q e
              (c := d.chart k x) := by
  obtain ⟨q, δ, hq, hqRadius, hδ, hδeq, _hinvErr, hall⟩ :=
    d.exists_diag_inv hcomplete hconn R
  exact ⟨q, δ, hq, hqRadius, hδ, hδeq, fun k x hx => by
    obtain ⟨e, he, hfence, _hinvApprox⟩ := hall k x hx
    exact ⟨e, he, hfence⟩⟩

end BoundedGeometryNormalChartData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalCoordinates/Phase.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/Branch.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

noncomputable def normalTanHome
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    OpenPartialHomeomorph (E × E) (TangentBundle I Y.M) := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact (c2RadiusNormalBallChart (I := I) Y x).tangentHome

noncomputable def normalPairHome
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    OpenPartialHomeomorph (E × E) (Y.M × Y.M) := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact (c2RadiusNormalBallChart (I := I) Y x).pairHome

omit [NeZero (Module.finrank ℝ E)] in
theorem normalTanHome_apply
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (z : E × E) (hz : z.1 ∈ normalBall (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    normalTanHome (I := I) Y x z = normalTangent (I := I) Y x z := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  change (c2RadiusNormalBallChart (I := I) Y x).tangentHome z =
    (c2RadiusNormalBallChart (I := I) Y x).tangent z
  apply (c2RadiusNormalBallChart (I := I) Y x).tangentHome_apply
  with_unfolding_all
    change z.1 ∈ Metric.ball 0 (expMapC2Radius (I := I) Y.metric x) at hz
  exact hz

omit [NeZero (Module.finrank ℝ E)] in
theorem normalPairHome_apply
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (z : E × E) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    normalPairHome (I := I) Y x z = normalPair (I := I) Y x z := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact (c2RadiusNormalBallChart (I := I) Y x).pairHome_apply z

omit [NeZero (Module.finrank ℝ E)] in
theorem normalTanHome_source
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    (normalTanHome (I := I) Y x).source =
      Prod.fst ⁻¹' (normalBall (I := I) Y x : Set E) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  rw [normalTanHome, (c2RadiusNormalBallChart (I := I) Y x).tangentHome_source]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem normalPair_source
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    (normalPairHome (I := I) Y x).source =
      (normalBall (I := I) Y x : Set E) ×ˢ
        (normalBall (I := I) Y x : Set E) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  rw [normalPairHome, (c2RadiusNormalBallChart (I := I) Y x).pairHome_source]
  rfl

noncomputable def normalDiagHome
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (e : OpenPartialHomeomorph (E × E) (E × E)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    OpenPartialHomeomorph (TangentBundle I Y.M) (Y.M × Y.M) := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact (c2RadiusNormalBallChart (I := I) Y x).tangentHome.symm.trans
    (e.trans (c2RadiusNormalBallChart (I := I) Y x).pairHome)

noncomputable def chartTanHome
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (c : NormalChartAt (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    OpenPartialHomeomorph (E × E) (TangentBundle I Y.M) := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact c.tangentHome

noncomputable def chartPairHome
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (c : NormalChartAt (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    OpenPartialHomeomorph (E × E) (Y.M × Y.M) := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact c.pairHome

noncomputable def chartDiagHome
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (c : NormalChartAt (I := I) Y x)
    (e : OpenPartialHomeomorph (E × E) (E × E)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    OpenPartialHomeomorph (TangentBundle I Y.M) (Y.M × Y.M) := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact (chartTanHome (I := I) Y x c).symm.trans
    (e.trans (chartPairHome (I := I) Y x c))

private theorem pair_mem_target
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (A : OpenPartialHomeomorph X Y) (e : OpenPartialHomeomorph X X)
    (P : OpenPartialHomeomorph X Z) {w : X}
    (hwP : w ∈ P.source) (hwe : w ∈ e.target) (hwA : e.symm w ∈ A.source) :
    P w ∈ (A.symm.trans (e.trans P)).target := by
  rw [OpenPartialHomeomorph.trans_target]
  constructor
  · rw [OpenPartialHomeomorph.trans_target]
    refine ⟨P.map_source hwP, ?_⟩
    change P.symm (P w) ∈ e.target
    rw [P.left_inv hwP]
    exact hwe
  · change e.symm (P.symm (P w)) ∈ A.source
    rw [P.left_inv hwP]
    exact hwA

omit [NeZero (Module.finrank ℝ E)] in
theorem normalTanHome_contMDiffOn
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ContMDiffOn 𝓘(Real, E × E) I.tangent ∞
      (normalTanHome (I := I) Y x) (normalTanHome (I := I) Y x).source := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  let Φ := normalExpPD (I := I) Y x
  let m : OpenPartialHomeomorph (E × E) (TangentBundle 𝓘(Real, E) E) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(Real, E)).symm.toOpenPartialHomeomorph
  let t := PartialDiffeomorph.tangentHome Φ (by simp)
  have hm : ContMDiff (𝓘(Real, E).prod 𝓘(Real, E)) 𝓘(Real, E).tangent ∞
      (m : E × E → TangentBundle 𝓘(Real, E) E) := by
    have hm0 := contMDiff_tangentBundleModelSpaceHomeomorph_symm
      (I := 𝓘(Real, E)) (n := (∞ : WithTop ℕ∞))
    unfold ModelProd at hm0
    rw [← chartedSpaceSelf_prod] at hm0
    convert! hm0 using 1
  have ht : ContMDiffOn 𝓘(Real, E).tangent I.tangent ∞
      (t : TangentBundle 𝓘(Real, E) E → TangentBundle I Y.M) t.source := by
    convert! Φ.contMDiffOn_toFun.contMDiffOn_tangentMapWithin
      (m := (∞ : WithTop ℕ∞)) (by simp) Φ.open_source.uniqueMDiffOn using 1
  have hmOn : ContMDiffOn (𝓘(Real, E).prod 𝓘(Real, E))
      𝓘(Real, E).tangent ∞ (m : E × E → TangentBundle 𝓘(Real, E) E) m.source :=
    hm.contMDiffOn
  change ContMDiffOn (𝓘(Real, E).prod 𝓘(Real, E)) I.tangent ∞
    ((t : TangentBundle 𝓘(Real, E) E → TangentBundle I Y.M) ∘
      (m : E × E → TangentBundle 𝓘(Real, E) E))
    (m.source ∩ (m : E × E → TangentBundle 𝓘(Real, E) E) ⁻¹' t.source)
  exact ht.comp' hmOn

omit [NeZero (Module.finrank ℝ E)] in
theorem normalTanHome_symm_contMDiffOn
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ContMDiffOn I.tangent 𝓘(Real, E × E) ∞
      (normalTanHome (I := I) Y x).symm
      (normalTanHome (I := I) Y x).target := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  let Φ := normalExpPD (I := I) Y x
  let m : OpenPartialHomeomorph (E × E) (TangentBundle 𝓘(Real, E) E) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(Real, E)).symm.toOpenPartialHomeomorph
  let t := PartialDiffeomorph.tangentHome Φ (by simp)
  have hm : ContMDiff 𝓘(Real, E).tangent
      (𝓘(Real, E).prod 𝓘(Real, E)) ∞
      (m.symm : TangentBundle 𝓘(Real, E) E → E × E) := by
    have hm0 := contMDiff_tangentBundleModelSpaceHomeomorph
      (I := 𝓘(Real, E)) (n := (∞ : WithTop ℕ∞))
    unfold ModelProd at hm0
    rw [← chartedSpaceSelf_prod] at hm0
    convert! hm0 using 1
  have ht : ContMDiffOn I.tangent 𝓘(Real, E).tangent ∞
      (t.symm : TangentBundle I Y.M → TangentBundle 𝓘(Real, E) E) t.target := by
    convert! Φ.contMDiffOn_invFun.contMDiffOn_tangentMapWithin
      (m := (∞ : WithTop ℕ∞)) (by simp) Φ.open_target.uniqueMDiffOn using 1
  have hmOn : ContMDiffOn 𝓘(Real, E).tangent
      (𝓘(Real, E).prod 𝓘(Real, E)) ∞
      (m.symm : TangentBundle 𝓘(Real, E) E → E × E) m.target :=
    hm.contMDiffOn
  change ContMDiffOn I.tangent (𝓘(Real, E).prod 𝓘(Real, E)) ∞
    ((m.symm : TangentBundle 𝓘(Real, E) E → E × E) ∘
      (t.symm : TangentBundle I Y.M → TangentBundle 𝓘(Real, E) E))
    (t.target ∩
      (t.symm : TangentBundle I Y.M → TangentBundle 𝓘(Real, E) E) ⁻¹' m.target)
  exact hmOn.comp' ht

omit [NeZero (Module.finrank ℝ E)] in
theorem normalPairHome_contMDiffOn
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ContMDiffOn 𝓘(Real, E × E) (I.prod I) ∞
      (normalPairHome (I := I) Y x) (normalPairHome (I := I) Y x).source := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have h := (normalExpPD (I := I) Y x).contMDiffOn_toFun.prodMap
    (normalExpPD (I := I) Y x).contMDiffOn_toFun
  convert! h using 1

omit [NeZero (Module.finrank ℝ E)] in
theorem normalPairHome_symm_contMDiffOn
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ContMDiffOn (I.prod I) 𝓘(Real, E × E) ∞
      (normalPairHome (I := I) Y x).symm
      (normalPairHome (I := I) Y x).target := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have h := (normalExpPD (I := I) Y x).contMDiffOn_invFun.prodMap
    (normalExpPD (I := I) Y x).contMDiffOn_invFun
  convert! h using 1

namespace NormalCoordMetricBounds

theorem chart_mem_norm_le
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (k : Nat) (c y : (X.obj k).M)
    (hdist :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (X.obj k).M := (X.obj k).t2
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      letI : RiemannianBundle
          (fun z : (X.obj k).M ↦ TangentSpace I z) :=
        (X.obj k).riemBundle (I := I)
      letI : IsContinuousRiemannianBundle E
          (fun z : (X.obj k).M ↦ TangentSpace I z) :=
        (X.obj k).riemBundle_cont (I := I)
      letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
      riemannianEDist I c y ≠ ⊤ ∧
        (riemannianEDist I c y).toReal <
          metricCoerciveExpRadius (I := I) (X.obj k).metric c) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    y ∈ (NormalCoordinates.framedChartAt (I := I) (X.obj k).metric c).source ∧
      ‖NormalCoordinates.framedChartAt (I := I) (X.obj k).metric c y‖ ≤
        2 * (riemannianEDist I c y).toReal := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : RiemannianBundle (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  obtain ⟨v, hvTarget, _hvDomain, hvLength, hyExp⟩ :=
    metricBall_subset_normalBall (I := I) (X.obj k).metric c
      (normal_enorm (I := I) (X.obj k)) hdist.1 hdist.2
  have hyRawSource :
      y ∈ (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric c).source :=
    mem_normalChartAt_source_of_dist (I := I) (X.obj k).metric c
      (normal_enorm (I := I) (X.obj k)) hdist.1 hdist.2
  have hySource :
      y ∈ (NormalCoordinates.framedChartAt (I := I) (X.obj k).metric c).source := by
    change y ∈ (NormalCoordinates.expMapDiffeo (I := I) (X.obj k).metric c).target at hyRawSource
    change y ∈ (NormalCoordinates.framedExpDiffeo (I := I) (X.obj k).metric c).target
    rw [NormalCoordinates.framedExp_target]
    exact hyRawSource
  have hchartRaw :
      NormalCoordinates.normalChartAt (I := I) (X.obj k).metric c y = v := by
    have hsymm :
        (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric c).symm v = y := by
      rw [NormalCoordinates.normalChartAt_symm_apply (I := I) (X.obj k).metric c hvTarget]
      exact hyExp.symm
    rw [← hsymm]
    exact (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric c).right_inv hvTarget
  let z : E := (NormalCoordinates.normalFrame (I := I) (X.obj k).metric c).symm
    (show TangentSpace I c from v)
  have hzFrame : NormalCoordinates.normalFrame (I := I) (X.obj k).metric c z =
      (show TangentSpace I c from v) := by
    dsimp only [z]
    exact (NormalCoordinates.normalFrame (I := I) (X.obj k).metric c).apply_symm_apply _
  have hchart :
      NormalCoordinates.framedChartAt (I := I) (X.obj k).metric c y = z := by
    rw [NormalCoordinates.framedChart_apply, hchartRaw]
    with_unfolding_all rfl
  have hnorm : ‖z‖ = Real.sqrt ((X.obj k).metric.inner c
      (show TangentSpace I c from v) (show TangentSpace I c from v)) := by
    calc
      ‖z‖ = Real.sqrt ((X.obj k).metric.inner c
          (NormalCoordinates.normalFrame (I := I) (X.obj k).metric c z)
          (NormalCoordinates.normalFrame (I := I) (X.obj k).metric c z)) :=
        (NormalCoordinates.normalFrame_sqrt (I := I) (X.obj k).metric c z).symm
      _ = Real.sqrt ((X.obj k).metric.inner c
          (show TangentSpace I c from v) (show TangentSpace I c from v)) := by
        rw [hzFrame]
  refine ⟨hySource, ?_⟩
  rw [hchart, hnorm, hvLength]
  have hdistNonneg : 0 ≤ (riemannianEDist I c y).toReal := ENNReal.toReal_nonneg
  nlinarith

theorem raw_chart_mem_norm_le
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X)
    (k : Nat) (c y : (X.obj k).M)
    (hdist :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (X.obj k).M := (X.obj k).t2
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      letI : RiemannianBundle
          (fun z : (X.obj k).M ↦ TangentSpace I z) :=
        (X.obj k).riemBundle (I := I)
      letI : IsContinuousRiemannianBundle E
          (fun z : (X.obj k).M ↦ TangentSpace I z) :=
        (X.obj k).riemBundle_cont (I := I)
      letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
      riemannianEDist I c y ≠ ⊤ ∧
        (riemannianEDist I c y).toReal <
          metricCoerciveExpRadius (I := I) (X.obj k).metric c) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : RiemannianBundle
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj k).M ↦ TangentSpace I z) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    y ∈ (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric c).source ∧
      ‖NormalCoordinates.normalChartAt (I := I) (X.obj k).metric c y‖ ≤
        2 * (riemannianEDist I c y).toReal := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : RiemannianBundle (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj k).M ↦ TangentSpace I z) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  obtain ⟨v, hvTarget, _hvDomain, hvLength, hyExp⟩ :=
    metricBall_subset_normalBall (I := I) (X.obj k).metric c
      (normal_enorm (I := I) (X.obj k)) hdist.1 hdist.2
  have hySource :
      y ∈ (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric c).source :=
    mem_normalChartAt_source_of_dist (I := I) (X.obj k).metric c
      (normal_enorm (I := I) (X.obj k)) hdist.1 hdist.2
  have hchart :
      NormalCoordinates.normalChartAt (I := I) (X.obj k).metric c y = v := by
    have hsymm :
        (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric c).symm v = y := by
      rw [NormalCoordinates.normalChartAt_symm_apply
        (I := I) (X.obj k).metric c hvTarget]
      exact hyExp.symm
    rw [← hsymm]
    exact (NormalCoordinates.normalChartAt
      (I := I) (X.obj k).metric c).right_inv hvTarget
  have hzero : (0 : E) ∈ Metric.ball 0 (h.radius k c) := by
    rw [Metric.mem_ball, dist_self]
    exact h.radius_pos k c
  have hcoercive := (h.metric_equiv k c 0 hzero v).1
  have hmetricZero :
      normalCoordMetric (I := I) (X.obj k) c 0 v v =
        (X.obj k).metric.inner c v v := by
    rw [normal_coord_metric_apply (I := I),
      NormalCoordinates.expMapDiffeo_zero (I := I)]
    exact NormalCoordinates.normalChartAt_metric_pullback_at_origin
      (I := I) (X.obj k).metric c v v
  rw [hmetricZero] at hcoercive
  have hinnerNonneg : 0 ≤ (X.obj k).metric.inner c v v := by
    exact (mul_nonneg (by norm_num) (sq_nonneg ‖v‖)).trans hcoercive
  have hinnerEq :
      (X.obj k).metric.inner c v v = (riemannianEDist I c y).toReal ^ 2 := by
    calc
      (X.obj k).metric.inner c v v =
          Real.sqrt ((X.obj k).metric.inner c v v) ^ 2 :=
        (Real.sq_sqrt hinnerNonneg).symm
      _ = (riemannianEDist I c y).toReal ^ 2 :=
        congrArg (fun t : Real => t ^ 2) hvLength
  rw [hinnerEq] at hcoercive
  rw [hchart]
  refine ⟨hySource, ?_⟩
  have hdistNonneg : 0 ≤ (riemannianEDist I c y).toReal := ENNReal.toReal_nonneg
  by_contra hle
  have hlt : 2 * (riemannianEDist I c y).toReal < ‖v‖ := lt_of_not_ge hle
  have hsq : (2 * (riemannianEDist I c y).toReal) ^ 2 < ‖v‖ ^ 2 :=
    (sq_lt_sq₀ (mul_nonneg (by norm_num) hdistNonneg) (norm_nonneg v)).2 hlt
  nlinarith

end NormalCoordMetricBounds

namespace IsNormalDiag

theorem eqOnSource
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    {q : NNReal} {δ δ' : Real}
    {e e' : OpenPartialHomeomorph (E × E) (E × E)}
    (h : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c))
    (hf : NormalDiagFence (I := I) Y x q e (c := c))
    (h' : IsNormalDiag (I := I) Y hcomplete hconn x q δ' e' (c := c))
    (hf' : NormalDiagFence (I := I) Y x q e' (c := c)) :
    e ≈ e' := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ z ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) Y x (e z) (c := c) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x z (c := c)) at h
  change e'.source = Metric.ball (0 : E × E) q ∧
    e' 0 = 0 ∧
    ContDiffOn Real ∞ (e' : E × E → E × E) e'.source ∧
    Metric.closedBall (0 : E × E) δ' ⊆ e'.target ∧
    ContDiffOn Real ∞ e'.symm e'.target ∧
    ∀ z ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) Y x (e' z) (c := c) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x z (c := c)) at h'
  change ∀ z ∈ Metric.closedBall (0 : E × E) q,
    z.1 ∈ Metric.ball (0 : E) c.radius ∧
    (e z).1 ∈ Metric.ball (0 : E) c.radius ∧
    (e z).2 ∈ Metric.ball (0 : E) c.radius at hf
  change ∀ z ∈ Metric.closedBall (0 : E × E) q,
    z.1 ∈ Metric.ball (0 : E) c.radius ∧
    (e' z).1 ∈ Metric.ball (0 : E) c.radius ∧
    (e' z).2 ∈ Metric.ball (0 : E) c.radius at hf'
  rcases h with ⟨hsource, _, _, _, _, hdiag⟩
  rcases h' with ⟨hsource', _, _, _, _, hdiag'⟩
  refine ⟨hsource.trans hsource'.symm, ?_⟩
  intro z hz
  have hzBall : z ∈ Metric.ball (0 : E × E) q := by
    rwa [← hsource]
  have hzClosed : z ∈ Metric.closedBall (0 : E × E) q :=
    Metric.ball_subset_closedBall hzBall
  have hzFence := hf z hzClosed
  have hzFence' := hf' z hzClosed
  apply c.pairHome.injOn
  · rw [c.pairHome_source]
    exact ⟨hzFence.2.1, hzFence.2.2⟩
  · rw [c.pairHome_source]
    exact ⟨hzFence'.2.1, hzFence'.2.2⟩
  · rw [c.pairHome_apply, c.pairHome_apply]
    exact (hdiag z hzClosed).trans (hdiag' z hzClosed).symm

noncomputable def toBranch
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (h : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    DiagonalInverseBranch (I := I) Y.metric (normal_enorm (I := I) Y) x := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  letI : SigmaCompactSpace Y.M := Y.sigmaCompact
  letI : T2Space Y.M := Y.t2
  letI : ConnectedSpace Y.M := hconn
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  letI : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  letI : T3Space Y.M := inferInstance
  letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
  letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  have hdata := h
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ z ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) Y x (e z) (c := c) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x z (c := c)) at h
  rcases h with ⟨hsource, hzero, _heInf, _htarget, hinvSmooth, hdiag⟩
  let A := chartTanHome (I := I) Y x c
  let P := chartPairHome (I := I) Y x c
  let D := chartDiagHome (I := I) Y x c e
  let u0 : TangentBundle I Y.M := ⟨x, (0 : TangentSpace I x)⟩
  have hzNormal : (0 : E) ∈ Metric.ball 0 c.radius :=
    Metric.mem_ball_self c.radius_pos
  have hA0src : (0 : E × E) ∈ A.source := by
    change (0 : E × E) ∈ c.tangentHome.source
    rw [c.tangentHome_source]
    exact hzNormal
  have hA0 : A 0 = u0 := by
    change c.tangentHome 0 = u0
    rw [c.tangentHome_apply 0 hzNormal]
    convert! c.tangent_zero using 1
  have hP0src : (0 : E × E) ∈ P.source := by
    change (0 : E × E) ∈ c.pairHome.source
    rw [c.pairHome_source]
    exact ⟨hzNormal, hzNormal⟩
  refine
    { hom := D
      zero_mem := ?_
      hom_eq := ?_
      inv_contMDiffOn := ?_ }
  · change u0 ∈ D.source
    change u0 ∈ (A.symm.trans (e.trans P)).source
    rw [OpenPartialHomeomorph.trans_source]
    constructor
    · change u0 ∈ A.target
      rw [← hA0]
      exact A.map_source hA0src
    · change A.symm u0 ∈ (e.trans P).source
      have hAinv0 : A.symm u0 = 0 := by
        rw [← hA0]
        exact A.left_inv hA0src
      rw [hAinv0, OpenPartialHomeomorph.trans_source]
      constructor
      · rw [hsource]
        exact Metric.mem_ball_self (by exact_mod_cast hq)
      · change e 0 ∈ P.source
        rw [hzero]
        exact hP0src
  · intro u hu
    change u ∈ (A.symm.trans (e.trans P)).source at hu
    rw [OpenPartialHomeomorph.trans_source] at hu
    rcases hu with ⟨huA, huRest⟩
    change A.symm u ∈ (e.trans P).source at huRest
    rw [OpenPartialHomeomorph.trans_source] at huRest
    rcases huRest with ⟨hze, _hzP⟩
    let z : E × E := A.symm u
    have hzA : z ∈ A.source := A.map_target huA
    have hzNormal' : z.1 ∈ Metric.ball 0 c.radius := by
      have hzA' : z ∈ c.tangentHome.source := hzA
      rw [c.tangentHome_source] at hzA'
      exact hzA'
    have hztan : normalTangent (I := I) Y x z (c := c) = u := by
      calc
        normalTangent (I := I) Y x z (c := c) = A z :=
          (c.tangentHome_apply z hzNormal').symm
        _ = u := A.right_inv huA
    have hzBall : z ∈ Metric.ball (0 : E × E) q := by
      rw [← hsource]
      exact hze
    have hzClosed : z ∈ Metric.closedBall (0 : E × E) q :=
      Metric.ball_subset_closedBall hzBall
    calc
      D u = P (e z) := rfl
      _ = normalPair (I := I) Y x (e z) (c := c) := c.pairHome_apply (e z)
      _ = diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x z (c := c)) := hdiag z hzClosed
      _ = diagExp (I := I) Y.metric (normal_enorm (I := I) Y) u :=
        congrArg (diagExp (I := I) Y.metric (normal_enorm (I := I) Y)) hztan
  · let B := e.trans P
    have hPInv : ContMDiffOn (I.prod I) 𝓘(Real, E × E) ∞
        P.symm P.target := c.pairHome_symm_contMDiffOn
    have heInv : ContMDiffOn 𝓘(Real, E × E) 𝓘(Real, E × E) ∞
        e.symm e.target := hinvSmooth.contMDiffOn
    have hBInv : ContMDiffOn (I.prod I) 𝓘(Real, E × E) ∞
        B.symm B.target := by
      change ContMDiffOn (I.prod I) 𝓘(Real, E × E) ∞
        ((e.symm : E × E → E × E) ∘ (P.symm : Y.M × Y.M → E × E))
        (P.target ∩ (P.symm : Y.M × Y.M → E × E) ⁻¹' e.target)
      exact heInv.comp' hPInv
    have hASmooth : ContMDiffOn 𝓘(Real, E × E) I.tangent ∞ A A.source :=
      c.tangentHome_contMDiffOn
    change ContMDiffOn (I.prod I) I.tangent ∞
      ((A : E × E → TangentBundle I Y.M) ∘ (B.symm : Y.M × Y.M → E × E))
      (B.target ∩ (B.symm : Y.M × Y.M → E × E) ⁻¹' A.source)
    exact hASmooth.comp' hBInv

@[simp] theorem toBranch_hom
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (h : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    (toBranch (I := I) Y hcomplete hconn x hq h).hom =
      chartDiagHome (I := I) Y x c e := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ z ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) Y x (e z) (c := c) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x z (c := c)) at h
  rcases h with ⟨_, _, _, _, _, _⟩
  rfl

theorem branch_coordinate_transport
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (h : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c))
    (hf : NormalDiagFence (I := I) Y x q e (c := c)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    c.tangentHome '' Metric.ball (0 : E × E) q =
        (toBranch (I := I) Y hcomplete hconn x hq h).hom.source ∧
      c.pairHome '' e.target =
        (toBranch (I := I) Y hcomplete hconn x hq h).dom ∧
      ∀ w ∈ e.target,
        (toBranch (I := I) Y hcomplete hconn x hq h).inv
            (normalPair (I := I) Y x w (c := c)) =
          normalTangent (I := I) Y x (e.symm w) (c := c) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  let A := chartTanHome (I := I) Y x c
  let P := chartPairHome (I := I) Y x c
  have hdata := h
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ z ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) Y x (e z) (c := c) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x z (c := c)) at hdata
  rcases hdata with ⟨hsource, _hzero, _heInf, _htarget, _hinvSmooth, _hdiag⟩
  have hfence := hf
  change ∀ z ∈ Metric.closedBall (0 : E × E) q,
    z.1 ∈ Metric.ball (0 : E) c.radius ∧
    (e z).1 ∈ Metric.ball (0 : E) c.radius ∧
    (e z).2 ∈ Metric.ball (0 : E) c.radius at hfence
  have targetData : ∀ {w : E × E}, w ∈ e.target →
      w ∈ P.source ∧ e.symm w ∈ A.source := by
    intro w hw
    have hzSource : e.symm w ∈ e.source := e.map_target hw
    have hzBall : e.symm w ∈ Metric.ball (0 : E × E) q := by
      rw [← hsource]
      exact hzSource
    have hzFence := hfence (e.symm w) (Metric.ball_subset_closedBall hzBall)
    have hzA : e.symm w ∈ A.source := by
      change e.symm w ∈ c.tangentHome.source
      rw [c.tangentHome_source]
      exact hzFence.1
    have hezP : e (e.symm w) ∈ P.source := by
      change e (e.symm w) ∈ c.pairHome.source
      rw [c.pairHome_source]
      exact ⟨hzFence.2.1, hzFence.2.2⟩
    have hwP : w ∈ P.source := by
      rw [e.right_inv hw] at hezP
      exact hezP
    exact ⟨hwP, hzA⟩
  have hsourceTransport : A '' Metric.ball (0 : E × E) q =
      (toBranch (I := I) Y hcomplete hconn x hq h).hom.source := by
    rw [toBranch_hom]
    ext u
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzFence := hfence z (Metric.ball_subset_closedBall hz)
      have hzA : z ∈ A.source := by
        change z ∈ c.tangentHome.source
        rw [c.tangentHome_source]
        exact hzFence.1
      have hezP : e z ∈ P.source := by
        change e z ∈ c.pairHome.source
        rw [c.pairHome_source]
        exact ⟨hzFence.2.1, hzFence.2.2⟩
      change A z ∈ (A.symm.trans (e.trans P)).source
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨A.map_source hzA, ?_⟩
      change A.symm (A z) ∈ (e.trans P).source
      rw [A.left_inv hzA, OpenPartialHomeomorph.trans_source]
      exact ⟨by rwa [hsource], hezP⟩
    · intro hu
      change u ∈ (A.symm.trans (e.trans P)).source at hu
      rw [OpenPartialHomeomorph.trans_source] at hu
      rcases hu with ⟨huA, huRest⟩
      change A.symm u ∈ (e.trans P).source at huRest
      rw [OpenPartialHomeomorph.trans_source] at huRest
      refine ⟨A.symm u, ?_, A.right_inv huA⟩
      rw [← hsource]
      exact huRest.1
  have htargetTransport : P '' e.target =
      (toBranch (I := I) Y hcomplete hconn x hq h).dom := by
    unfold DiagonalInverseBranch.dom
    rw [toBranch_hom]
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hwP, hzA⟩ := targetData hw
      change P w ∈ (A.symm.trans (e.trans P)).target
      rw [OpenPartialHomeomorph.trans_target]
      constructor
      · rw [OpenPartialHomeomorph.trans_target]
        refine ⟨P.map_source hwP, ?_⟩
        change P.symm (P w) ∈ e.target
        rwa [P.left_inv hwP]
      · change (e.trans P).symm (P w) ∈ A.source
        change e.symm (P.symm (P w)) ∈ A.source
        rwa [P.left_inv hwP]
    · intro hy
      change y ∈ (A.symm.trans (e.trans P)).target at hy
      rw [OpenPartialHomeomorph.trans_target] at hy
      have hyRest := hy.1
      change y ∈ (e.trans P).target at hyRest
      rw [OpenPartialHomeomorph.trans_target] at hyRest
      exact ⟨P.symm y, hyRest.2, P.right_inv hyRest.1⟩
  refine ⟨hsourceTransport, htargetTransport, ?_⟩
  intro w hw
  obtain ⟨hwP, hzA⟩ := targetData hw
  have hzNormal : (e.symm w).1 ∈ Metric.ball (0 : E) c.radius := by
    change e.symm w ∈ c.tangentHome.source at hzA
    rw [c.tangentHome_source] at hzA
    exact hzA
  unfold DiagonalInverseBranch.inv
  rw [toBranch_hom]
  change (chartDiagHome (I := I) Y x c e).symm
      (c.pair w) = c.tangent (e.symm w)
  rw [← c.pairHome_apply w]
  change A (e.symm (P.symm (P w))) =
    c.tangent (e.symm w)
  rw [P.left_inv hwP]
  exact c.tangentHome_apply (e.symm w) hzNormal

theorem chartDiagonalInverseCoordinates_normalPair
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (h : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c))
    (hf : NormalDiagFence (I := I) Y x q e (c := c))
    {w : E × E} (hw : w ∈ e.target) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    (toBranch (I := I) Y hcomplete hconn x hq h).chartDiagonalInverseCoordinates c
        (normalPair (I := I) Y x w (c := c)) =
      (e.symm w).2 := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  have hdata := h
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ z ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) Y x (e z) (c := c) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x z (c := c)) at hdata
  have hfence := hf
  change ∀ z ∈ Metric.closedBall (0 : E × E) q,
    z.1 ∈ Metric.ball (0 : E) c.radius ∧
    (e z).1 ∈ Metric.ball (0 : E) c.radius ∧
    (e z).2 ∈ Metric.ball (0 : E) c.radius at hfence
  have hzBall : e.symm w ∈ Metric.ball (0 : E × E) q := by
    rw [← hdata.1]
    exact e.map_target hw
  have hzNormal : (e.symm w).1 ∈ Metric.ball (0 : E) c.radius :=
    (hfence (e.symm w) (Metric.ball_subset_closedBall hzBall)).1
  have hzSource : e.symm w ∈ c.tangentHome.source := by
    rw [c.tangentHome_source]
    exact hzNormal
  unfold DiagonalInverseBranch.chartDiagonalInverseCoordinates
  rw [(branch_coordinate_transport (I := I) Y hcomplete hconn x hq h hf).2.2 w hw]
  change (c.tangentHome.symm (c.tangent (e.symm w))).2 = (e.symm w).2
  rw [← c.tangentHome_apply (e.symm w) hzNormal]
  rw [c.tangentHome.left_inv hzSource]

theorem target_mem_ball
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (h : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c))
    (hf : NormalDiagFence (I := I) Y x q e (c := c)) {w : E × E}
    (hw : w ∈ e.target) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    w.1 ∈ Metric.ball (0 : E) c.radius ∧
      w.2 ∈ Metric.ball (0 : E) c.radius := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  have hdata := h
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ z ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) Y x (e z) (c := c) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x z (c := c)) at hdata
  have hfence := hf
  change ∀ z ∈ Metric.closedBall (0 : E × E) q,
    z.1 ∈ Metric.ball (0 : E) c.radius ∧
    (e z).1 ∈ Metric.ball (0 : E) c.radius ∧
    (e z).2 ∈ Metric.ball (0 : E) c.radius at hfence
  have hzBall : e.symm w ∈ Metric.ball (0 : E × E) q := by
    rw [← hdata.1]
    exact e.map_target hw
  have hzFence :=
    (hfence (e.symm w) (Metric.ball_subset_closedBall hzBall)).2
  simpa only [e.right_inv hw] using hzFence

theorem symm_fst_eq
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (h : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c))
    (hf : NormalDiagFence (I := I) Y x q e (c := c)) {w : E × E}
    (hw : w ∈ e.target) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    (e.symm w).1 = w.1 := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M := Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  have hdata := h
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ z ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) Y x (e z) (c := c) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x z (c := c)) at hdata
  rcases hdata with ⟨hsource, _hzero, _heInf, _htarget, _hinvSmooth, hdiag⟩
  have hfence := hf
  change ∀ z ∈ Metric.closedBall (0 : E × E) q,
    z.1 ∈ Metric.ball (0 : E) c.radius ∧
    (e z).1 ∈ Metric.ball (0 : E) c.radius ∧
    (e z).2 ∈ Metric.ball (0 : E) c.radius at hfence
  have hzSource : e.symm w ∈ e.source := e.map_target hw
  have hzBall : e.symm w ∈ Metric.ball (0 : E × E) q := by
    rw [← hsource]
    exact hzSource
  have hzFence := hfence (e.symm w) (Metric.ball_subset_closedBall hzBall)
  have hzNormal : (e.symm w).1 ∈ Metric.ball (0 : E) c.radius := hzFence.1
  have hwNormal : w.1 ∈ Metric.ball (0 : E) c.radius := by
    rw [← e.right_inv hw]
    exact hzFence.2.1
  have hfst := congrArg Prod.fst
    (hdiag (e.symm w) (Metric.ball_subset_closedBall hzBall))
  have hmap : c.hom w.1 = c.hom (e.symm w).1 := by
    simpa only [normalPair, normalTangent,
      NormalCoordinates.NormalBallChart.pair,
      NormalCoordinates.NormalBallChart.tangent, diagExp_fst,
      e.right_inv hw] using hfst
  apply c.hom.toPartialEquiv.injOn
  · exact c.ball_subset hzNormal
  · exact c.ball_subset hwNormal
  · exact hmap.symm

theorem inv_pair_normal
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (h : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c))
    (hf : NormalDiagFence (I := I) Y x q e (c := c)) {w : E × E}
    (hw : w ∈ e.target) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    (toBranch (I := I) Y hcomplete hconn x hq h).inv
        (normalPair (I := I) Y x w (c := c)) =
      normalTangent (I := I) Y x (w.1, (e.symm w).2) (c := c) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  rw [(branch_coordinate_transport (I := I) Y hcomplete hconn x hq h hf).2.2 w hw]
  congr 1
  exact Prod.ext (symm_fst_eq (I := I) Y hcomplete hconn x h hf hw) rfl

theorem target_of_pair_mem
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (h : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    ∀ {w : E × E}, w ∈ c.pairHome.source →
      normalPair (I := I) Y x w (c := c) ∈
        (toBranch (I := I) Y hcomplete hconn x hq h).dom →
      w ∈ e.target := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M := Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  intro w hw hdom
  let A := chartTanHome (I := I) Y x c
  let P := chartPairHome (I := I) Y x c
  unfold DiagonalInverseBranch.dom at hdom
  rw [toBranch_hom (I := I) Y hcomplete hconn x hq h] at hdom
  change P w ∈ (A.symm.trans (e.trans P)).target at hdom
  rw [OpenPartialHomeomorph.trans_target] at hdom
  have hrest := hdom.1
  rw [OpenPartialHomeomorph.trans_target] at hrest
  have htarget : P.symm (P w) ∈ e.target := hrest.2
  rwa [P.left_inv hw] at htarget

theorem target_of_inv_dom
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (h : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c))
    {y p : Y.M} :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
      Y.riemBundle (I := I)
    letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun z : Y.M ↦ TangentSpace I z) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    y ∈ c.restrictBall.target →
      p ∈ c.restrictBall.target →
      (y, p) ∈ (toBranch (I := I) Y hcomplete hconn x hq h).dom →
      (c.inv y, c.inv p) ∈ e.target := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
    Y.riemBundle (I := I)
  let : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun z : Y.M ↦ TangentSpace I z) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  intro hy hp hdom
  have hySource : c.inv y ∈ Metric.ball (0 : E) c.radius := by
    change c.restrictBall.symm y ∈ c.restrictBall.source
    exact c.restrictBall.map_target hy
  have hpSource : c.inv p ∈ Metric.ball (0 : E) c.radius := by
    change c.restrictBall.symm p ∈ c.restrictBall.source
    exact c.restrictBall.map_target hp
  have hcoordSource : (c.inv y, c.inv p) ∈ c.pairHome.source := by
    rw [c.pairHome_source]
    exact ⟨hySource, hpSource⟩
  have hpairEq :
      normalPair (I := I) Y x (c.inv y, c.inv p) (c := c) = (y, p) := by
    change
      (c.restrictBall (c.restrictBall.symm y),
        c.restrictBall (c.restrictBall.symm p)) = (y, p)
    exact Prod.ext (c.restrictBall.right_inv hy) (c.restrictBall.right_inv hp)
  apply target_of_pair_mem (I := I) Y hcomplete hconn x hq h hcoordSource
  rwa [hpairEq]

theorem target_of_chart_dom
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {q : NNReal} {δ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q) (h : IsNormalDiag (I := I) Y hcomplete hconn x q δ e)
    (hf : NormalDiagFence (I := I) Y x q e) {y p : Y.M} :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
      Y.riemBundle (I := I)
    letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun z : Y.M ↦ TangentSpace I z) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    y ∈ (NormalCoordinates.normalChartAt (I := I) Y.metric x).source →
      p ∈ (NormalCoordinates.normalChartAt (I := I) Y.metric x).source →
      (y, p) ∈ (toBranch (I := I) Y hcomplete hconn x hq h).dom →
      (NormalCoordinates.normalChartAt (I := I) Y.metric x y,
        NormalCoordinates.normalChartAt (I := I) Y.metric x p) ∈ e.target := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun z : Y.M ↦ TangentSpace I z) :=
    Y.riemBundle (I := I)
  let : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
    (fun z : Y.M ↦ TangentSpace I z) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  intro hy hp hdom
  let P := normalPairHome (I := I) Y x
  have htransport := branch_coordinate_transport (I := I) Y hcomplete hconn x hq h hf
  have himage : (y, p) ∈ P '' e.target := by
    change (y, p) ∈
      (c2RadiusNormalBallChart (I := I) Y x).pairHome '' e.target
    rw [htransport.2.1]
    exact hdom
  obtain ⟨w, hw, hwEq⟩ := himage
  have hdata := h
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ z ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) Y x (e z) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x z) at hdata
  have hwBall : e.symm w ∈ Metric.ball (0 : E × E) q := by
    rw [← hdata.1]
    exact e.map_target hw
  have hfence := hf
  change ∀ z ∈ Metric.closedBall (0 : E × E) q,
    z.1 ∈ normalBall (I := I) Y x ∧
    (e z).1 ∈ normalBall (I := I) Y x ∧
    (e z).2 ∈ normalBall (I := I) Y x at hfence
  have hwNormal : w.1 ∈ normalBall (I := I) Y x ∧
      w.2 ∈ normalBall (I := I) Y x := by
    have hout := (hfence (e.symm w)
      (Metric.ball_subset_closedBall hwBall)).2
    simpa only [e.right_inv hw] using hout
  have hwP : w ∈ P.source := by
    change w ∈ (normalPairHome (I := I) Y x).source
    rw [normalPair_source]
    exact hwNormal
  have hleft := P.left_inv hwP
  change
    (NormalCoordinates.normalChartAt (I := I) Y.metric x (P w).1,
      NormalCoordinates.normalChartAt (I := I) Y.metric x (P w).2) = w at hleft
  rw [hwEq] at hleft
  have hcoordSource :
      (NormalCoordinates.normalChartAt (I := I) Y.metric x y,
        NormalCoordinates.normalChartAt (I := I) Y.metric x p) ∈ P.source := by
    rw [hleft]
    exact hwP
  have hpairEq :
      normalPair (I := I) Y x
        (NormalCoordinates.normalChartAt (I := I) Y.metric x y,
          NormalCoordinates.normalChartAt (I := I) Y.metric x p) = (y, p) := by
    change
      ((NormalCoordinates.normalChartAt (I := I) Y.metric x).symm
          (NormalCoordinates.normalChartAt (I := I) Y.metric x y),
        (NormalCoordinates.normalChartAt (I := I) Y.metric x).symm
          (NormalCoordinates.normalChartAt (I := I) Y.metric x p)) = (y, p)
    rw [NormalCoordinates.normalChartAt_left_inv (I := I) Y.metric x hy,
      NormalCoordinates.normalChartAt_left_inv (I := I) Y.metric x hp]
  apply target_of_pair_mem (I := I) Y hcomplete hconn x hq h hcoordSource
  rwa [hpairEq]

theorem pair_mem_of_closed
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {c : NormalChartAt (I := I) Y x}
    {q : NNReal} {δ ρ : Real}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    (hq : 0 < q)
    (h : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c))
    {w : E × E} (hw : w ∈ Metric.closedBall (0 : E × E) ρ) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    (q : Real) < c.radius →
    ρ ≤ δ →
    ρ < c.radius →
      normalPair (I := I) Y x w (c := c) ∈
        (toBranch (I := I) Y hcomplete hconn x hq h).dom := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  intro hqExp hρδ hρExp
  change e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ z ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) Y x (e z) (c := c) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x z (c := c)) at h
  rcases h with ⟨hsource, _hzero, _heInf, htarget, _hinvSmooth, _hdiag⟩
  let A := chartTanHome (I := I) Y x c
  let P := chartPairHome (I := I) Y x c
  have hwnorm : ‖w‖ ≤ ρ := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hw
  have hwP : w ∈ P.source := by
    change w ∈ c.pairHome.source
    rw [c.pairHome_source]
    constructor
    · change dist w.1 0 < c.radius
      rw [dist_zero_right]
      exact (norm_fst_le w).trans_lt (hwnorm.trans_lt hρExp)
    · change dist w.2 0 < c.radius
      rw [dist_zero_right]
      exact (norm_snd_le w).trans_lt (hwnorm.trans_lt hρExp)
  have hwe : w ∈ e.target :=
    htarget (Metric.closedBall_subset_closedBall hρδ hw)
  have hwinv : e.symm w ∈ e.source := e.map_target hwe
  have hwinvBall : e.symm w ∈ Metric.ball (0 : E × E) q := by
    rw [← hsource]
    exact hwinv
  have hwinvNorm : ‖e.symm w‖ < (q : Real) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hwinvBall
  have hwA : e.symm w ∈ A.source := by
    change e.symm w ∈ c.tangentHome.source
    rw [c.tangentHome_source]
    change dist (e.symm w).1 0 < c.radius
    rw [dist_zero_right]
    exact (norm_fst_le (e.symm w)).trans_lt (hwinvNorm.trans hqExp)
  unfold DiagonalInverseBranch.dom
  change c.pair w ∈ (chartDiagHome (I := I) Y x c e).target
  rw [← c.pairHome_apply w]
  exact pair_mem_target A e P hwP hwe hwA

end IsNormalDiag

def HasNormalBranchDom
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) (q : NNReal) (δ ρ : Real)
    (c : NormalChartAt (I := I) Y x := c2RadiusNormalBallChart (I := I) Y x) :
    Prop := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  letI : SigmaCompactSpace Y.M := Y.sigmaCompact
  letI : T2Space Y.M := Y.t2
  letI : ConnectedSpace Y.M := hconn
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  letI : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  letI : T3Space Y.M := inferInstance
  letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
  letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  exact ∃ hq : 0 < q,
    ∃ e : OpenPartialHomeomorph (E × E) (E × E),
      ∃ he : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c),
        ∀ w ∈ Metric.closedBall (0 : E × E) ρ,
          normalPair (I := I) Y x w (c := c) ∈
            (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he).dom

def HasNormalBranchInv
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) (q : NNReal) (δ ρ : Real) (η : NNReal)
    (c : NormalChartAt (I := I) Y x := c2RadiusNormalBallChart (I := I) Y x) :
    Prop := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  letI : SigmaCompactSpace Y.M := Y.sigmaCompact
  letI : T2Space Y.M := Y.t2
  letI : ConnectedSpace Y.M := hconn
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  letI : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  letI : T3Space Y.M := inferInstance
  letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    Y.riemBundle (I := I)
  letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  letI : IsContinuousRiemannianBundle E
      (fun y : Y.M => TangentSpace I y) := Y.riemBundle_cont (I := I)
  letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
  letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  exact ∃ (hq : 0 < q) (e : OpenPartialHomeomorph (E × E) (E × E)),
    ∃ he : IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c),
      NormalDiagFence (I := I) Y x q e (c := c) ∧
      ApproximatesLinearOn
        (e.symm : E × E → E × E)
        ((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))
        e.target η ∧
      ∀ w ∈ Metric.closedBall (0 : E × E) ρ,
        normalPair (I := I) Y x w (c := c) ∈
          (IsNormalDiag.toBranch (I := I) Y hcomplete hconn x hq he).dom

namespace HasNormalBranchDom

theorem exists_pair_branch
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    (hdom : HasNormalBranchDom (I := I) (X.obj k) hcomplete hconn x q δ ρ)
    {ι : Type*} (a b : ι → (X.obj k).M) :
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
    letI : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    ρ / 2 < metricCoerciveExpRadius (I := I) (X.obj k).metric x →
      (∀ i, max (riemannianEDist I x (a i)) (riemannianEDist I x (b i)) <
        ENNReal.ofReal (ρ / 2)) →
      ∃ B : DiagonalInverseBranch (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k)) x,
        ∀ i, (a i, b i) ∈ B.dom := by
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
  let : RiemannianBundle (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  intro hρExp hpairs
  change ∃ hq : 0 < q,
    ∃ e : OpenPartialHomeomorph (E × E) (E × E),
      ∃ he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn x q δ e,
        ∀ w ∈ Metric.closedBall (0 : E × E) ρ,
          normalPair (I := I) (X.obj k) x w ∈
            (IsNormalDiag.toBranch (I := I) (X.obj k) hcomplete hconn x hq he).dom at hdom
  obtain ⟨hq, e, he, hclosed⟩ := hdom
  refine ⟨IsNormalDiag.toBranch (I := I) (X.obj k) hcomplete hconn x hq he, ?_⟩
  intro i
  have haLt : riemannianEDist I x (a i) < ENNReal.ofReal (ρ / 2) :=
    (le_max_left _ _).trans_lt (hpairs i)
  have hbLt : riemannianEDist I x (b i) < ENNReal.ofReal (ρ / 2) :=
    (le_max_right _ _).trans_lt (hpairs i)
  have haFin : riemannianEDist I x (a i) ≠ ⊤ :=
    ne_of_lt (haLt.trans ENNReal.ofReal_lt_top)
  have hbFin : riemannianEDist I x (b i) ≠ ⊤ :=
    ne_of_lt (hbLt.trans ENNReal.ofReal_lt_top)
  have haReal : (riemannianEDist I x (a i)).toReal < ρ / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt haFin).mp haLt
  have hbReal : (riemannianEDist I x (b i)).toReal < ρ / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hbFin).mp hbLt
  have haControl := hb.raw_chart_mem_norm_le k x (a i) ⟨haFin, haReal.trans hρExp⟩
  have hbControl := hb.raw_chart_mem_norm_le k x (b i) ⟨hbFin, hbReal.trans hρExp⟩
  let wa := NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x (a i)
  let wb := NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x (b i)
  have hwa : ‖wa‖ < ρ := by
    calc
      ‖wa‖ ≤ 2 * (riemannianEDist I x (a i)).toReal := haControl.2
      _ < 2 * (ρ / 2) := mul_lt_mul_of_pos_left haReal (by norm_num)
      _ = ρ := by ring
  have hwb : ‖wb‖ < ρ := by
    calc
      ‖wb‖ ≤ 2 * (riemannianEDist I x (b i)).toReal := hbControl.2
      _ < 2 * (ρ / 2) := mul_lt_mul_of_pos_left hbReal (by norm_num)
      _ = ρ := by ring
  have hwClosed : (wa, wb) ∈ Metric.closedBall (0 : E × E) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le hwa.le hwb.le
  have haTarget : wa ∈
      (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x).target :=
    (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x).map_source haControl.1
  have hbTarget : wb ∈
      (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x).target :=
    (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x).map_source hbControl.1
  have haDecode : NormalCoordinates.expMapDiffeo
      (I := I) (X.obj k).metric x wa = a i := by
    calc
      NormalCoordinates.expMapDiffeo (I := I) (X.obj k).metric x wa =
          expMap (I := I) (X.obj k).metric x wa :=
        NormalCoordinates.expMapDiffeo_apply_eq
          (I := I) (X.obj k).metric x haTarget
      _ =
          (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x).symm wa :=
        (NormalCoordinates.normalChartAt_symm_apply
          (I := I) (X.obj k).metric x haTarget).symm
      _ = a i :=
        (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x).left_inv haControl.1
  have hbDecode : NormalCoordinates.expMapDiffeo
      (I := I) (X.obj k).metric x wb = b i := by
    calc
      NormalCoordinates.expMapDiffeo (I := I) (X.obj k).metric x wb =
          expMap (I := I) (X.obj k).metric x wb :=
        NormalCoordinates.expMapDiffeo_apply_eq
          (I := I) (X.obj k).metric x hbTarget
      _ =
          (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x).symm wb :=
        (NormalCoordinates.normalChartAt_symm_apply
          (I := I) (X.obj k).metric x hbTarget).symm
      _ = b i :=
        (NormalCoordinates.normalChartAt (I := I) (X.obj k).metric x).left_inv hbControl.1
  have hnormalPair : normalPair (I := I) (X.obj k) x (wa, wb) = (a i, b i) := by
    change (NormalCoordinates.expMapDiffeo (I := I) (X.obj k).metric x wa,
      NormalCoordinates.expMapDiffeo (I := I) (X.obj k).metric x wb) = (a i, b i)
    rw [haDecode, hbDecode]
  rw [← hnormalPair]
  exact hclosed (wa, wb) hwClosed

theorem exists_branch_containing_pairs
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hb : NormalCoordMetricBounds (I := I) X) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    (hdom : HasNormalBranchDom (I := I) (X.obj k) hcomplete hconn x q δ ρ)
    {ι : Type*} (a b : ι → (X.obj k).M) :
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
    letI : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    ρ / 2 < metricCoerciveExpRadius (I := I) (X.obj k).metric x →
      (∀ i, max (riemannianEDist I x (a i)) (riemannianEDist I x (b i)) <
        ENNReal.ofReal (ρ / 2)) →
      ∃ B : DiagonalInverseBranch (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k)) x,
        ∀ i, (a i, b i) ∈ B.coordinateDomain := by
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
  let : RiemannianBundle (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  intro hρExp hpairs
  obtain ⟨B, hB⟩ := exists_pair_branch (I := I) hb k hcomplete hconn x hdom
    a b hρExp hpairs
  refine ⟨B, fun i => ⟨hB i, ?_⟩⟩
  have haLt : riemannianEDist I x (a i) < ENNReal.ofReal (ρ / 2) :=
    (le_max_left _ _).trans_lt (hpairs i)
  have haFin : riemannianEDist I x (a i) ≠ ⊤ :=
    ne_of_lt (haLt.trans ENNReal.ofReal_lt_top)
  have haReal : (riemannianEDist I x (a i)).toReal < ρ / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt haFin).mp haLt
  have haSource :=
    (NormalCoordMetricBounds.chart_mem_norm_le (I := I)
      k x (a i) ⟨haFin, haReal.trans hρExp⟩).1
  rw [TangentBundle.trivializationAt_baseSet]
  apply NormalCoordinates.exp_target_sub_chart (I := I) (X.obj k).metric x
  change a i ∈
    (NormalCoordinates.framedExpDiffeo (I := I) (X.obj k).metric x).target at haSource
  rw [NormalCoordinates.framedExp_target] at haSource
  exact haSource

end HasNormalBranchDom

namespace NormalChartData

theorem exists_branch_containing_pairs
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : NormalChartData (I := I) X hd) (k : Nat)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn : letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (x : (X.obj k).M) {q : NNReal} {δ ρ : Real}
    (hdom : HasNormalBranchDom (I := I) (X.obj k) hcomplete hconn
      x q δ ρ (d.chart k x))
    {ι : Type*} (a b : ι → (X.obj k).M) :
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
    letI : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    ρ / 2 < (d.chart k x).radius →
      (∀ i, max (riemannianEDist I x (a i)) (riemannianEDist I x (b i)) <
        ENNReal.ofReal (ρ / 2)) →
      ∃ B : DiagonalInverseBranch (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k)) x,
        ∀ i, (a i, b i) ∈ B.chartCoordinateDomain (d.chart k x) := by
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
  let : RiemannianBundle (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  intro hρChart hpairs
  change ∃ hq : 0 < q,
    ∃ e : OpenPartialHomeomorph (E × E) (E × E),
      ∃ he : IsNormalDiag (I := I) (X.obj k) hcomplete hconn
          x q δ e (c := d.chart k x),
        ∀ w ∈ Metric.closedBall (0 : E × E) ρ,
          normalPair (I := I) (X.obj k) x w (c := d.chart k x) ∈
            (IsNormalDiag.toBranch (I := I) (X.obj k) hcomplete hconn
              x hq he).dom at hdom
  obtain ⟨hq, e, he, hclosed⟩ := hdom
  let B := IsNormalDiag.toBranch (I := I) (X.obj k) hcomplete hconn x hq he
  refine ⟨B, ?_⟩
  intro i
  have haLt : riemannianEDist I x (a i) < ENNReal.ofReal (ρ / 2) :=
    (le_max_left _ _).trans_lt (hpairs i)
  have hbLt : riemannianEDist I x (b i) < ENNReal.ofReal (ρ / 2) :=
    (le_max_right _ _).trans_lt (hpairs i)
  have hhalfChart :
      ENNReal.ofReal (ρ / 2) < ENNReal.ofReal (d.chart k x).radius :=
    (ENNReal.ofReal_lt_ofReal_iff (d.chart k x).radius_pos).2 hρChart
  have haFin : riemannianEDist I x (a i) ≠ ⊤ :=
    ne_of_lt (haLt.trans ENNReal.ofReal_lt_top)
  have hbFin : riemannianEDist I x (b i) ≠ ⊤ :=
    ne_of_lt (hbLt.trans ENNReal.ofReal_lt_top)
  have haReal : (riemannianEDist I x (a i)).toReal < ρ / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt haFin).mp haLt
  have hbReal : (riemannianEDist I x (b i)).toReal < ρ / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hbFin).mp hbLt
  have hρ : 0 < ρ := by
    have hnonneg : 0 ≤ (riemannianEDist I x (a i)).toReal := ENNReal.toReal_nonneg
    linarith
  have haControl :=
    d.mem_image_and_norm_inv_eq_riemannian_distance k hcomplete hconn x (a i) (haLt.trans hhalfChart)
  have hbControl :=
    d.mem_image_and_norm_inv_eq_riemannian_distance k hcomplete hconn x (b i) (hbLt.trans hhalfChart)
  let wa := (d.chart k x).inv (a i)
  let wb := (d.chart k x).inv (b i)
  have hwa : ‖wa‖ < ρ := by
    rw [haControl.2]
    linarith
  have hwb : ‖wb‖ < ρ := by
    rw [hbControl.2]
    linarith
  have hwClosed : (wa, wb) ∈ Metric.closedBall (0 : E × E) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le hwa.le hwb.le
  have haDecode : (d.chart k x).hom wa = a i := by
    change (d.chart k x).hom ((d.chart k x).hom.symm (a i)) = a i
    apply (d.chart k x).hom.right_inv
    obtain ⟨z, hz, hza⟩ := haControl.1
    rw [← hza]
    exact (d.chart k x).hom.map_source ((d.chart k x).ball_subset hz)
  have hbDecode : (d.chart k x).hom wb = b i := by
    change (d.chart k x).hom ((d.chart k x).hom.symm (b i)) = b i
    apply (d.chart k x).hom.right_inv
    obtain ⟨z, hz, hzb⟩ := hbControl.1
    rw [← hzb]
    exact (d.chart k x).hom.map_source ((d.chart k x).ball_subset hz)
  have hnormalPair :
      normalPair (I := I) (X.obj k) x (wa, wb) (c := d.chart k x) =
        (a i, b i) := by
    change ((d.chart k x).hom wa, (d.chart k x).hom wb) = (a i, b i)
    rw [haDecode, hbDecode]
  have hdomPair : (a i, b i) ∈ B.dom := by
    rw [← hnormalPair]
    exact hclosed (wa, wb) hwClosed
  refine ⟨hdomPair, ?_⟩
  change a i ∈ (d.chart k x).hom '' Metric.ball 0 (d.chart k x).radius
  exact haControl.1

end NormalChartData

namespace NormalRadiusProfile

theorem exists_common_dom
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hb : NormalCoordMetricBounds (I := I) X}
    (h : NormalRadiusProfile hd hb)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (R : Real) :
    ∃ (q : NNReal) (δ ρ : Real),
      0 < q ∧ 0 < δ ∧ 0 < ρ ∧ ρ ≤ δ ∧
      4 * (q : Real) < h.phaseRadius R ∧
      δ = ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ -
          PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) : NNReal) : Real) *
        ((q : Real) / 2) ∧
      ∀ k (x : (X.obj k).M),
        hd.dist k x (X.obj k).basepoint ≤ R →
        HasNormalBranchDom (I := I) (X.obj k) (hcomplete.complete k)
          (hconn k) x q δ ρ := by
  obtain ⟨q, δ, hq, hqRadius, hδ, hδeq, hall⟩ :=
    h.exists_uniform_diag hcomplete hconn R
  let ρ : Real := min δ ((q : Real) / 2)
  have hqReal : (0 : Real) < q := by exact_mod_cast hq
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    exact lt_min hδ (div_pos hqReal (by norm_num))
  have hρδ : ρ ≤ δ := by
    exact min_le_left _ _
  have hρq : ρ < (q : Real) := by
    have hhalf : (q : Real) / 2 < q := by linarith
    exact (min_le_right _ _).trans_lt hhalf
  have hqFloor : (q : Real) < h.ratio * hd.mu R := by
    have hqRadius' := hqRadius
    rw [phaseRadius] at hqRadius'
    nlinarith [h.floor_pos R]
  refine ⟨q, δ, ρ, hq, hδ, hρ, hρδ, hqRadius, hδeq, ?_⟩
  intro k x hx
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn k
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) (hcomplete.complete k)
  have hqExp : (q : Real) < expMapC2Radius (I := I) (X.obj k).metric x :=
    hqFloor.trans_le (h.floor_le_exp hx)
  have hρExp : ρ < expMapC2Radius (I := I) (X.obj k).metric x :=
    hρq.trans hqExp
  obtain ⟨e, he⟩ := hall k x hx
  change ∃ hq' : 0 < q,
    ∃ e : OpenPartialHomeomorph (E × E) (E × E),
      ∃ he : IsNormalDiag (I := I) (X.obj k) (hcomplete.complete k) (hconn k)
          x q δ e,
        ∀ w ∈ Metric.closedBall (0 : E × E) ρ,
          normalPair (I := I) (X.obj k) x w ∈
            (IsNormalDiag.toBranch (I := I) (X.obj k) (hcomplete.complete k)
              (hconn k) x hq' he).dom
  refine ⟨hq, e, he, ?_⟩
  intro w hw
  exact IsNormalDiag.pair_mem_of_closed (I := I) (X.obj k)
    (hcomplete.complete k) (hconn k) x hq he hw hqExp hρδ hρExp

end NormalRadiusProfile

namespace BoundedGeometryNormalChartData

theorem exists_common_inv
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (R : Real) :
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    let T : NNReal := N⁻¹
    ∃ (q : NNReal) (δ ρ : Real),
      0 < q ∧ 0 < δ ∧ 0 < ρ ∧ ρ ≤ δ ∧
      4 * (q : Real) < d.phaseRadius R ∧
      δ = ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ -
          PhaseFlow.phaseErr (d.phaseK (2 * q)) : NNReal) : Real) *
        ((q : Real) / 2) ∧
      N * (T - PhaseFlow.phaseErr (d.phaseK (2 * q)))⁻¹ *
          PhaseFlow.phaseErr (d.phaseK (2 * q)) < 1 / 24 ∧
      ∀ k (x : (X.obj k).M),
        hd.dist k x (X.obj k).basepoint ≤ R →
        letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
        letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
        letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
        letI : T2Space (TangentBundle I (X.obj k).M) :=
          (X.obj k).t2TangentBundle
        HasNormalBranchInv (I := I) (X.obj k) (hcomplete.complete k)
          (hconn k) x q δ ρ
          (N * (T - PhaseFlow.phaseErr (d.phaseK (2 * q)))⁻¹ *
            PhaseFlow.phaseErr (d.phaseK (2 * q)))
          (c := d.chart k x) := by
  let N0 : NNReal :=
    ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊
  let T0 : NNReal := N0⁻¹
  obtain ⟨q, δ, hq, hqRadius, hδ, hδeq, hinvErr, hall⟩ :=
    d.exists_diag_inv hcomplete hconn R
  let ρ : Real := min δ ((q : Real) / 2)
  have hqReal : (0 : Real) < q := by exact_mod_cast hq
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    exact lt_min hδ (div_pos hqReal (by norm_num))
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρq : ρ < (q : Real) := by
    exact (min_le_right _ _).trans_lt (by linarith)
  refine ⟨q, δ, ρ, hq, hδ, hρ, hρδ, hqRadius, hδeq, hinvErr, ?_⟩
  intro k x hx
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn k
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) (hcomplete.complete k)
  have hphaseChart :
      d.phaseRadius R ≤ (d.chart k x).radius / 4 := by
    rw [phaseRadius, d.radius_eq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hd.mu_antitone hx) d.ratio_pos.le)
      (by norm_num)
  have hqChart : (q : Real) < (d.chart k x).radius := by
    have hrPos := (d.chart k x).radius_pos
    nlinarith [hqRadius, hphaseChart]
  have hρChart : ρ < (d.chart k x).radius := hρq.trans hqChart
  obtain ⟨e, he, hfence, hinvApprox⟩ := hall k x hx
  change ∃ (hq' : 0 < q) (e : OpenPartialHomeomorph (E × E) (E × E)),
    ∃ he : IsNormalDiag (I := I) (X.obj k) (hcomplete.complete k)
        (hconn k) x q δ e (c := d.chart k x),
      NormalDiagFence (I := I) (X.obj k) x q e (c := d.chart k x) ∧
      ApproximatesLinearOn
        (e.symm : E × E → E × E)
        ((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))
        e.target
        (N0 * (T0 - PhaseFlow.phaseErr (d.phaseK (2 * q)))⁻¹ *
          PhaseFlow.phaseErr (d.phaseK (2 * q))) ∧
      ∀ w ∈ Metric.closedBall (0 : E × E) ρ,
        normalPair (I := I) (X.obj k) x w (c := d.chart k x) ∈
          (IsNormalDiag.toBranch (I := I) (X.obj k) (hcomplete.complete k)
            (hconn k) x hq' he).dom
  refine ⟨hq, e, he, hfence, hinvApprox, ?_⟩
  intro w hw
  exact IsNormalDiag.pair_mem_of_closed (I := I) (X.obj k)
    (hcomplete.complete k) (hconn k) x hq he hw hqChart hρδ hρChart

theorem exists_common_dom
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (R : Real) :
    ∃ (q : NNReal) (δ ρ : Real),
      0 < q ∧ 0 < δ ∧ 0 < ρ ∧ ρ ≤ δ ∧
      4 * (q : Real) < d.phaseRadius R ∧
      δ = ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ -
          PhaseFlow.phaseErr (d.phaseK (2 * q)) : NNReal) : Real) *
        ((q : Real) / 2) ∧
      ∀ k (x : (X.obj k).M),
        hd.dist k x (X.obj k).basepoint ≤ R →
        letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
        letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
        letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
        letI : T2Space (TangentBundle I (X.obj k).M) :=
          (X.obj k).t2TangentBundle
        HasNormalBranchDom (I := I) (X.obj k) (hcomplete.complete k)
          (hconn k) x q δ ρ (d.chart k x) := by
  let N0 : NNReal :=
    ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊
  let T0 : NNReal := N0⁻¹
  obtain ⟨q, δ, ρ, hq, hδ, hρ, hρδ, hqRadius, hδeq, _hinvErr, hall⟩ :=
    d.exists_common_inv hcomplete hconn R
  refine ⟨q, δ, ρ, hq, hδ, hρ, hρδ, hqRadius, hδeq, ?_⟩
  intro k x hx
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn k
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M => TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) (hcomplete.complete k)
  have hInv := hall k x hx
  change ∃ (hq' : 0 < q) (e : OpenPartialHomeomorph (E × E) (E × E)),
    ∃ he : IsNormalDiag (I := I) (X.obj k) (hcomplete.complete k) (hconn k)
        x q δ e (c := d.chart k x),
      NormalDiagFence (I := I) (X.obj k) x q e (c := d.chart k x) ∧
      ApproximatesLinearOn
        (e.symm : E × E → E × E)
        ((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))
        e.target
        (N0 * (T0 - PhaseFlow.phaseErr (d.phaseK (2 * q)))⁻¹ *
          PhaseFlow.phaseErr (d.phaseK (2 * q))) ∧
      ∀ w ∈ Metric.closedBall (0 : E × E) ρ,
        normalPair (I := I) (X.obj k) x w (c := d.chart k x) ∈
          (IsNormalDiag.toBranch (I := I) (X.obj k) (hcomplete.complete k)
            (hconn k) x hq' he).dom at hInv
  obtain ⟨hq', e, he, _hfence, _hinvApprox, hclosed⟩ := hInv
  change ∃ hq' : 0 < q,
    ∃ e : OpenPartialHomeomorph (E × E) (E × E),
      ∃ he : IsNormalDiag (I := I) (X.obj k) (hcomplete.complete k) (hconn k)
          x q δ e (c := d.chart k x),
        ∀ w ∈ Metric.closedBall (0 : E × E) ρ,
          normalPair (I := I) (X.obj k) x w (c := d.chart k x) ∈
            (IsNormalDiag.toBranch (I := I) (X.obj k) (hcomplete.complete k)
              (hconn k) x hq' he).dom
  exact ⟨hq', e, he, hclosed⟩

end BoundedGeometryNormalChartData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DiagonalInverse/Branch.lean ======
