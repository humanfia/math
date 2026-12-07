-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Pullback.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/BallSystem/Estimates.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.DistanceControl
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Arity
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Flat
import Submission.DG.Geometry.Metric.Convergence.Metric.UniformEquivalence
import Submission.DG.Geometry.Metric.Pullback.PartialDiffeomorph.Basic
import Submission.DG.Geometry.Metric.Pullback.CovariantDerivative
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Norm.Comparison
import Submission.DG.Geometry.Compactness.CheegerGromov.Limit.Metric.BallSystem.Basic
import Submission.DG.Geometry.Metric.Convergence.Metric.Compactness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Pullback.lean ======
section


open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Set Topology TopologicalSpace
open scoped Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N]
variable {P : Type u} [TopologicalSpace P] [ChartedSpace H P]
  [IsManifold I ∞ P] [T2Space P]

theorem pullback_metric_cov_deriv_norm_eq
    (Φ : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    {K : Set M} (U : Opens M) (hU : (U : Set M) ⊆ Φ.source)
    (hUK : (U : Set M) ⊆ K)
    (gRef : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I N)
    {ε : ℝ} {p : ℕ}
    (D : MapMetricApproximationOn (I := I) K ε p (Φ : M → N) gRef g)
    (q : ℕ) (x : U) :
    metricCovDerivNorm (I := I) q (PartialDiffeomorph.pullbackMetricOn Φ U hU g)
        (gRef.restrictOpen (I := I) U) x =
      tensor02CovDerivNormWith (I := I) q D.pullback gRef gRef (x : M) := by
  let hB := PartialDiffeomorph.pullbackMetricOn Φ U hU g
  have hbase : ∀ (y : U) (slots : Fin 2 → TangentSpace I y),
      Tensor0SBundle.metricTensorField (I := I) hB y slots =
        D.pullback (y : M) slots := by
    intro y slots
    rw [Tensor0SBundle.metricTensorField_apply, PartialDiffeomorph.pullbackMetricOn_inner]
    exact (D.pullback_apply (y : M) (hUK y.2) slots).symm
  have htower := covDerivOfField_restrictOpen (I := I) gRef U
    (Tensor0SBundle.metricTensorField (I := I) hB) D.pullback hbase q x
  have hT : metricCovDeriv (I := I) hB (gRef.restrictOpen (I := I) U) q x =
      covDerivOfField (I := I) gRef D.pullback q (x : M) := by
    rw [metricCovDeriv_eq_covDerivOfField]
    exact ContinuousMultilinearMap.ext htower
  unfold metricCovDerivNorm tensor02CovDerivNormWith
  rw [tensor02_cov_deriv_eq_cov_deriv_of_field, hT]
  congr 1
  exact DifferentialGeometry.Tensor0SBundle.normSq0S_restrictOpen_apply (I := I) gRef U (q + 2) x _

theorem pullback_metric_cov_deriv_norm_le
    (Φ : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    {K : Set M} (U : Opens M) (hU : (U : Set M) ⊆ Φ.source)
    (hUK : (U : Set M) ⊆ K)
    (gRef : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I N)
    {ε : ℝ} {p q : ℕ}
    (D : MapMetricApproximationOn (I := I) K ε p (Φ : M → N) gRef g)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (x : U) :
    metricCovDerivNorm (I := I) q (PartialDiffeomorph.pullbackMetricOn Φ U hU g)
      (gRef.restrictOpen (I := I) U) x ≤ ε := by
  rw [pullback_metric_cov_deriv_norm_eq Φ U hU hUK gRef g D q x]
  exact D.cov_deriv_small q hq1 hqp (x : M) (hUK x.2)

theorem trans_pullback_metric_cov_deriv_norm_le
    (Φ : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    (Θ : PartialDiffeomorph I I N P (∞ : WithTop ℕ∞))
    {K : Set N} (U : Opens M) (hU : (U : Set M) ⊆ Φ.source)
    (hnext : (Φ : M → N) '' (U : Set M) ⊆ Θ.source)
    (hUK : (Φ : M → N) '' (U : Set M) ⊆ K)
    (gMid : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric I P)
    {ε : ℝ} {p q : ℕ}
    (D : MapMetricApproximationOn (I := I) K ε p (Θ : N → P) gMid g)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (x : U) :
    metricCovDerivNorm (I := I) q
        (PartialDiffeomorph.pullbackMetricOn
          (_root_.PartialDiffeomorph.trans (I := I) Φ Θ) U
          (PartialDiffeomorph.subset_trans_source Φ Θ U hU hnext) g)
        (PartialDiffeomorph.pullbackMetricOn Φ U hU gMid) x ≤ ε := by
  rw [PartialDiffeomorph.pullbackMetricOn_trans]
  · let W : Opens N :=
      ⟨(Φ : M → N) '' (U : Set M), image_opens_isOpen Φ hU⟩
    let F : Diffeomorph I I U W (∞ : WithTop ℕ∞) :=
      PartialDiffeomorph.toOpensDiffeo Φ hU
    change metricCovDerivNorm (I := I) q
        (Diffeomorph.pullbackMetric (I := I)
          (PartialDiffeomorph.pullbackMetricOn Θ W hnext g) F)
        (Diffeomorph.pullbackMetric (I := I) (gMid.restrictOpen (I := I) W) F) x ≤ ε
    rw [metricCovDerivNorm_pullback (I := I)]
    exact pullback_metric_cov_deriv_norm_le Θ W hnext hUK gMid g D hq1 hqp (F x)

theorem pullback_metric_inner_lower
    (Φ : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    {K : Set M} (U : Opens M) (hU : (U : Set M) ⊆ Φ.source)
    (hUK : (U : Set M) ⊆ K)
    (gRef : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I N)
    {ε : ℝ} {p : ℕ}
    (D : MapMetricApproximationOn (I := I) K ε p (Φ : M → N) gRef g)
    (x : U) (v : TangentSpace I x) :
    (1 - ε) * (gRef.restrictOpen (I := I) U).inner x v v ≤
      (PartialDiffeomorph.pullbackMetricOn Φ U hU g).inner x v v := by
  let vM : TangentSpace I (x : M) := (v : E)
  calc
    (1 - ε) * (gRef.restrictOpen (I := I) U).inner x v v =
        (1 - ε) * gRef.inner (x : M) vM vM := rfl
    _ ≤ D.pullback (x : M) (fun _ => vM) :=
      (tensor_apply_bounds_of_metricTensorErrorNorm_le
        D.pullback gRef (D.c0_small (x : M) (hUK x.2)) vM).1
    _ = (PartialDiffeomorph.pullbackMetricOn Φ U hU g).inner x v v := by
      with_unfolding_all
        rw [D.pullback_apply (x : M) (hUK x.2),
          PartialDiffeomorph.pullbackMetricOn_inner]

theorem pullback_metric_inner_upper
    (Φ : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    {K : Set M} (U : Opens M) (hU : (U : Set M) ⊆ Φ.source)
    (hUK : (U : Set M) ⊆ K)
    (gRef : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I N)
    {ε : ℝ} {p : ℕ}
    (D : MapMetricApproximationOn (I := I) K ε p (Φ : M → N) gRef g)
    (x : U) (v : TangentSpace I x) :
    (PartialDiffeomorph.pullbackMetricOn Φ U hU g).inner x v v ≤
      (1 + ε) * (gRef.restrictOpen (I := I) U).inner x v v := by
  let vM : TangentSpace I (x : M) := (v : E)
  calc
    (PartialDiffeomorph.pullbackMetricOn Φ U hU g).inner x v v =
        D.pullback (x : M) (fun _ => vM) := by
      with_unfolding_all
        rw [D.pullback_apply (x : M) (hUK x.2),
          PartialDiffeomorph.pullbackMetricOn_inner]
    _ ≤ (1 + ε) * gRef.inner (x : M) vM vM :=
      (tensor_apply_bounds_of_metricTensorErrorNorm_le (I := I)
        D.pullback gRef (D.c0_small (x : M) (hUK x.2)) vM).2
    _ = (1 + ε) * (gRef.restrictOpen (I := I) U).inner x v v := rfl

theorem pullback_metric_zero_cov_deriv_norm_le
    (Φ : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    {K : Set M} (U : Opens M) (hU : (U : Set M) ⊆ Φ.source)
    (hUK : (U : Set M) ⊆ K)
    (gRef : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I N)
    {ε : ℝ} {p : ℕ}
    (D : MapMetricApproximationOn (I := I) K ε p (Φ : M → N) gRef g)
    (hε : ε ≤ 1 / 2) (x : U) :
    metricCovDerivNorm (I := I) 0 (PartialDiffeomorph.pullbackMetricOn Φ U hU g)
        (gRef.restrictOpen (I := I) U) x ≤
      2 * Real.sqrt (Module.finrank ℝ E : ℝ) := by
  apply covNorm0_le (I := I) (PartialDiffeomorph.pullbackMetricOn Φ U hU g)
    (gRef.restrictOpen (I := I) U) x (C := 2) (by norm_num)
  intro v
  have hl := pullback_metric_inner_lower Φ U hU hUK gRef g D x v
  have hu := pullback_metric_inner_upper Φ U hU hUK gRef g D x v
  have hnn : 0 ≤ (gRef.restrictOpen (I := I) U).inner x v v :=
    metric_inner_self_nonneg (I := I) (gRef.restrictOpen (I := I) U) x v
  constructor
  · have hu' : (PartialDiffeomorph.pullbackMetricOn Φ U hU g).inner x v v ≤
        (3 / 2 : ℝ) * (gRef.restrictOpen (I := I) U).inner x v v := by
      nlinarith
    calc
      (2 : ℝ)⁻¹ * (PartialDiffeomorph.pullbackMetricOn Φ U hU g).inner x v v =
          (1 / 2 : ℝ) * (PartialDiffeomorph.pullbackMetricOn Φ U hU g).inner x v v := by
            norm_num
      _ ≤ (1 / 2 : ℝ) * ((3 / 2 : ℝ) *
          (gRef.restrictOpen (I := I) U).inner x v v) :=
        mul_le_mul_of_nonneg_left hu' (by norm_num)
      _ ≤ (gRef.restrictOpen (I := I) U).inner x v v := by nlinarith
  · nlinarith

theorem trans_pullback_metric_zero_cov_deriv_norm_le
    (Φ : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    (Θ : PartialDiffeomorph I I N P (∞ : WithTop ℕ∞))
    {K : Set N} (U : Opens M) (hU : (U : Set M) ⊆ Φ.source)
    (hnext : (Φ : M → N) '' (U : Set M) ⊆ Θ.source)
    (hUK : (Φ : M → N) '' (U : Set M) ⊆ K)
    (gMid : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric I P)
    {ε : ℝ} {p : ℕ}
    (D : MapMetricApproximationOn (I := I) K ε p (Θ : N → P) gMid g)
    (hε : ε ≤ 1 / 2) (x : U) :
    metricCovDerivNorm (I := I) 0
        (PartialDiffeomorph.pullbackMetricOn
          (_root_.PartialDiffeomorph.trans (I := I) Φ Θ) U
          (PartialDiffeomorph.subset_trans_source Φ Θ U hU hnext) g)
        (PartialDiffeomorph.pullbackMetricOn Φ U hU gMid) x ≤
      2 * Real.sqrt (Module.finrank ℝ E : ℝ) := by
  rw [PartialDiffeomorph.pullbackMetricOn_trans]
  · let W : Opens N :=
      ⟨(Φ : M → N) '' (U : Set M), image_opens_isOpen Φ hU⟩
    let F : Diffeomorph I I U W (∞ : WithTop ℕ∞) :=
      PartialDiffeomorph.toOpensDiffeo Φ hU
    change metricCovDerivNorm (I := I) 0
        (Diffeomorph.pullbackMetric (I := I)
          (PartialDiffeomorph.pullbackMetricOn Θ W hnext g) F)
        (Diffeomorph.pullbackMetric (I := I) (gMid.restrictOpen (I := I) W) F) x ≤ _
    rw [metricCovDerivNorm_pullback (I := I)]
    exact pullback_metric_zero_cov_deriv_norm_le Θ W hnext hUK gMid g D hε (F x)

theorem pullback_metric_deriv_norm_le
    (Φ : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    {K : Set M} (U : Opens M) (hU : (U : Set M) ⊆ Φ.source)
    (hUK : (U : Set M) ⊆ K)
    (gRef : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I N)
    {ε : ℝ} {p q : ℕ}
    (D : MapMetricApproximationOn (I := I) K ε p (Φ : M → N) gRef g)
    (hqp : q ≤ p) (x : U) :
    metricDerivNorm (I := I) q (PartialDiffeomorph.pullbackMetricOn Φ U hU g)
      (gRef.restrictOpen (I := I) U) (gRef.restrictOpen (I := I) U) x ≤ ε := by
  let hB := PartialDiffeomorph.pullbackMetricOn Φ U hU g
  let gU := gRef.restrictOpen (I := I) U
  by_cases hq0 : q = 0
  · subst q
    have hpb : Tensor0SBundle.metricTensorField (I := I) hB x = D.pullback (x : M) := by
      apply ContinuousMultilinearMap.ext
      intro slots
      let slotsM : Fin 2 → TangentSpace I (x : M) := fun i => (slots i : E)
      change hB.inner x (slots 0) (slots 1) = D.pullback (x : M) slotsM
      with_unfolding_all
        rw [PartialDiffeomorph.pullbackMetricOn_inner]
      exact (D.pullback_apply (x : M) (hUK x.2) slotsM).symm
    have href : Tensor0SBundle.metricTensorField (I := I) gU x =
        Tensor0SBundle.metricTensorField (I := I) gRef (x : M) := by
      apply ContinuousMultilinearMap.ext
      intro slots
      change gU.inner x (slots 0) (slots 1) =
        gRef.inner (x : M) (slots 0) (slots 1)
      rfl
    unfold metricDerivNorm metricDiffCovDerivAt
    change Real.sqrt (Tensor0SBundle.normSq0S (I := I) gU x 2
      (Tensor0SBundle.metricTensorField (I := I) hB x -
        Tensor0SBundle.metricTensorField (I := I) gU x)) ≤ ε
    rw [hpb, href, DifferentialGeometry.Tensor0SBundle.normSq0S_restrictOpen_apply (I := I)]
    exact D.c0_small (x : M) (hUK x.2)
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    have hzero : metricCovDeriv (I := I) gU gU q x = 0 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
      rw [metricCovDeriv_eq_covDerivOfField, covDerivOfField_eq_iterCov,
        iterCov_metric_zero]
      exact DFunLike.congr_fun (MultilinearSection.domDomCongr_zero
        (IB := I) (F := E) (n := (∞ : WithTop ℕ∞)) (acEquiv r.succ)) x
    unfold metricDerivNorm metricDiffCovDerivAt
    rw [hzero, sub_zero]
    exact pullback_metric_cov_deriv_norm_le Φ U hU hUK gRef g D hq1 hqp x

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Pullback.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/BallSystem/Estimates.lean ======
section


open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff BigOperators
open Set Topology TopologicalSpace

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable [I.Boundaryless]
variable {M : ℕ → Type u} [∀ j, MetricSpace (M j)] [∀ j, ChartedSpace H (M j)]
  [∀ j, IsManifold I ∞ (M j)] [∀ j, SigmaCompactSpace (M j)] [∀ j, T2Space (M j)]

section ApproxData

open Bundle

variable [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
variable [∀ j, IsRiemannianManifold I (M j)]
variable [NeZero (Module.finrank ℝ E)]

omit [NeZero (Module.finrank ℝ E)] in
omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] [I.Boundaryless] in
theorem chain_prefix_metric_cov_deriv_norm_le
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    {j a b : ℕ} {K : Set (M (j + a))} (U : Opens (M j))
    (hpre : (U : Set (M j)) ⊆ (chainComp (I := I) (Mf := M) Ψ j a).source)
    (hnext : (chainComp (I := I) (Mf := M) Ψ j a : M j → M (j + a)) ''
      (U : Set (M j)) ⊆ (chainComp (I := I) (Mf := M) Ψ (j + a) b).source)
    (hUK : (chainComp (I := I) (Mf := M) Ψ j a : M j → M (j + a)) ''
      (U : Set (M j)) ⊆ K)
    (hfull : (U : Set (M j)) ⊆ (chainCompAssoc (I := I) (Mf := M) Ψ j a b).source)
    (gMid : SmoothRiemannianMetric I (M (j + a)))
    (g : SmoothRiemannianMetric I (M ((j + a) + b)))
    {ε : ℝ} {p q : ℕ}
    (D : MapMetricApproximationOn (I := I) K ε p
      (chainComp (I := I) (Mf := M) Ψ (j + a) b : M (j + a) → M ((j + a) + b))
      gMid g)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (x : U) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    metricCovDerivNorm (I := I) q
        (PartialDiffeomorph.pullbackMetricOn (chainCompAssoc (I := I) (Mf := M) Ψ j a b) U hfull g)
        (PartialDiffeomorph.pullbackMetricOn (chainComp (I := I) (Mf := M) Ψ j a) U hpre gMid) x ≤ ε := by
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let Φ := chainComp (I := I) (Mf := M) Ψ j a
  let Θ := chainComp (I := I) (Mf := M) Ψ (j + a) b
  let A := chainCompAssoc (I := I) (Mf := M) Ψ j a b
  have htrans : (U : Set (M j)) ⊆ (_root_.PartialDiffeomorph.trans (I := I) Φ Θ).source :=
    PartialDiffeomorph.subset_trans_source Φ Θ U hpre hnext
  rw [PartialDiffeomorph.pullbackMetricOn_congr A (_root_.PartialDiffeomorph.trans (I := I) Φ Θ) U hfull htrans g
    (fun x _ => congrFun (chainCompAssoc_eq (I := I) (Mf := M) Ψ j a b) x)]
  exact trans_pullback_metric_cov_deriv_norm_le
    Φ Θ U hpre hnext hUK gMid g D hq1 hqp x

omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem chain_limit_metric_deriv_norm_le
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    {j : ℕ}
    (U : Opens (M j))
    (hUball : (U : Set (M j)) = Metric.ball (b j) ((2 : ℝ) ^ j))
    (hU : ∀ l, (U : Set (M j)) ⊆ (chainComp (I := I) (Mf := M) Ψ j l).source)
    {δ : ℝ} {p : ℕ}
    (D : ∀ l, PartialDiffeomorphMetricApproximation (I := I)
      (Metric.closedBall (b j) ((2 : ℝ) ^ j)) δ p
      (chainComp (I := I) (Mf := M) Ψ j l) (g j) (g (j + l)))
    (ρ : ℕ → ℕ)
    (gInf : SmoothRiemannianMetric I U)
    (hconv :
      letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
      MetricCInfConvergenceOnCompacts (I := I)
        (fun k => chainPullbackSeq (I := I) Ψ g U hU (ρ k)) gInf
        ((g j).restrictOpen (I := I) U))
    {q : ℕ} (hqp : q ≤ p) (x : U) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    metricDerivNorm (I := I) q gInf ((g j).restrictOpen (I := I) U)
      ((g j).restrictOpen (I := I) U) x ≤ δ := by
  let _ := (inferInstance : (∀ (j : ℕ), SigmaCompactSpace (M j)))
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  apply MetricCInfConvergenceOnCompacts.metric_deriv_norm_le (I := I)
    (fun k => chainPullbackSeq (I := I) Ψ g U hU (ρ k)) gInf
    ((g j).restrictOpen (I := I) U) ((g j).restrictOpen (I := I) U) hconv
  intro k
  have hUK : (U : Set (M j)) ⊆ Metric.closedBall (b j) ((2 : ℝ) ^ j) := by
    intro y hy
    rw [hUball] at hy
    exact Metric.mem_closedBall.mpr (Metric.mem_ball.mp hy).le
  simpa only [chainPullbackSeq] using
    pullback_metric_deriv_norm_le (I := I)
      (chainComp (I := I) (Mf := M) Ψ j (ρ k)) U (hU (ρ k)) hUK
      (g j) (g (j + ρ k)) (D (ρ k)).forward hqp x

omit [NeZero (Module.finrank ℝ E)] in
omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] [I.Boundaryless] in
theorem chain_prefix_metric_zero_cov_deriv_norm_le
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    {j a b : ℕ} {K : Set (M (j + a))} (U : Opens (M j))
    (hpre : (U : Set (M j)) ⊆ (chainComp (I := I) (Mf := M) Ψ j a).source)
    (hnext : (chainComp (I := I) (Mf := M) Ψ j a : M j → M (j + a)) ''
      (U : Set (M j)) ⊆ (chainComp (I := I) (Mf := M) Ψ (j + a) b).source)
    (hUK : (chainComp (I := I) (Mf := M) Ψ j a : M j → M (j + a)) ''
      (U : Set (M j)) ⊆ K)
    (hfull : (U : Set (M j)) ⊆ (chainCompAssoc (I := I) (Mf := M) Ψ j a b).source)
    (gMid : SmoothRiemannianMetric I (M (j + a)))
    (g : SmoothRiemannianMetric I (M ((j + a) + b)))
    {ε : ℝ} {p : ℕ}
    (D : MapMetricApproximationOn (I := I) K ε p
      (chainComp (I := I) (Mf := M) Ψ (j + a) b : M (j + a) → M ((j + a) + b))
      gMid g)
    (hε : ε ≤ 1 / 2) (x : U) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    metricCovDerivNorm (I := I) 0
        (PartialDiffeomorph.pullbackMetricOn (chainCompAssoc (I := I) (Mf := M) Ψ j a b) U hfull g)
        (PartialDiffeomorph.pullbackMetricOn (chainComp (I := I) (Mf := M) Ψ j a) U hpre gMid) x ≤
      2 * Real.sqrt (Module.finrank ℝ E : ℝ) := by
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let Φ := chainComp (I := I) (Mf := M) Ψ j a
  let Θ := chainComp (I := I) (Mf := M) Ψ (j + a) b
  let A := chainCompAssoc (I := I) (Mf := M) Ψ j a b
  have htrans : (U : Set (M j)) ⊆ (_root_.PartialDiffeomorph.trans (I := I) Φ Θ).source :=
    PartialDiffeomorph.subset_trans_source Φ Θ U hpre hnext
  rw [PartialDiffeomorph.pullbackMetricOn_congr A (_root_.PartialDiffeomorph.trans (I := I) Φ Θ) U hfull htrans g
    (fun x _ => congrFun (chainCompAssoc_eq (I := I) (Mf := M) Ψ j a b) x)]
  exact trans_pullback_metric_zero_cov_deriv_norm_le
    Φ Θ U hpre hnext hUK gMid g D hε x

omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)]
  [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
omit [∀ (j : ℕ), SigmaCompactSpace (M j)] in
theorem chain_pullback_metric_deriv_norm_sup_lt
    (j₀ : ℕ)
    (U : ∀ n, Opens (M (j₀ + n)))
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hU : ∀ n k, (U n : Set (M (j₀ + n))) ⊆
      (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k).source)
    (gInf : ∀ n, SmoothRiemannianMetric I (U n))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n →
        ∀ l q : ℕ, q ≤ p → ∀ x : U n,
          metricDerivNorm (I := I) q
            (chainPullbackSeq (I := I) Ψ g (U n) (hU n) l)
            (gInf n) (gInf n) x ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n →
        ∀ l : ℕ, ∀ K : Set (U n),
          metricDerivNormSupOn (I := I) K p
            (chainPullbackSeq (I := I) Ψ g (U n) (hU n) l)
            (gInf n) (gInf n) < ε := by
  intro ε hε p
  obtain ⟨n₀, hn₀⟩ := hclose (ε / 2) (by linarith) p
  refine ⟨n₀, fun n hn => ?_⟩
  intro l K
  exact lt_of_le_of_lt
    (metricDerivNormSupOn_le_of_forall (I := I) K p
      (chainPullbackSeq (I := I) Ψ g (U n) (hU n) l)
      (gInf n) (gInf n) (ε / 2) (by linarith)
      (fun q hqp x _ => hn₀ n hn l q hqp x)) (by linarith)

omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem tail_metric_deriv_norm_sup_lt
    (b : ∀ j, M j) (j₀ : ℕ)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hU : ∀ n k,
      (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n) : Set (M (j₀ + n))) ⊆
        (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k).source)
    (gInf : ∀ n, SmoothRiemannianMetric I
      (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n →
        letI : SigmaCompactSpace
            (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)) :=
          isSigmaCompact_iff_sigmaCompactSpace.mp
            (Geometry.isSigmaCompact_of_isOpen I
              (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)).isOpen)
        ∀ l q : ℕ, q ≤ p →
          ∀ x : ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n),
            metricDerivNorm (I := I) q
              (chainPullbackSeq (I := I) Ψ g
                (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)) (hU n) l)
              (gInf n) (gInf n) x ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n →
        letI : SigmaCompactSpace
            (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)) :=
          isSigmaCompact_iff_sigmaCompactSpace.mp
            (Geometry.isSigmaCompact_of_isOpen I
              (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)).isOpen)
        letI : SigmaCompactSpace (tailBallOpen b j₀ n) :=
          isSigmaCompact_iff_sigmaCompactSpace.mp
            (Geometry.isSigmaCompact_of_isOpen I (tailBallOpen b j₀ n).isOpen)
        ∀ K : Set (tailBallOpen b j₀ n),
          metricDerivNormSupOn (I := I) K p
            ((g (j₀ + n)).restrictOpen (I := I) (tailBallOpen b j₀ n))
            (tailMetric (I := I) b j₀ gInf n)
            (tailMetric (I := I) b j₀ gInf n) < ε := by
  intro ε hε p
  obtain ⟨n₀, hn₀⟩ := hclose (ε / 2) (by linarith) p
  refine ⟨n₀, fun n hn => ?_⟩
  let U := ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)
  let V := tailBallOpen b j₀ n
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let _ : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  intro K
  refine lt_of_le_of_lt
    (metricDerivNormSupOn_le_of_forall (I := I) K p
      ((g (j₀ + n)).restrictOpen (I := I) V)
      (tailMetric (I := I) b j₀ gInf n)
      (tailMetric (I := I) b j₀ gInf n) (ε / 2) (by linarith) ?_) (by linarith)
  intro q hqp x _hxK
  let inc : V → U := Opens.inclusion (tail_ball_le_large b j₀ n)
  have hbig := hn₀ n hn 0 q hqp (inc x)
  rw [chain_pullback_zero (I := I) Ψ g U (hU n)] at hbig
  calc
    metricDerivNorm (I := I) q
        ((g (j₀ + n)).restrictOpen (I := I) V)
        (tailMetric (I := I) b j₀ gInf n)
        (tailMetric (I := I) b j₀ gInf n) x =
      metricDerivNorm (I := I) q
        ((g (j₀ + n)).restrictOpen (I := I) U)
        (gInf n) (gInf n) (inc x) := by
          simpa only [U, V, inc, tailMetric,
            SmoothRiemannianMetric.restrictOpen_flat] using
            metricDerivNorm_flat (I := I) (tail_ball_le_large b j₀ n)
              ((g (j₀ + n)).restrictOpen (I := I) U) (gInf n) (gInf n) q x
    _ ≤ ε / 2 := hbig


end ApproxData

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [I.Boundaryless] in
theorem chain_ambient_map_inner_bounds
    (j₀ : ℕ) (U : ∀ n, Opens (M (j₀ + n)))
    [∀ n, Nonempty (U n)] [∀ n, SigmaCompactSpace (U n)]
    (S : SmoothSeqSystem I (fun n => U n)) (O₀ : U 0)
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (gInf : ∀ n, SmoothRiemannianMetric I (U n))
    (hgInf : S.MetricCocycle gInf) (n : ℕ) {ε : ℝ}
    (hbound : ∀ x : U n,
      metricDerivNorm (I := I) 0 ((g (j₀ + n)).restrictOpen (I := I) (U n))
        (gInf n) (gInf n) x ≤ ε) :
    let L := pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf
    let Φ := chainAmbientMaps (I := I) j₀ U S O₀ g gInf hgInf
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    ∀ x ∈ Φ.source n, ∀ v : TangentSpace I x,
      (1 - ε) * L.metric.inner x v v ≤
        (g (j₀ + n)).inner (Φ.partialDiffeomorph n x)
          (mfderiv I I (Φ.partialDiffeomorph n : L.M → M (j₀ + n)) x v)
          (mfderiv I I (Φ.partialDiffeomorph n : L.M → M (j₀ + n)) x v) ∧
      (g (j₀ + n)).inner (Φ.partialDiffeomorph n x)
          (mfderiv I I (Φ.partialDiffeomorph n : L.M → M (j₀ + n)) x v)
          (mfderiv I I (Φ.partialDiffeomorph n : L.M → M (j₀ + n)) x v) ≤
        (1 + ε) * L.metric.inner x v v := by
  let L := pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf
  let Φ := chainAmbientMaps (I := I) j₀ U S O₀ g gInf hgInf
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  dsimp only
  intro x hx v
  have hz : x ∈ Set.range (S.toSeqSystem.incl n) := hx
  have hpull := S.limitMetric_of_mem gInf hgInf n hz v v
  have hmapv : mfderiv I I (Φ.partialDiffeomorph n : L.M → M (j₀ + n)) x v =
      mfderiv I I (S.inclPartialDiffeo n) x v :=
    PartialDiffeomorph.mfderiv_liftTargetOpen (S.inclPartialDiffeo n) rfl hx v
  have hb := inner_bounds_of_metricTensorErrorNorm_le (I := I)
    ((g (j₀ + n)).restrictOpen (I := I) (U n)) (gInf n)
    (K := Set.univ) (fun y _ => hbound y)
    (Function.invFun (S.toSeqSystem.incl n) x) (Set.mem_univ _)
    (mfderiv I I (S.inclPartialDiffeo n) x v)
  change (1 - ε) * (S.limitMetric gInf hgInf).inner x v v ≤
      (g (j₀ + n)).inner (Φ.partialDiffeomorph n x)
        (mfderiv I I (Φ.partialDiffeomorph n : L.M → M (j₀ + n)) x v)
        (mfderiv I I (Φ.partialDiffeomorph n : L.M → M (j₀ + n)) x v) ∧
    (g (j₀ + n)).inner (Φ.partialDiffeomorph n x)
        (mfderiv I I (Φ.partialDiffeomorph n : L.M → M (j₀ + n)) x v)
        (mfderiv I I (Φ.partialDiffeomorph n : L.M → M (j₀ + n)) x v) ≤
      (1 + ε) * (S.limitMetric gInf hgInf).inner x v v
  rw [hpull, hmapv]
  exact hb


end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/BallSystem/Estimates.lean ======
