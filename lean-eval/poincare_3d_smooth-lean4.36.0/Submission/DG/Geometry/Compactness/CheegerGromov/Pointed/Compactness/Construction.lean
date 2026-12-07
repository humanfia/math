-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/DirectLimit/Convergence.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/CompatibleChainLimits.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/Completeness.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/Convergence.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Compactness/Construction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.Limit.DirectLimit.Defs
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Restriction
import Submission.DG.Topology.SigmaCompactOpen
import Submission.DG.Geometry.Compactness.CheegerGromov.Limit.Metric.BallSystem.Tail
import Submission.DG.Geometry.Compactness.CheegerGromov.Limit.Metric.BallSystem.Estimates
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Composition
import Submission.DG.Geometry.Compactness.CheegerGromov.Limit.DirectLimit.Completeness
import Submission.DG.Topology.FirstExit
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.Existence
import Submission.DG.Topology.Exhaustion
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Bounds
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Self
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Subsequence
import Submission.DG.Geometry.Metric.Convergence.Metric.UniformEquivalence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/DirectLimit/Convergence.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff

section

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {A : ℕ → Type u} [∀ k, TopologicalSpace (A k)] [∀ k, ChartedSpace H (A k)]
  [∀ k, IsManifold I ∞ (A k)] [∀ k, Nonempty (A k)]
  [∀ k, SigmaCompactSpace (A k)] [∀ k, T2Space (A k)]

def limitPointedRiemannianConvergence
    (S : SmoothSeqSystem I A) (O₀ : A 0)
    (gSeq gLim : ∀ k, SmoothRiemannianMetric I (A k))
    (hgLim : S.MetricCocycle gLim)
    (hstage : ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ K : Set (A k), IsCompact K →
        metricDerivNormSupOn (I := I) K p (gSeq k) (gLim k) (gLim k) < ε) :
    PointedRiemannianConverges (I := I)
      (factorSeq S O₀ gSeq) (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim) id
      (limitConvergenceMapsOf S O₀ gSeq gLim hgLim) := by
  let Φ := limitConvergenceMapsOf S O₀ gSeq gLim hgLim
  have hσsource : ∀ k : ℕ,
      letI : TopologicalSpace (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).M :=
        (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).topology
      IsSigmaCompact (Φ.source k) := by
    intro k
    let : TopologicalSpace (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).M :=
      (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).topology
    let : ChartedSpace H (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).M :=
      (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).charted
    let : SigmaCompactSpace (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).M :=
      (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).sigmaCompact
    exact Geometry.isSigmaCompact_of_isOpen I (Φ.source_open k)
  have hσtarget : ∀ k : ℕ,
      letI : TopologicalSpace ((factorSeq S O₀ gSeq).obj (id k)).M :=
        ((factorSeq S O₀ gSeq).obj (id k)).topology
      IsSigmaCompact (Φ.target k) := by
    intro k
    let : TopologicalSpace ((factorSeq S O₀ gSeq).obj (id k)).M :=
      ((factorSeq S O₀ gSeq).obj (id k)).topology
    let : ChartedSpace H ((factorSeq S O₀ gSeq).obj (id k)).M :=
      ((factorSeq S O₀ gSeq).obj (id k)).charted
    let : SigmaCompactSpace ((factorSeq S O₀ gSeq).obj (id k)).M :=
      ((factorSeq S O₀ gSeq).obj (id k)).sigmaCompact
    exact Geometry.isSigmaCompact_of_isOpen I (Φ.target_open k)
  let refMetric : ∀ k : ℕ,
      letI : TopologicalSpace (MetricSourceDomain (I := I) Φ k) :=
        metricSourceDomainTopology (I := I) Φ k
      letI : ChartedSpace H (MetricSourceDomain (I := I) Φ k) :=
        metricSourceDomainChartedSpace (I := I) Φ k
      letI : IsManifold I ∞ (MetricSourceDomain (I := I) Φ k) :=
        metric_source_domain_smooth (I := I) Φ k
      SmoothRiemannianMetric I (MetricSourceDomain (I := I) Φ k) := fun k => by
    letI : TopologicalSpace (MetricSourceDomain (I := I) Φ k) :=
      metricSourceDomainTopology (I := I) Φ k
    letI : ChartedSpace H (MetricSourceDomain (I := I) Φ k) :=
      metricSourceDomainChartedSpace (I := I) Φ k
    letI : IsManifold I ∞ (MetricSourceDomain (I := I) Φ k) :=
      metric_source_domain_smooth (I := I) Φ k
    letI : SigmaCompactSpace (MetricSourceDomain (I := I) Φ k) :=
      metric_source_domain_sigma_compact (I := I) Φ k (hσsource k)
    letI : T2Space (MetricSourceDomain (I := I) Φ k) :=
      metric_source_domain_t2 (I := I) Φ k
    exact (S.limitMetric gLim hgLim).restrictOpen (I := I) (metricSourceOpenSubset (I := I) Φ k)
  refine PointedRiemannianConverges.ofRestrictPullback (I := I)
    Φ hσsource refMetric ?_
  intro K hK p ε hε
  obtain ⟨kSource, hkSource⟩ := Φ.source_subset hK
  obtain ⟨kConvergence, hkConvergence⟩ := hstage ε hε p
  refine ⟨max kSource kConvergence, fun k hk => ?_⟩
  have hkS : kSource ≤ k := le_trans (Nat.le_max_left kSource kConvergence) hk
  have hkC : kConvergence ≤ k := le_trans (Nat.le_max_right kSource kConvergence) hk
  let : TopologicalSpace (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).M :=
    (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).topology
  let : ChartedSpace H (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).M :=
    (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).charted
  let : TopologicalSpace ((factorSeq S O₀ gSeq).obj (id k)).M :=
    ((factorSeq S O₀ gSeq).obj (id k)).topology
  let : ChartedSpace H ((factorSeq S O₀ gSeq).obj (id k)).M :=
    ((factorSeq S O₀ gSeq).obj (id k)).charted
  let : TopologicalSpace (MetricSourceDomain (I := I) Φ k) :=
    metricSourceDomainTopology (I := I) Φ k
  let : ChartedSpace H (MetricSourceDomain (I := I) Φ k) :=
    metricSourceDomainChartedSpace (I := I) Φ k
  let : T2Space (MetricSourceDomain (I := I) Φ k) :=
    metric_source_domain_t2 (I := I) Φ k
  let : IsManifold I ∞ (MetricSourceDomain (I := I) Φ k) :=
    metric_source_domain_smooth (I := I) Φ k
  let : SigmaCompactSpace (MetricSourceDomain (I := I) Φ k) :=
    metric_source_domain_sigma_compact (I := I) Φ k (hσsource k)
  let : TopologicalSpace (MetricTargetDomain (I := I) Φ k) :=
    metricTargetDomainTopology (I := I) Φ k
  let : ChartedSpace H (MetricTargetDomain (I := I) Φ k) :=
    metricTargetDomainChartedSpace (I := I) Φ k
  let : T2Space (MetricTargetDomain (I := I) Φ k) :=
    metric_target_domain_t2 (I := I) Φ k
  let : IsManifold I ∞ (MetricTargetDomain (I := I) Φ k) :=
    metric_target_domain_smooth (I := I) Φ k
  let : SigmaCompactSpace (MetricTargetDomain (I := I) Φ k) :=
    metric_target_domain_sigma_compact (I := I) Φ k (hσtarget k)
  let F := metricSourceTargetDiffeomorph (I := I) Φ k
  let targetSigma : SigmaCompactSpace (metricTargetOpenSubset (I := I) Φ k) := by
    change SigmaCompactSpace (MetricTargetDomain (I := I) Φ k)
    exact metric_target_domain_sigma_compact (I := I) Φ k (hσtarget k)
  let targetT2 : T2Space (metricTargetOpenSubset (I := I) Φ k) := by
    change T2Space (MetricTargetDomain (I := I) Φ k)
    exact metric_target_domain_t2 (I := I) Φ k
  let sourceMetric : SmoothRiemannianMetric I (MetricSourceDomain (I := I) Φ k) :=
    (S.limitMetric gLim hgLim).restrictOpen (I := I) (metricSourceOpenSubset (I := I) Φ k)
  let targetSeq : SmoothRiemannianMetric I (MetricTargetDomain (I := I) Φ k) :=
    (gSeq k).restrictOpen (I := I) (metricTargetOpenSubset (I := I) Φ k)
  let targetLim : SmoothRiemannianMetric I (MetricTargetDomain (I := I) Φ k) :=
    (gLim k).restrictOpen (I := I) (metricTargetOpenSubset (I := I) Φ k)
  have hlim : sourceMetric = Diffeomorph.pullbackMetric (I := I) targetLim F := by
    have metric_ext : ∀ (g₁ g₂ : SmoothRiemannianMetric I
        (MetricSourceDomain (I := I) Φ k)),
        (∀ (x : MetricSourceDomain (I := I) Φ k) (v w : TangentSpace I x),
          g₁.inner x v w = g₂.inner x v w) → g₁ = g₂ := by
      intro g₁ g₂ h
      obtain ⟨i₁, s₁, p₁, b₁, c₁⟩ := g₁
      obtain ⟨i₂, s₂, p₂, b₂, c₂⟩ := g₂
      have hi : i₁ = i₂ :=
        funext fun x => ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => h x v w
      subst hi
      rfl
    apply metric_ext
    intro x v w
    let inclS : MetricSourceDomain (I := I) Φ k →
        (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).M := Subtype.val
    have hsrc : sourceMetric.inner x v w =
        (S.limitMetric gLim hgLim).inner (x : (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).M)
          (mfderiv I I inclS x v) (mfderiv I I inclS x w) := by
      rw [SmoothRiemannianMetric.restrictOpen_inner,
        mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
    have htgt :
        (Diffeomorph.pullbackMetric (I := I) targetLim F).inner x v w =
          (gLim k).inner
            (F x).1
            (mfderiv I I F x v)
            (mfderiv I I F x w) := by
      dsimp only [targetLim]
      rw [Diffeomorph.pullbackMetric_inner,
        SmoothRiemannianMetric.restrictOpen_inner]
    rw [hsrc, htgt]
    rw [S.limitMetric_of_mem gLim hgLim k x.2]
    rw [metric_source_target_diffeomorph_mfderiv (I := I) Φ k x v,
      metric_source_target_diffeomorph_mfderiv (I := I) Φ k x w]
    simp only [inclS, mfderiv_subtype_val_apply]
    let z : (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).M := x
    have hFx : (F x).1 =
        Function.invFun (S.toSeqSystem.incl k) z := by
      calc
        (F x).1 = Φ.map k z :=
          metric_source_target_diffeomorph_apply (I := I) Φ k x
        _ = Function.invFun (S.toSeqSystem.incl k) z := rfl
    have hmapv : mfderiv I I (Φ.map k) z v =
        mfderiv I I (Function.invFun (S.toSeqSystem.incl k)) z v := by
      rfl
    have hmapw : mfderiv I I (Φ.map k) z w =
        mfderiv I I (Function.invFun (S.toSeqSystem.incl k)) z w := by
      rfl
    rw [hFx, hmapv, hmapw]
  change metricDerivNormSupOn (I := I)
      (metricSourceCompactSet (I := I) Φ k K) p
      (Diffeomorph.pullbackMetric (I := I) targetSeq F)
      sourceMetric sourceMetric < ε
  rw [hlim, metricDerivNormSupOn_pullback_image (I := I)]
  have hKsource : IsCompact (metricSourceCompactSet (I := I) Φ k K) :=
    metric_source_compact_set_is_compact (I := I) Φ k hK (hkSource k hkS)
  have hKtarget : IsCompact (F '' metricSourceCompactSet (I := I) Φ k K) :=
    hKsource.image F.continuous
  let stageVal : MetricTargetDomain (I := I) Φ k → A k := by
    change {x : A k // x ∈ Set.univ} → A k
    exact Subtype.val
  let stageSet : Set (A k) :=
    stageVal '' (F '' metricSourceCompactSet (I := I) Φ k K)
  have hvalCont : Continuous stageVal := by
    dsimp only [stageVal]
    exact continuous_subtype_val
  have hKstage : IsCompact stageSet := hKtarget.image hvalCont
  calc
    metricDerivNormSupOn (I := I)
        (F '' metricSourceCompactSet (I := I) Φ k K) p targetSeq targetLim targetLim =
      metricDerivNormSupOn (I := I) stageSet p (gSeq k) (gLim k) (gLim k) := by
          dsimp only [targetSeq, targetLim]
          dsimp only [stageSet, stageVal]
          exact @metricDerivNormSupOn_restrictOpen E inferInstance inferInstance
            inferInstance inferInstance H inferInstance I
            (A k) inferInstance inferInstance inferInstance inferInstance
            (gSeq k) (gLim k) (gLim k) (metricTargetOpenSubset (I := I) Φ k)
            targetSigma targetT2 (F '' metricSourceCompactSet (I := I) Φ k K) p
    _ < ε := hkConvergence k hkC stageSet hKstage

end

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/DirectLimit/Convergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/CompatibleChainLimits.lean ======
section


open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff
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


omit [I.Boundaryless] [∀ j, IsRiemannianManifold I (M j)]
  [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [NeZero (Module.finrank ℝ E)] in
omit [∀ (j : ℕ), SigmaCompactSpace (M j)] in
theorem chain_ball_source
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    {j : ℕ} {r : ℝ}
    (D0 : ∀ k, PartialDiffeomorphMetricApproximation (I := I)
      (Metric.closedBall (b j) r) (1 / 2) 0
      (chainComp (I := I) (Mf := M) Ψ j k) (g j) (g (j + k))) :
    ∀ k, (ballOpen b (fun _ => r) j : Set (M j)) ⊆
      (chainComp (I := I) (Mf := M) Ψ j k).source := by
  intro k x hx
  apply (D0 k).source_sub
  exact Metric.mem_closedBall.mpr (Metric.mem_ball.mp hx).le

omit [NeZero (Module.finrank ℝ E)] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [I.Boundaryless] in
omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] in
theorem chain_pullback_bounded_on_balls
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (radii : ℕ → ℝ)
    {j : ℕ}
    (D0 : ∀ k, PartialDiffeomorphMetricApproximation (I := I)
      (Metric.closedBall (b j) (radii j)) (1 / 2) 0
      (chainComp (I := I) (Mf := M) Ψ j k) (g j) (g (j + k)))
    (Dhi : ∀ p : ℕ, ∃ a : ℕ, 1 ≤ a ∧ ∀ c : ℕ,
      Nonempty (PartialDiffeomorphMetricApproximation (I := I)
        (Metric.closedBall (b (j + a)) (radii (j + a))) (1 / 2) p
        (chainComp (I := I) (Mf := M) Ψ (j + a) c)
        (g (j + a)) (g ((j + a) + c))))
    (himage : ∀ a : ℕ, 1 ≤ a →
      (chainComp (I := I) (Mf := M) Ψ j a : M j → M (j + a)) ''
        Metric.ball (b j) (radii j) ⊆ Metric.closedBall (b (j + a)) (radii (j + a))) :
    let U := ballOpen b radii j
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let hU := chain_ball_source (I := I) b Ψ g D0
    let gSeq := chainPullbackSeq (I := I) Ψ g U hU
    ∃ gRef : ℕ → SmoothRiemannianMetric I U,
      (∀ r q : ℕ, q ≤ r → ∀ K : Set U, IsCompact K → ∃ C : Real,
        ∀ k : ℕ, ∀ z ∈ K,
          metricCovDerivNorm (I := I) q (gSeq k) (gRef r) z ≤ C) ∧
      ∃ c : Real, 0 < c ∧ ∀ (k : ℕ) (x : U) (v : TangentSpace I x),
        c * ((g j).restrictOpen (I := I) U).inner x v v ≤ (gSeq k).inner x v v := by
  classical
  let U := ballOpen b radii j
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let hU := chain_ball_source (I := I) b Ψ g D0
  let gSeq := chainPullbackSeq (I := I) Ψ g U hU
  let a : ℕ → ℕ := fun r => (Dhi r).choose
  have ha : ∀ r, 1 ≤ a r := fun r => (Dhi r).choose_spec.1
  have htail : ∀ r c, PartialDiffeomorphMetricApproximation (I := I)
      (Metric.closedBall (b (j + a r)) (radii (j + a r))) (1 / 2) r
      (chainComp (I := I) (Mf := M) Ψ (j + a r) c)
      (g (j + a r)) (g ((j + a r) + c)) :=
    fun r c => Classical.choice ((Dhi r).choose_spec.2 c)
  let gRef : ℕ → SmoothRiemannianMetric I U := fun r => gSeq (a r)
  refine ⟨gRef, ?_, ?_⟩
  · intro r q hqr K hK
    apply cov_bdd_of_eventual (I := I) hK q gSeq (gRef r)
    refine ⟨a r, max (2 * Real.sqrt (Module.finrank ℝ E : ℝ)) (1 / 2), ?_⟩
    intro k hk z hz
    let c := k - a r
    have hdecomp : a r + c = k := by
      dsimp only [c]
      omega
    have hpre := hU (a r)
    have himg :
        (chainComp (I := I) (Mf := M) Ψ j (a r) : M j → M (j + a r)) ''
            (U : Set (M j)) ⊆
          Metric.closedBall (b (j + a r)) (radii (j + a r)) := by
      exact himage (a r) (ha r)
    have hnext :
        (chainComp (I := I) (Mf := M) Ψ j (a r) : M j → M (j + a r)) ''
            (U : Set (M j)) ⊆
          (chainComp (I := I) (Mf := M) Ψ (j + a r) c).source :=
      fun y hy => (htail r c).source_sub (himg hy)
    have hfull : (U : Set (M j)) ⊆
        (chainCompAssoc (I := I) (Mf := M) Ψ j (a r) c).source := by
      rw [chainAssoc_source]
      exact hU (a r + c)
    by_cases hq0 : q = 0
    · subst q
      have hb := chain_prefix_metric_zero_cov_deriv_norm_le (I := I) Ψ U hpre hnext himg hfull
        (g (j + a r)) (g ((j + a r) + c)) (htail r c).forward (by norm_num) z
      rw [chain_pullback_assoc (I := I) Ψ g U hfull (hU (a r + c))] at hb
      rw [hdecomp] at hb
      have hb' : metricCovDerivNorm (I := I) 0 (gSeq k) (gRef r) z ≤
          2 * Real.sqrt (Module.finrank ℝ E : ℝ) := by
        simpa only [gSeq, gRef, chainPullbackSeq,
          SmoothRiemannianMetric.restrictOpen_inner] using hb
      exact hb'.trans (le_max_left _ _)
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
      have hb := chain_prefix_metric_cov_deriv_norm_le (I := I) Ψ U hpre hnext himg hfull
        (g (j + a r)) (g ((j + a r) + c)) (htail r c).forward hq1 hqr z
      rw [chain_pullback_assoc (I := I) Ψ g U hfull (hU (a r + c))] at hb
      rw [hdecomp] at hb
      have hb' : metricCovDerivNorm (I := I) q (gSeq k) (gRef r) z ≤ 1 / 2 := by
        simpa only [gSeq, gRef, chainPullbackSeq] using hb
      exact hb'.trans (le_max_right _ _)
  · refine ⟨1 / 2, by norm_num, fun k x v => ?_⟩
    have hUK : (U : Set (M j)) ⊆ Metric.closedBall (b j) (radii j) :=
      fun y hy => Metric.mem_closedBall.mpr (Metric.mem_ball.mp hy).le
    have hb := pullback_metric_inner_lower (I := I)
      (chainComp (I := I) (Mf := M) Ψ j k) U (hU k) hUK
      (g j) (g (j + k)) (D0 k).forward x v
    norm_num at hb
    change (1 / 2 : ℝ) * (g j).inner (x : M j) v v ≤
      (PartialDiffeomorph.pullbackMetricOn (I := I)
        (chainComp (I := I) (Mf := M) Ψ j k) U (hU k) (g (j + k))).inner x v v
    exact hb

omit [NeZero (Module.finrank ℝ E)] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [I.Boundaryless] in
theorem chain_pullback_bounded
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (hbase : ∀ j, (Ψ j : M j → M (j + 1)) (b j) = b (j + 1))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hnorm : ∀ j (x : M j) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g j).inner x v v)))
    {j : ℕ}
    (D0 : ∀ k, PartialDiffeomorphMetricApproximation (I := I)
      (Metric.closedBall (b j) ((2 : ℝ) ^ j)) (1 / 2) 0
      (chainComp (I := I) (Mf := M) Ψ j k) (g j) (g (j + k)))
    (Dhi : ∀ p : ℕ, ∃ a : ℕ, 1 ≤ a ∧ ∀ c : ℕ,
      Nonempty (PartialDiffeomorphMetricApproximation (I := I)
        (Metric.closedBall (b (j + a)) ((2 : ℝ) ^ (j + a))) (1 / 2) p
        (chainComp (I := I) (Mf := M) Ψ (j + a) c)
        (g (j + a)) (g ((j + a) + c)))) :
    let U := ballOpen b (fun n => (2 : ℝ) ^ n) j
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let hU := chain_ball_source (I := I) b Ψ g D0
    let gSeq := chainPullbackSeq (I := I) Ψ g U hU
    ∃ gRef : ℕ → SmoothRiemannianMetric I U,
      (∀ r q : ℕ, q ≤ r → ∀ K : Set U, IsCompact K → ∃ C : Real,
        ∀ k : ℕ, ∀ z ∈ K,
          metricCovDerivNorm (I := I) q (gSeq k) (gRef r) z ≤ C) ∧
      ∃ c : Real, 0 < c ∧ ∀ (k : ℕ) (x : U) (v : TangentSpace I x),
        c * ((g j).restrictOpen (I := I) U).inner x v v ≤ (gSeq k).inner x v v := by
  apply chain_pullback_bounded_on_balls b Ψ g (fun n => (2 : ℝ) ^ n) D0 Dhi
  intro a ha
  simpa only [ballOpen, Opens.coe_mk] using
    chain_image_ball (I := I) b Ψ hbase g hnorm ha (D0 a)

omit [NeZero (Module.finrank ℝ E)] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_chain_pullback_metric_limit
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (hbase : ∀ j, (Ψ j : M j → M (j + 1)) (b j) = b (j + 1))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hnorm : ∀ j (x : M j) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g j).inner x v v)))
    {j : ℕ}
    (D0 : ∀ k, PartialDiffeomorphMetricApproximation (I := I)
      (Metric.closedBall (b j) ((2 : ℝ) ^ j)) (1 / 2) 0
      (chainComp (I := I) (Mf := M) Ψ j k) (g j) (g (j + k)))
    (Dhi : ∀ p : ℕ, ∃ a : ℕ, 1 ≤ a ∧ ∀ c : ℕ,
      Nonempty (PartialDiffeomorphMetricApproximation (I := I)
        (Metric.closedBall (b (j + a)) ((2 : ℝ) ^ (j + a))) (1 / 2) p
        (chainComp (I := I) (Mf := M) Ψ (j + a) c)
        (g (j + a)) (g ((j + a) + c)))) :
    let U := ballOpen b (fun n => (2 : ℝ) ^ n) j
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let hU := chain_ball_source (I := I) b Ψ g D0
    let gSeq := chainPullbackSeq (I := I) Ψ g U hU
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ gInf : SmoothRiemannianMetric I U,
      MetricCInfConvergenceOnCompacts (I := I) (fun k => gSeq (φ k)) gInf
        ((g j).restrictOpen (I := I) U) := by
  classical
  let U := ballOpen b (fun n => (2 : ℝ) ^ n) j
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let hU := chain_ball_source (I := I) b Ψ g D0
  let gSeq := chainPullbackSeq (I := I) Ψ g U hU
  obtain ⟨gRef, hbdd, hlow⟩ :=
    chain_pullback_bounded (I := I) b Ψ hbase g hnorm D0 Dhi
  exact metricCInf_refs (I := I) (ball_open_nonempty b (fun n => (2 : ℝ) ^ n) j (by positivity))
    ((g j).restrictOpen (I := I) U) gRef gSeq hbdd hlow

omit [I.Boundaryless] [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] [NeZero (Module.finrank ℝ E)] in
omit [∀ (j : ℕ), SigmaCompactSpace (M j)] in
theorem exists_chain_metric_approximations
    (b : ∀ j, M j) {r : ℕ → ℝ}
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hdata : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ p : ℕ, ∃ j₀ : ℕ,
      ∀ j : ℕ, j₀ ≤ j → ∀ l : ℕ,
        Nonempty (PartialDiffeomorphMetricApproximation (I := I)
          (Metric.closedBall (b j) (r j)) δ p
          (chainComp (I := I) (Mf := M) Ψ j l) (g j) (g (j + l)))) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧ ∀ j : ℕ, j₀ ≤ j →
      ∃ _D0 : ∀ k, PartialDiffeomorphMetricApproximation (I := I)
          (Metric.closedBall (b j) (r j)) (1 / 2) 0
          (chainComp (I := I) (Mf := M) Ψ j k) (g j) (g (j + k)),
        ∀ p : ℕ, ∃ a : ℕ, 1 ≤ a ∧ ∀ c : ℕ,
          Nonempty (PartialDiffeomorphMetricApproximation (I := I)
            (Metric.closedBall (b (j + a)) (r (j + a))) (1 / 2) p
            (chainComp (I := I) (Mf := M) Ψ (j + a) c)
            (g (j + a)) (g ((j + a) + c))) := by
  classical
  let hzero := hdata (1 / 2) (by norm_num) (by norm_num) 0
  let jbase := Classical.choose hzero
  have hjbase := Classical.choose_spec hzero
  let j₀ := max 1 jbase
  refine ⟨j₀, le_max_left _ _, fun j hj => ?_⟩
  let D0 : ∀ k, PartialDiffeomorphMetricApproximation (I := I)
      (Metric.closedBall (b j) (r j)) (1 / 2) 0
      (chainComp (I := I) (Mf := M) Ψ j k) (g j) (g (j + k)) :=
    fun k => Classical.choice (hjbase j (le_trans (le_max_right 1 jbase) hj) k)
  refine ⟨D0, fun p => ?_⟩
  let hp := hdata (1 / 2) (by norm_num) (by norm_num) p
  let jp := Classical.choose hp
  have hjp := Classical.choose_spec hp
  let a := max 1 (jp - j)
  refine ⟨a, le_max_left _ _, fun c => ?_⟩
  apply hjp (j + a) (by
    dsimp only [a]
    omega) c

omit [NeZero (Module.finrank ℝ E)] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] in
theorem exists_chain_pullback_metric_limits_on_balls
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (r : ℕ → ℝ) (hr : ∀ j, 0 < r j)
    (hdata : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ p : ℕ, ∃ j₀ : ℕ,
      ∀ j : ℕ, j₀ ≤ j → ∀ l : ℕ,
        Nonempty (PartialDiffeomorphMetricApproximation (I := I)
          (Metric.closedBall (b j) (r j)) δ p
          (chainComp (I := I) (Mf := M) Ψ j l) (g j) (g (j + l))))
    (himages : ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ a : ℕ, 1 ≤ a →
      (chainComp (I := I) (Mf := M) Ψ j a : M j → M (j + a)) ''
        Metric.ball (b j) (r j) ⊆ Metric.ball (b (j + a)) (r (j + a))) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧
      let U : ∀ n, Opens (M (j₀ + n)) :=
        fun n => ballOpen b r (j₀ + n)
      ∃ _D₀ : ∀ n k, PartialDiffeomorphMetricApproximation (I := I)
          (Metric.closedBall (b (j₀ + n)) (r (j₀ + n))) (1 / 2) 0
          (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k)
          (g (j₀ + n)) (g ((j₀ + n) + k)),
        ∃ hU : ∀ n k, (U n : Set (M (j₀ + n))) ⊆
          (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k).source,
        (∀ n,
            (chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1 :
              M (j₀ + n) → M (j₀ + (n + 1))) '' (U n : Set (M (j₀ + n))) ⊆
              (U (n + 1) : Set (M (j₀ + (n + 1)))) ) ∧
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∃ gInf : ∀ n, SmoothRiemannianMetric I (U n),
            ∀ n,
              letI : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
                (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
              MetricCInfConvergenceOnCompacts (I := I)
                (fun k => chainPullbackSeq (I := I) Ψ g (U n) (hU n)
                  (φ k - (j₀ + n)))
                (gInf n) ((g (j₀ + n)).restrictOpen (I := I) (U n)) := by
  classical
  obtain ⟨J, hJ⟩ := himages
  obtain ⟨jbase, hjbase, hpacks⟩ :=
    exists_chain_metric_approximations (I := I) b Ψ g hdata
  let j₀ : ℕ := max jbase J
  have hj₀ : 1 ≤ j₀ := hjbase.trans (le_max_left _ _)
  let U : ∀ n, Opens (M (j₀ + n)) :=
    fun n => ballOpen b r (j₀ + n)
  have hpacks' : ∀ n,
      ∃ D0 : ∀ k, PartialDiffeomorphMetricApproximation (I := I)
          (Metric.closedBall (b (j₀ + n)) (r (j₀ + n))) (1 / 2) 0
          (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k)
          (g (j₀ + n)) (g ((j₀ + n) + k)),
        ∀ p : ℕ, ∃ a : ℕ, 1 ≤ a ∧ ∀ c : ℕ,
          Nonempty (PartialDiffeomorphMetricApproximation (I := I)
            (Metric.closedBall (b ((j₀ + n) + a)) (r ((j₀ + n) + a))) (1 / 2) p
            (chainComp (I := I) (Mf := M) Ψ ((j₀ + n) + a) c)
            (g ((j₀ + n) + a)) (g (((j₀ + n) + a) + c))) :=
    fun n => hpacks (j₀ + n) ((le_max_left _ _).trans (Nat.le_add_right j₀ n))
  choose D0 Dhi using hpacks'
  let hU : ∀ n k, (U n : Set (M (j₀ + n))) ⊆
      (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k).source :=
    fun n => chain_ball_source (I := I) b Ψ g (D0 n)
  let hmap : ∀ n,
      (chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1 :
        M (j₀ + n) → M (j₀ + (n + 1))) '' (U n : Set (M (j₀ + n))) ⊆
        (U (n + 1) : Set (M (j₀ + (n + 1))) ) := fun n => by
    intro y hy
    change y ∈ Metric.ball (b ((j₀ + n) + 1)) (r ((j₀ + n) + 1))
    exact hJ (j₀ + n) ((le_max_right _ _).trans (Nat.le_add_right j₀ n)) 1 le_rfl hy
  let gSeq : ∀ n, ℕ → SmoothRiemannianMetric I (U n) :=
    fun n => chainPullbackSeq (I := I) Ψ g (U n) (hU n)
  let P : ℕ → (ℕ → ℕ) → Prop := fun n ξ =>
    letI : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
    ∃ gInf : SmoothRiemannianMetric I (U n),
      MetricCInfConvergenceOnCompacts (I := I)
        (fun k => gSeq n (ξ k - (j₀ + n))) gInf
        ((g (j₀ + n)).restrictOpen (I := I) (U n))
  have metric_subseq : ∀ {N : Type u} [TopologicalSpace N] [ChartedSpace H N]
      [T2Space N] [IsManifold I ∞ N] [SigmaCompactSpace N]
      {gS : ℕ → SmoothRiemannianMetric I N} {gLim gBase : SmoothRiemannianMetric I N},
      MetricCInfConvergenceOnCompacts (I := I) gS gLim gBase →
      ∀ {ρ : ℕ → ℕ}, StrictMono ρ →
        MetricCInfConvergenceOnCompacts (I := I) (fun k => gS (ρ k)) gLim gBase := by
    intro N _ _ _ _ _ gS gLim gBase hconv ρ hρ K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := hconv K hK p ε hε
    exact ⟨k₀, fun k hk => hk₀ (ρ k) (le_trans hk hρ.le_apply)⟩
  have metric_of_tail : ∀ {N : Type u} [TopologicalSpace N] [ChartedSpace H N]
      [T2Space N] [IsManifold I ∞ N] [SigmaCompactSpace N]
      {gS : ℕ → SmoothRiemannianMetric I N} {gLim gBase : SmoothRiemannianMetric I N},
      ∀ m : ℕ,
        MetricCInfConvergenceOnCompacts (I := I) (fun k => gS (k + m)) gLim gBase →
        MetricCInfConvergenceOnCompacts (I := I) gS gLim gBase := by
    intro N _ _ _ _ _ gS gLim gBase m hconv K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := hconv K hK p ε hε
    refine ⟨k₀ + m, fun k hk => ?_⟩
    have hval := hk₀ (k - m) (by omega)
    simpa only [Nat.sub_add_cancel (show m ≤ k by omega)] using hval
  obtain ⟨φ, hφ, hPφ⟩ := exists_diag_subseq P
    (fun n ξ _ => by
      let _ : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
      obtain ⟨gRef, hbdd, hlow⟩ :=
        chain_pullback_bounded_on_balls (I := I) b Ψ g r (D0 n) (Dhi n)
          (fun a ha y hy => Metric.ball_subset_closedBall
            (hJ (j₀ + n) ((le_max_right _ _).trans (Nat.le_add_right j₀ n)) a ha hy))
      have hbdd' : ∀ r q : ℕ, q ≤ r → ∀ K : Set (U n), IsCompact K → ∃ C : Real,
          ∀ k : ℕ, ∀ z ∈ K,
            metricCovDerivNorm (I := I) q
              (gSeq n (ξ k - (j₀ + n))) (gRef r) z ≤ C := by
        intro r q hqr K hK
        obtain ⟨C, hC⟩ := hbdd r q hqr K hK
        exact ⟨C, fun k z hz => hC (ξ k - (j₀ + n)) z hz⟩
      obtain ⟨c, hc, hclow⟩ := hlow
      have hlow' : ∃ c : Real, 0 < c ∧ ∀ (k : ℕ) (x : U n) (v : TangentSpace I x),
          c * ((g (j₀ + n)).restrictOpen (I := I) (U n)).inner x v v ≤
            (gSeq n (ξ k - (j₀ + n))).inner x v v :=
        ⟨c, hc, fun k => hclow (ξ k - (j₀ + n))⟩
      obtain ⟨ψ, hψ, gInf, hconv⟩ := metricCInf_refs (I := I)
        (ball_open_nonempty b r (j₀ + n) (hr (j₀ + n)))
        ((g (j₀ + n)).restrictOpen (I := I) (U n)) gRef
        (fun k => gSeq n (ξ k - (j₀ + n))) hbdd' hlow'
      exact ⟨ψ, hψ, gInf, by simpa only [Function.comp_apply] using hconv⟩)
    (fun n ξ ρ hρ hP => by
      let _ : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
      obtain ⟨gInf, hconv⟩ := hP
      exact ⟨gInf, metric_subseq hconv hρ⟩)
    (fun n ξ m hP => by
      let _ : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
      obtain ⟨gInf, hconv⟩ := hP
      exact ⟨gInf, metric_of_tail m hconv⟩)
  let gInf : ∀ n, SmoothRiemannianMetric I (U n) := fun n =>
    letI : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
    (hPφ n).choose
  refine ⟨j₀, hj₀, D0, hU, hmap, φ, hφ, gInf, fun n => ?_⟩
  let _ : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
  exact (hPφ n).choose_spec


omit [NeZero (Module.finrank ℝ E)] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_chain_pullback_metric_limits
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (hbase : ∀ j, (Ψ j : M j → M (j + 1)) (b j) = b (j + 1))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hnorm : ∀ j (x : M j) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g j).inner x v v)))
    (hdata : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ p : ℕ, ∃ j₀ : ℕ,
      ∀ j : ℕ, j₀ ≤ j → ∀ l : ℕ,
        Nonempty (PartialDiffeomorphMetricApproximation (I := I)
          (Metric.closedBall (b j) ((2 : ℝ) ^ j)) δ p
          (chainComp (I := I) (Mf := M) Ψ j l) (g j) (g (j + l)))) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧
      let U : ∀ n, Opens (M (j₀ + n)) :=
        fun n => ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)
      ∃ _D₀ : ∀ n k, PartialDiffeomorphMetricApproximation (I := I)
          (Metric.closedBall (b (j₀ + n)) ((2 : ℝ) ^ (j₀ + n))) (1 / 2) 0
          (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k)
          (g (j₀ + n)) (g ((j₀ + n) + k)),
        ∃ hU : ∀ n k, (U n : Set (M (j₀ + n))) ⊆
          (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k).source,
        (∀ n,
            (chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1 :
              M (j₀ + n) → M (j₀ + (n + 1))) '' (U n : Set (M (j₀ + n))) ⊆
              (U (n + 1) : Set (M (j₀ + (n + 1)))) ) ∧
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∃ gInf : ∀ n, SmoothRiemannianMetric I (U n),
            ∀ n,
              letI : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
                (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
              MetricCInfConvergenceOnCompacts (I := I)
                (fun k => chainPullbackSeq (I := I) Ψ g (U n) (hU n)
                  (φ k - (j₀ + n)))
                (gInf n) ((g (j₀ + n)).restrictOpen (I := I) (U n)) := by
  apply exists_chain_pullback_metric_limits_on_balls b Ψ g
    (fun n => (2 : ℝ) ^ n) (fun _ => by positivity) hdata
  obtain ⟨J, hJ⟩ := hdata (1 / 2) (by norm_num) (by norm_num) 0
  refine ⟨J, fun j hj a ha => ?_⟩
  obtain ⟨D⟩ := hJ j hj a
  exact chain_image_open (I := I) b Ψ hbase g hnorm ha D

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] in
omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] in
theorem exists_compatible_chain_pullback_metric_limits_on_balls
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (r : ℕ → ℝ) (hr : ∀ j, 0 < r j)
    (hdata : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ p : ℕ, ∃ j₀ : ℕ,
      ∀ j : ℕ, j₀ ≤ j → ∀ l : ℕ,
        Nonempty (PartialDiffeomorphMetricApproximation (I := I)
          (Metric.closedBall (b j) (r j)) δ p
          (chainComp (I := I) (Mf := M) Ψ j l) (g j) (g (j + l))))
    (himages : ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ a : ℕ, 1 ≤ a →
      (chainComp (I := I) (Mf := M) Ψ j a : M j → M (j + a)) ''
        Metric.ball (b j) (r j) ⊆ Metric.ball (b (j + a)) (r (j + a))) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧
      let U : ∀ n, Opens (M (j₀ + n)) :=
        fun n => ballOpen b r (j₀ + n)
      ∃ _D₀ : ∀ n k, PartialDiffeomorphMetricApproximation (I := I)
          (Metric.closedBall (b (j₀ + n)) (r (j₀ + n))) (1 / 2) 0
          (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k)
          (g (j₀ + n)) (g ((j₀ + n) + k)),
        ∃ hU : ∀ n k, (U n : Set (M (j₀ + n))) ⊆
          (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k).source,
        ∃ hmap : ∀ n,
            (chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1 :
              M (j₀ + n) → M (j₀ + (n + 1))) '' (U n : Set (M (j₀ + n))) ⊆
              (U (n + 1) : Set (M (j₀ + (n + 1)))),
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∃ gInf : ∀ n, SmoothRiemannianMetric I (U n),
            (∀ n,
              letI : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
                (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
              MetricCInfConvergenceOnCompacts (I := I)
                (fun k => chainPullbackSeq (I := I) Ψ g (U n) (hU n)
                  (φ k - (j₀ + n)))
                (gInf n) ((g (j₀ + n)).restrictOpen (I := I) (U n))) ∧
            (∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
              ∀ n : ℕ, n₀ ≤ n →
                letI : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
                  (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
                ∀ l q : ℕ, q ≤ p → ∀ x : U n,
                  metricDerivNorm (I := I) q
                    (chainPullbackSeq (I := I) Ψ g (U n) (hU n) l)
                    (gInf n) (gInf n) x ≤ ε) ∧
            ∀ n,
              let F : U n → U (n + 1) := PartialDiffeomorph.opensMap
                (chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1) (hmap n)
              ∀ (x : U n) (v w : TangentSpace I x),
                (gInf n).inner x v w =
                  (gInf (n + 1)).inner (F x)
                    (mfderiv I I F x v) (mfderiv I I F x w) := by
  classical
  obtain ⟨j₀, hj₀, D₀, hU, hmap, φ, hφ, gInf, hconv⟩ :=
    exists_chain_pullback_metric_limits_on_balls (I := I) b Ψ g r hr hdata himages
  let U : ∀ n, Opens (M (j₀ + n)) :=
    fun n => ballOpen b r (j₀ + n)
  refine ⟨j₀, hj₀, ?_⟩
  dsimp only
  refine ⟨D₀, hU, hmap, φ, hφ, gInf, hconv, ?_, ?_⟩
  · intro ε hε p
    obtain ⟨δ, hδ0, hδ1, hδdim, hδbudget⟩ :=
      exists_metric_reference_change_delta (E := E) p hε
    obtain ⟨jδ, hjδ⟩ := hdata δ hδ0 hδ1 p
    refine ⟨jδ, fun n hn => ?_⟩
    let _ : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
    intro l q hqp x
    have hstage : jδ ≤ j₀ + n := by omega
    let D : ∀ m, PartialDiffeomorphMetricApproximation (I := I)
        (Metric.closedBall (b (j₀ + n)) (r (j₀ + n))) δ p
        (chainComp (I := I) (Mf := M) Ψ (j₀ + n) m)
        (g (j₀ + n)) (g ((j₀ + n) + m)) :=
      fun m => Classical.choice (hjδ (j₀ + n) hstage m)
    have hUK : (U n : Set (M (j₀ + n))) ⊆
        Metric.closedBall (b (j₀ + n)) (r (j₀ + n)) := by
      simpa only [U, ballOpen, Opens.coe_mk] using
        (Metric.ball_subset_closedBall :
          Metric.ball (b (j₀ + n)) (r (j₀ + n)) ⊆
            Metric.closedBall (b (j₀ + n)) (r (j₀ + n)))
    have htail (m a : ℕ) (hap : a ≤ p) (y : U n) :
        metricDerivNorm (I := I) a
          (chainPullbackSeq (I := I) Ψ g (U n) (hU n) m)
          ((g (j₀ + n)).restrictOpen (I := I) (U n))
          ((g (j₀ + n)).restrictOpen (I := I) (U n)) y ≤ δ := by
      simpa only [chainPullbackSeq] using
        pullback_metric_deriv_norm_le (I := I)
          (chainComp (I := I) (Mf := M) Ψ (j₀ + n) m) (U n) (hU n m) hUK
          (g (j₀ + n)) (g ((j₀ + n) + m)) (D m).forward hap y
    have hInfBase : ∀ y ∈ (Set.univ : Set (U n)), ∀ a, a ≤ p →
        metricDerivNorm (I := I) a (gInf n)
          ((g (j₀ + n)).restrictOpen (I := I) (U n))
          ((g (j₀ + n)).restrictOpen (I := I) (U n)) y ≤ δ := by
      intro y _ a hap
      exact MetricCInfConvergenceOnCompacts.metric_deriv_norm_le (I := I)
        (fun k => chainPullbackSeq (I := I) Ψ g (U n) (hU n)
          (φ k - (j₀ + n)))
        (gInf n) ((g (j₀ + n)).restrictOpen (I := I) (U n))
        ((g (j₀ + n)).restrictOpen (I := I) (U n)) (hconv n)
        (fun k => htail (φ k - (j₀ + n)) a hap y)
    exact metric_deriv_norm_reference_change_le (I := I) isOpen_univ
      (chainPullbackSeq (I := I) Ψ g (U n) (hU n) l) (gInf n)
      ((g (j₀ + n)).restrictOpen (I := I) (U n)) p hδ0.le hδ1.le hδdim hδbudget
      (fun y _ a hap => htail l a hap y) hInfBase x (Set.mem_univ x) q hqp
  · intro n
    let _ : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
    let _ : SigmaCompactSpace (U (n + 1)) := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (U (n + 1)).isOpen)
    let F : U n → U (n + 1) := PartialDiffeomorph.opensMap
      (chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1) (hmap n)
    intro x v w
    have hleft := metricCInf_inner (I := I)
      (fun k => chainPullbackSeq (I := I) Ψ g (U n) (hU n) (φ k - (j₀ + n)))
      (gInf n) ((g (j₀ + n)).restrictOpen (I := I) (U n)) (hconv n) x v w
    have hright := metricCInf_inner (I := I)
      (fun k => chainPullbackSeq (I := I) Ψ g (U (n + 1)) (hU (n + 1))
        (φ k - (j₀ + (n + 1))))
      (gInf (n + 1)) ((g (j₀ + (n + 1))).restrictOpen (I := I) (U (n + 1)))
      (hconv (n + 1)) (F x) (mfderiv I I F x v) (mfderiv I I F x w)
    have hevent :
        (fun k => (chainPullbackSeq (I := I) Ψ g (U n) (hU n)
          (φ k - (j₀ + n))).inner x v w) =ᶠ[Filter.atTop]
        (fun k => (chainPullbackSeq (I := I) Ψ g (U (n + 1)) (hU (n + 1))
          (φ k - (j₀ + (n + 1)))).inner (F x)
            (mfderiv I I F x v) (mfderiv I I F x w)) := by
      filter_upwards [Filter.eventually_ge_atTop (j₀ + n + 1)] with k hk
      have hφk : j₀ + n + 1 ≤ φ k := le_trans hk (hφ.id_le k)
      have hlen : φ k - (j₀ + n) = 1 + (φ k - (j₀ + (n + 1))) := by omega
      rw [hlen]
      simpa only [F] using chain_pullback_step (I := I) Ψ g (U n) (U (n + 1))
        (hU n) (hU (n + 1)) (hmap n) (φ k - (j₀ + (n + 1))) x v w
    have hleft' := Filter.Tendsto.congr' hevent hleft
    exact tendsto_nhds_unique hleft' hright

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_compatible_chain_pullback_metric_limits
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (hbase : ∀ j, (Ψ j : M j → M (j + 1)) (b j) = b (j + 1))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hnorm : ∀ j (x : M j) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g j).inner x v v)))
    (hdata : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ p : ℕ, ∃ j₀ : ℕ,
      ∀ j : ℕ, j₀ ≤ j → ∀ l : ℕ,
        Nonempty (PartialDiffeomorphMetricApproximation (I := I)
          (Metric.closedBall (b j) ((2 : ℝ) ^ j)) δ p
          (chainComp (I := I) (Mf := M) Ψ j l) (g j) (g (j + l)))) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧
      let U : ∀ n, Opens (M (j₀ + n)) :=
        fun n => ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)
      ∃ _D₀ : ∀ n k, PartialDiffeomorphMetricApproximation (I := I)
          (Metric.closedBall (b (j₀ + n)) ((2 : ℝ) ^ (j₀ + n))) (1 / 2) 0
          (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k)
          (g (j₀ + n)) (g ((j₀ + n) + k)),
        ∃ hU : ∀ n k, (U n : Set (M (j₀ + n))) ⊆
          (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k).source,
        ∃ hmap : ∀ n,
            (chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1 :
              M (j₀ + n) → M (j₀ + (n + 1))) '' (U n : Set (M (j₀ + n))) ⊆
              (U (n + 1) : Set (M (j₀ + (n + 1)))),
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∃ gInf : ∀ n, SmoothRiemannianMetric I (U n),
            (∀ n,
              letI : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
                (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
              MetricCInfConvergenceOnCompacts (I := I)
                (fun k => chainPullbackSeq (I := I) Ψ g (U n) (hU n)
                  (φ k - (j₀ + n)))
                (gInf n) ((g (j₀ + n)).restrictOpen (I := I) (U n))) ∧
            (∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
              ∀ n : ℕ, n₀ ≤ n →
                letI : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
                  (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
                ∀ l q : ℕ, q ≤ p → ∀ x : U n,
                  metricDerivNorm (I := I) q
                    (chainPullbackSeq (I := I) Ψ g (U n) (hU n) l)
                    (gInf n) (gInf n) x ≤ ε) ∧
            ∀ n,
              let F : U n → U (n + 1) := PartialDiffeomorph.opensMap
                (chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1) (hmap n)
              ∀ (x : U n) (v w : TangentSpace I x),
                (gInf n).inner x v w =
                  (gInf (n + 1)).inner (F x)
                    (mfderiv I I F x v) (mfderiv I I F x w) := by
  apply exists_compatible_chain_pullback_metric_limits_on_balls b Ψ g
    (fun n => (2 : ℝ) ^ n) (fun _ => by positivity) hdata
  obtain ⟨J, hJ⟩ := hdata (1 / 2) (by norm_num) (by norm_num) 0
  refine ⟨J, fun j hj a ha => ?_⟩
  obtain ⟨D⟩ := hJ j hj a
  exact chain_image_open (I := I) b Ψ hbase g hnorm ha D


end ApproxData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/CompatibleChainLimits.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/Completeness.lean ======
section


open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff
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

omit [I.Boundaryless]
  [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] [NeZero (Module.finrank ℝ E)] in
omit [∀ (j : ℕ), SigmaCompactSpace (M j)] in
theorem half_ambient_le_tail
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
        ∀ l q : ℕ, q ≤ p →
          ∀ x : ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n),
            metricDerivNorm (I := I) q
              (chainPullbackSeq (I := I) Ψ g
                (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)) (hU n) l)
              (gInf n) (gInf n) x ≤ ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (x : tailBallOpen b j₀ n) (v : TangentSpace I x),
        (1 / 2 : ℝ) * (g (j₀ + n)).inner (x : M (j₀ + n)) v v ≤
          (tailMetric (I := I) b j₀ gInf n).inner x v v := by
  let U : ∀ n, Opens (M (j₀ + n)) :=
    fun n => ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)
  let d : ℝ := Module.finrank ℝ E
  let ε₀ : ℝ := 1 / (d + 1)
  have hd₀ : 0 ≤ d := by
    dsimp only [d]
    positivity
  have hden : 0 < d + 1 := by linarith
  have hε₀ : 0 < ε₀ := by
    dsimp only [ε₀]
    positivity
  have hdε : d * ε₀ ≤ 1 := by
    calc
      d * ε₀ = d / (d + 1) := by
        dsimp only [ε₀]
        ring
      _ ≤ 1 := (div_le_one hden).2 (by linarith)
  obtain ⟨n₀, hn₀⟩ := hclose ε₀ hε₀ 0
  refine ⟨n₀, fun n hn x v => ?_⟩
  let inc : tailBallOpen b j₀ n → U n := Opens.inclusion (tail_ball_le_large b j₀ n)
  have hnorm₀ := hn₀ n hn 0 0 (by omega) (inc x)
  rw [chain_pullback_zero (I := I) Ψ g (U n) (hU n)] at hnorm₀
  have hquad := metricQuadFormDiff_le_metricDerivNorm (I := I)
    ((g (j₀ + n)).restrictOpen (I := I) (U n)) (gInf n) (gInf n) (inc x) v
  have hcoef :
      (Module.finrank ℝ (TangentSpace I (inc x)) : ℝ) *
          metricDerivNorm (I := I) 0
            ((g (j₀ + n)).restrictOpen (I := I) (U n)) (gInf n) (gInf n) (inc x) ≤ 1 := by
    change d * metricDerivNorm (I := I) 0
      ((g (j₀ + n)).restrictOpen (I := I) (U n)) (gInf n) (gInf n) (inc x) ≤ 1
    exact (mul_le_mul_of_nonneg_left hnorm₀ hd₀).trans hdε
  have hinner₀ : 0 ≤ (gInf n).inner (inc x) v v :=
    metric_inner_self_nonneg (I := I) (gInf n) (inc x) v
  have hscaled :
      (Module.finrank ℝ (TangentSpace I (inc x)) : ℝ) *
          metricDerivNorm (I := I) 0
            ((g (j₀ + n)).restrictOpen (I := I) (U n)) (gInf n) (gInf n) (inc x) *
            (gInf n).inner (inc x) v v ≤ (gInf n).inner (inc x) v v := by
    calc
      _ ≤ 1 * (gInf n).inner (inc x) v v :=
        mul_le_mul_of_nonneg_right hcoef hinner₀
      _ = (gInf n).inner (inc x) v v := one_mul _
  have hbound := hquad.trans hscaled
  have hbound' :
      |(g (j₀ + n)).inner (x : M (j₀ + n)) v v -
          (tailMetric (I := I) b j₀ gInf n).inner x v v| ≤
        (tailMetric (I := I) b j₀ gInf n).inner x v v := by
    with_unfolding_all
      exact hbound
  rw [abs_le] at hbound'
  nlinarith [hbound'.2]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] [∀ j, SigmaCompactSpace (M j)] [∀ j, T2Space (M j)]
  [I.Boundaryless] [∀ j, IsRiemannianManifold I (M j)] in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem enorm_val_le_two
    (b : ∀ j, M j) (j₀ n : ℕ)
    (gAmb : SmoothRiemannianMetric I (M (j₀ + n)))
    (gTail : SmoothRiemannianMetric I (tailBallOpen b j₀ n))
    (hAmbNorm : ∀ (y : M (j₀ + n)) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gAmb.inner y w w)))
    (x : tailBallOpen b j₀ n) (v : TangentSpace I x)
    (hlow : (1 / 2 : ℝ) * gAmb.inner (x : M (j₀ + n)) v v ≤
      gTail.inner x v v) :
    letI : RiemannianBundle (fun y : tailBallOpen b j₀ n => TangentSpace I y) :=
      ⟨gTail.toRiemannianMetric⟩
    ‖mfderiv I I (Subtype.val : tailBallOpen b j₀ n → M (j₀ + n)) x v‖ₑ ≤
      2 * ‖v‖ₑ := by
  let _ : RiemannianBundle (fun y : tailBallOpen b j₀ n => TangentSpace I y) :=
    ⟨gTail.toRiemannianMetric⟩
  have hquad : gAmb.inner (x : M (j₀ + n)) v v ≤ 2 * gTail.inner x v v := by
    nlinarith
  have hsqrt2 : Real.sqrt (2 : ℝ) ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  calc
    ‖mfderiv I I (Subtype.val : tailBallOpen b j₀ n → M (j₀ + n)) x v‖ₑ =
        ENNReal.ofReal (Real.sqrt (gAmb.inner (x : M (j₀ + n))
          (mfderiv I I (Subtype.val : tailBallOpen b j₀ n → M (j₀ + n)) x v)
          (mfderiv I I (Subtype.val : tailBallOpen b j₀ n → M (j₀ + n)) x v))) :=
      hAmbNorm _ _
    _ = ENNReal.ofReal (Real.sqrt (gAmb.inner (x : M (j₀ + n)) v v)) := by
      rw [mfderiv_subtype_val_apply]
    _ ≤ ENNReal.ofReal (Real.sqrt (2 * gTail.inner x v v)) :=
      ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hquad)
    _ = ENNReal.ofReal (Real.sqrt 2) *
        ENNReal.ofReal (Real.sqrt (gTail.inner x v v)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
    _ = ENNReal.ofReal (Real.sqrt 2) * ‖v‖ₑ := by
      exact congrArg (ENNReal.ofReal (Real.sqrt 2) * ·)
        (DifferentialGeometry.Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          gTail x v).symm
    _ ≤ ENNReal.ofReal 2 * ‖v‖ₑ := mul_le_mul_left
      (ENNReal.ofReal_le_ofReal hsqrt2) _
    _ = 2 * ‖v‖ₑ := by norm_num

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] [∀ j, SigmaCompactSpace (M j)] [∀ j, T2Space (M j)]
  [I.Boundaryless] [∀ j, IsRiemannianManifold I (M j)] in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem path_elength_val_le
    (b : ∀ j, M j) (j₀ n : ℕ)
    (gAmb : SmoothRiemannianMetric I (M (j₀ + n)))
    (gTail : SmoothRiemannianMetric I (tailBallOpen b j₀ n))
    (hAmbNorm : ∀ (y : M (j₀ + n)) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gAmb.inner y w w)))
    (hlow : ∀ (x : tailBallOpen b j₀ n) (v : TangentSpace I x),
      (1 / 2 : ℝ) * gAmb.inner (x : M (j₀ + n)) v v ≤ gTail.inner x v v)
    {γ : ℝ → tailBallOpen b j₀ n} {t₀ t₁ : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc t₀ t₁)) :
    letI : RiemannianBundle (fun y : tailBallOpen b j₀ n => TangentSpace I y) :=
      ⟨gTail.toRiemannianMetric⟩
    Manifold.pathELength I ((Subtype.val : tailBallOpen b j₀ n → M (j₀ + n)) ∘ γ) t₀ t₁ ≤
      2 * Manifold.pathELength I γ t₀ t₁ := by
  let _ : RiemannianBundle (fun y : tailBallOpen b j₀ n => TangentSpace I y) :=
    ⟨gTail.toRiemannianMetric⟩
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
    Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
    ← MeasureTheory.lintegral_const_mul' (2 : ENNReal) _ (by norm_num)]
  refine MeasureTheory.lintegral_mono_ae
    (Filter.eventually_of_mem
      (MeasureTheory.self_mem_ae_restrict measurableSet_Ioo) ?_)
  intro t ht
  have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    ((hγ.mdifferentiableOn one_ne_zero) t ⟨ht.1.le, ht.2.le⟩).mdifferentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  have hval : MDifferentiableAt I I
      (Subtype.val : tailBallOpen b j₀ n → M (j₀ + n)) (γ t) :=
    (contMDiff_subtype_val (I := I) (U := tailBallOpen b j₀ n)
      (n := (∞ : WithTop ℕ∞))).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) I
      ((Subtype.val : tailBallOpen b j₀ n → M (j₀ + n)) ∘ γ) t =
      (mfderiv I I (Subtype.val : tailBallOpen b j₀ n → M (j₀ + n)) (γ t)).comp
        (mfderiv 𝓘(ℝ, ℝ) I γ t) := mfderiv_comp t hval hγt
  rw [hcomp]
  exact enorm_val_le_two b j₀ n gAmb gTail hAmbNorm (γ t)
    (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (hlow _ _)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [∀ j, SigmaCompactSpace (M j)] [I.Boundaryless] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem path_escape_core
    (b : ∀ j, M j) (j₀ n : ℕ)
    [ProperSpace (M (j₀ + n))]
    [∀ m, Nonempty (tailBallOpen b j₀ m)]
    (S : SmoothSeqSystem I (fun m => tailBallOpen b j₀ m))
    (gTail : ∀ m, SmoothRiemannianMetric I (tailBallOpen b j₀ m))
    (hgTail : S.MetricCocycle gTail)
    (gAmb : SmoothRiemannianMetric I (M (j₀ + n)))
    (hAmbNorm : ∀ (y : M (j₀ + n)) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gAmb.inner y w w)))
    (hlow : ∀ (x : tailBallOpen b j₀ n) (v : TangentSpace I x),
      (1 / 2 : ℝ) * gAmb.inner (x : M (j₀ + n)) v v ≤ (gTail n).inner x v v)
    {γ : ℝ → S.toSeqSystem.Lim}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc 0 1))
    (hγ0 : γ 0 = S.toSeqSystem.incl n (tailCenter b j₀ n))
    (hγ1 : γ 1 ∉ limitCore b j₀ S n) :
    letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
      ⟨(S.limitMetric gTail hgTail).toRiemannianMetric⟩
    ENNReal.ofReal ((2 : ℝ) ^ n / 4) ≤ Manifold.pathELength I γ 0 1 := by
  let _ : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
    ⟨(S.limitMetric gTail hgTail).toRiemannianMetric⟩
  let _ : RiemannianBundle
      (fun x : tailBallOpen b j₀ n => TangentSpace I x) :=
    ⟨(gTail n).toRiemannianMetric⟩
  have hstart : γ 0 ∈ interior (limitCore b j₀ S n) := by
    rw [hγ0]
    exact center_mem_core_interior b j₀ n S
  obtain ⟨t, ht, hstay, hfront⟩ := exists_first_exit_frontier
    (limit_core_closed b j₀ n S) zero_lt_one hγ.continuousOn hstart hγ1
  obtain ⟨x, hxinc, hxrad⟩ := frontier_core_radius b j₀ n S hfront
  have hγpre : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc 0 t) :=
    hγ.mono (Set.Icc_subset_Icc le_rfl ht.2)
  have hrange : ∀ s ∈ Set.Icc (0 : ℝ) t,
      γ s ∈ Set.range (S.toSeqSystem.incl n) := by
    intro s hs
    have hsK := hstay s hs
    obtain ⟨y, _, hyeq⟩ := hsK
    exact ⟨y, hyeq⟩
  let δ : ℝ → tailBallOpen b j₀ n :=
    Function.invFun (S.toSeqSystem.incl n) ∘ γ
  have hδ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 δ (Set.Icc 0 t) := by
    intro s hs
    exact ContMDiffAt.comp_contMDiffWithinAt s
      ((S.contMDiffAt_invIncl n (hrange s hs)).of_le
        (by decide : (1 : WithTop ℕ∞) ≤ ∞))
      (hγpre s hs)
  have hvalδ : ContMDiffOn 𝓘(ℝ, ℝ) I 1
      ((Subtype.val : tailBallOpen b j₀ n → M (j₀ + n)) ∘ δ) (Set.Icc 0 t) :=
    ((contMDiff_subtype_val (I := I) (U := tailBallOpen b j₀ n)
      (n := (∞ : WithTop ℕ∞))).of_le
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)).comp_contMDiffOn hδ
  have hδ0 : δ 0 = tailCenter b j₀ n := by
    change Function.invFun (S.toSeqSystem.incl n) (γ 0) = tailCenter b j₀ n
    rw [hγ0]
    exact Function.leftInverse_invFun (S.toSeqSystem.incl_injective n) _
  have hδt : δ t = x := by
    change Function.invFun (S.toSeqSystem.incl n) (γ t) = x
    rw [← hxinc]
    exact Function.leftInverse_invFun (S.toSeqSystem.incl_injective n) _
  have hval0 :
      ((Subtype.val : tailBallOpen b j₀ n → M (j₀ + n)) ∘ δ) 0 = b (j₀ + n) := by
    change (δ 0 : M (j₀ + n)) = b (j₀ + n)
    rw [hδ0]
    rfl
  have hvalt :
      ((Subtype.val : tailBallOpen b j₀ n → M (j₀ + n)) ∘ δ) t =
        (x : M (j₀ + n)) := by
    change (δ t : M (j₀ + n)) = (x : M (j₀ + n))
    rw [hδt]
  have hamb : Manifold.riemannianEDist I (b (j₀ + n)) (x : M (j₀ + n)) ≤
      Manifold.pathELength I
        ((Subtype.val : tailBallOpen b j₀ n → M (j₀ + n)) ∘ δ) 0 t :=
    Manifold.riemannianEDist_le_pathELength hvalδ hval0 hvalt ht.1.le
  have hradius : ENNReal.ofReal (coreRadius n) ≤
      Manifold.pathELength I
        ((Subtype.val : tailBallOpen b j₀ n → M (j₀ + n)) ∘ δ) 0 t := by
    calc
      ENNReal.ofReal (coreRadius n) = edist (b (j₀ + n)) (x : M (j₀ + n)) := by
        rw [edist_dist, hxrad]
      _ = Manifold.riemannianEDist I (b (j₀ + n)) (x : M (j₀ + n)) :=
        IsRiemannianManifold.out (I := I) _ _
      _ ≤ _ := hamb
  have hvalLe := path_elength_val_le b j₀ n gAmb (gTail n) hAmbNorm hlow hδ
  have hpull : Manifold.pathELength I δ 0 t = Manifold.pathELength I γ 0 t := by
    simpa only [δ] using S.pathELength_invIncl gTail hgTail n hγpre hrange
  have hprefix : Manifold.pathELength I γ 0 t ≤ Manifold.pathELength I γ 0 1 :=
    Manifold.pathELength_mono le_rfl ht.2
  have hRle : ENNReal.ofReal (coreRadius n) ≤
      2 * Manifold.pathELength I γ 0 1 := by
    calc
      ENNReal.ofReal (coreRadius n) ≤
          Manifold.pathELength I
            ((Subtype.val : tailBallOpen b j₀ n → M (j₀ + n)) ∘ δ) 0 t := hradius
      _ ≤ 2 * Manifold.pathELength I δ 0 t := hvalLe
      _ = 2 * Manifold.pathELength I γ 0 t := by rw [hpull]
      _ ≤ 2 * Manifold.pathELength I γ 0 1 := by
        simpa only [mul_comm] using mul_le_mul_left hprefix (2 : ENNReal)
  have hsplit : (2 : ENNReal) * ENNReal.ofReal ((2 : ℝ) ^ n / 4) =
      ENNReal.ofReal (coreRadius n) := by
    calc
      (2 : ENNReal) * ENNReal.ofReal ((2 : ℝ) ^ n / 4) =
          ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal ((2 : ℝ) ^ n / 4) := by norm_num
      _ = ENNReal.ofReal ((2 : ℝ) * ((2 : ℝ) ^ n / 4)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = ENNReal.ofReal (coreRadius n) := by
        congr 1
        simp only [coreRadius]
        ring
  apply (ENNReal.mul_le_mul_iff_right (a := (2 : ENNReal))
    (by norm_num) ENNReal.ofNat_ne_top).mp
  rw [hsplit]
  exact hRle

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [∀ j, SigmaCompactSpace (M j)] [I.Boundaryless] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem mem_core_of_edist
    (b : ∀ j, M j) (j₀ n : ℕ)
    [ProperSpace (M (j₀ + n))]
    [∀ m, Nonempty (tailBallOpen b j₀ m)]
    (S : SmoothSeqSystem I (fun m => tailBallOpen b j₀ m))
    (gTail : ∀ m, SmoothRiemannianMetric I (tailBallOpen b j₀ m))
    (hgTail : S.MetricCocycle gTail)
    (gAmb : SmoothRiemannianMetric I (M (j₀ + n)))
    (hAmbNorm : ∀ (y : M (j₀ + n)) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gAmb.inner y w w)))
    (hlow : ∀ (x : tailBallOpen b j₀ n) (v : TangentSpace I x),
      (1 / 2 : ℝ) * gAmb.inner (x : M (j₀ + n)) v v ≤ (gTail n).inner x v v)
    {q : S.toSeqSystem.Lim}
    (hq :
      letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
        ⟨(S.limitMetric gTail hgTail).toRiemannianMetric⟩
      Manifold.riemannianEDist I
        (S.toSeqSystem.incl n (tailCenter b j₀ n)) q <
          ENNReal.ofReal ((2 : ℝ) ^ n / 4)) :
    q ∈ limitCore b j₀ S n := by
  let _ : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
    ⟨(S.limitMetric gTail hgTail).toRiemannianMetric⟩
  by_contra hqK
  obtain ⟨γ, hγ0, hγ1, hγC, hγlen⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hq
  have hγout : γ 1 ∉ limitCore b j₀ S n := by
    rw [hγ1]
    exact hqK
  have hesc := path_escape_core b j₀ n S gTail hgTail gAmb hAmbNorm hlow
    hγC hγ0 hγout
  exact (not_lt_of_ge hesc) hγlen

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [∀ j, SigmaCompactSpace (M j)] [I.Boundaryless] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem base_range_exhausts
    [∀ j, ProperSpace (M j)]
    (b : ∀ j, M j) (j₀ : ℕ)
    [∀ m, Nonempty (tailBallOpen b j₀ m)]
    (S : SmoothSeqSystem I (fun m => tailBallOpen b j₀ m))
    (gTail : ∀ m, SmoothRiemannianMetric I (tailBallOpen b j₀ m))
    (hgTail : S.MetricCocycle gTail)
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hnorm : ∀ j (y : M j) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt ((g j).inner y w w)))
    (O : S.toSeqSystem.Lim)
    (hcenter : ∀ n, S.toSeqSystem.incl n (tailCenter b j₀ n) = O)
    (hlow : ∃ n₀, ∀ n, n₀ ≤ n →
      ∀ (x : tailBallOpen b j₀ n) (v : TangentSpace I x),
        (1 / 2 : ℝ) * (g (j₀ + n)).inner (x : M (j₀ + n)) v v ≤
          (gTail n).inner x v v)
    (r : ENNReal) (hr : r ≠ ⊤) :
    letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
      ⟨(S.limitMetric gTail hgTail).toRiemannianMetric⟩
    ∃ n, ∀ q : S.toSeqSystem.Lim,
      Manifold.riemannianEDist I O q ≤ r → q ∈ Set.range (S.toSeqSystem.incl n) := by
  let _ : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
    ⟨(S.limitMetric gTail hgTail).toRiemannianMetric⟩
  obtain ⟨n₀, hn₀⟩ := hlow
  have hevPow : ∀ᶠ n : ℕ in Filter.atTop,
      4 * r.toReal < (2 : ℝ) ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num)).eventually
      (Filter.eventually_gt_atTop (4 * r.toReal))
  obtain ⟨n, hn, hpow⟩ :=
    ((Filter.eventually_ge_atTop n₀).and hevPow).exists
  have hreal : r.toReal < (2 : ℝ) ^ n / 4 := by
    nlinarith
  have hcost : r < ENNReal.ofReal ((2 : ℝ) ^ n / 4) := by
    rw [← ENNReal.ofReal_toReal hr]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hreal
  refine ⟨n, fun q hq => ?_⟩
  have hqcost : Manifold.riemannianEDist I
      (S.toSeqSystem.incl n (tailCenter b j₀ n)) q <
        ENNReal.ofReal ((2 : ℝ) ^ n / 4) := by
    rw [hcenter n]
    exact hq.trans_lt hcost
  have hcore := mem_core_of_edist b j₀ n S gTail hgTail (g (j₀ + n))
    (hnorm (j₀ + n)) (hn₀ n hn) hqcost
  obtain ⟨x, _, hx⟩ := hcore
  exact ⟨x, hx⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [∀ j, SigmaCompactSpace (M j)] [I.Boundaryless] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem finite_range_exhausts
    [∀ j, ProperSpace (M j)]
    (b : ∀ j, M j) (j₀ : ℕ)
    [∀ m, Nonempty (tailBallOpen b j₀ m)]
    (S : SmoothSeqSystem I (fun m => tailBallOpen b j₀ m))
    (gTail : ∀ m, SmoothRiemannianMetric I (tailBallOpen b j₀ m))
    (hgTail : S.MetricCocycle gTail)
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hnorm : ∀ j (y : M j) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt ((g j).inner y w w)))
    (O : S.toSeqSystem.Lim)
    (hcenter : ∀ n, S.toSeqSystem.incl n (tailCenter b j₀ n) = O)
    (hlow : ∃ n₀, ∀ n, n₀ ≤ n →
      ∀ (x : tailBallOpen b j₀ n) (v : TangentSpace I x),
        (1 / 2 : ℝ) * (g (j₀ + n)).inner (x : M (j₀ + n)) v v ≤
          (gTail n).inner x v v)
    (hfinite :
      letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
        ⟨(S.limitMetric gTail hgTail).toRiemannianMetric⟩
      ∀ z : S.toSeqSystem.Lim, Manifold.riemannianEDist I O z ≠ ⊤)
    (z : S.toSeqSystem.Lim) (r : ENNReal) (hr : r ≠ ⊤) :
    letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
      ⟨(S.limitMetric gTail hgTail).toRiemannianMetric⟩
    ∃ n, ∀ q : S.toSeqSystem.Lim,
      Manifold.riemannianEDist I z q ≤ r → q ∈ Set.range (S.toSeqSystem.incl n) := by
  let _ : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
    ⟨(S.limitMetric gTail hgTail).toRiemannianMetric⟩
  have hR : Manifold.riemannianEDist I O z + r ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hfinite z, hr⟩
  obtain ⟨n, hn⟩ := base_range_exhausts b j₀ S gTail hgTail g hnorm O hcenter hlow
    (Manifold.riemannianEDist I O z + r) hR
  refine ⟨n, fun q hq => hn q ?_⟩
  exact (Manifold.riemannianEDist_triangle (I := I) (x := O) (y := z) (z := q)).trans
    (add_le_add le_rfl hq)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tail_range_exhausts
    [∀ j, ProperSpace (M j)]
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (hbase : ∀ j, (Ψ j : M j → M (j + 1)) (b j) = b (j + 1))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hnorm : ∀ j (x : M j) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g j).inner x v v)))
    (j₀ : ℕ)
    (D₀ : ∀ n k, PartialDiffeomorphMetricApproximation (I := I)
      (Metric.closedBall (b (j₀ + n)) ((2 : ℝ) ^ (j₀ + n))) (1 / 2) 0
      (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k)
      (g (j₀ + n)) (g ((j₀ + n) + k)))
    (hU : ∀ n k,
      (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n) : Set (M (j₀ + n))) ⊆
        (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k).source)
    (hmap : ∀ n,
      (chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1 :
        M (j₀ + n) → M (j₀ + (n + 1))) ''
          (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n) : Set (M (j₀ + n))) ⊆
        (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + (n + 1)) :
          Set (M (j₀ + (n + 1)))))
    (gInf : ∀ n, SmoothRiemannianMetric I
      (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)))
    (hstep : ∀ n,
      let F : ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n) →
          ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + (n + 1)) :=
        PartialDiffeomorph.opensMap
          (chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1) (hmap n)
      ∀ (x : ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n))
        (v w : TangentSpace I x),
        (gInf n).inner x v w =
          (gInf (n + 1)).inner (F x)
            (mfderiv I I F x v) (mfderiv I I F x w))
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
    letI : ∀ n, Nonempty (tailBallOpen b j₀ n) := fun n => tail_ball_nonempty b j₀ n
    letI : ∀ n, SigmaCompactSpace (tailBallOpen b j₀ n) := fun n =>
      isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I (tailBallOpen b j₀ n).isOpen)
    let S := tailBallSystem (I := I) b Ψ hbase g hnorm j₀ D₀
    let gTail := tailMetric (I := I) b j₀ gInf
    let hgTail : S.MetricCocycle gTail :=
      tail_ball_system_metric_cocycle (I := I) b Ψ hbase g hnorm j₀ D₀ hU hmap gInf hstep
    ∀ (z : S.toSeqSystem.Lim) (r : ENNReal), r ≠ ⊤ →
      letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
        ⟨(S.limitMetric gTail hgTail).toRiemannianMetric⟩
      ∃ n, ∀ q : S.toSeqSystem.Lim,
        Manifold.riemannianEDist I z q ≤ r →
          q ∈ Set.range (S.toSeqSystem.incl n) := by
  let _ : ∀ n, PreconnectedSpace (tailBallOpen b j₀ n) := fun n =>
    tail_ball_preconnected (I := I) b j₀ n
  let _ : ∀ n, Nonempty (tailBallOpen b j₀ n) := fun n => tail_ball_nonempty b j₀ n
  let _ : ∀ n, SigmaCompactSpace (tailBallOpen b j₀ n) := fun n =>
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (tailBallOpen b j₀ n).isOpen)
  let S := tailBallSystem (I := I) b Ψ hbase g hnorm j₀ D₀
  let gTail := tailMetric (I := I) b j₀ gInf
  let hgTail : S.MetricCocycle gTail :=
    tail_ball_system_metric_cocycle (I := I) b Ψ hbase g hnorm j₀ D₀ hU hmap gInf hstep
  let O : S.toSeqSystem.Lim := S.toSeqSystem.incl 0 (tailCenter b j₀ 0)
  let _ : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
    ⟨(S.limitMetric gTail hgTail).toRiemannianMetric⟩
  let _ : ConnectedSpace S.toSeqSystem.Lim := inferInstance
  let _ : IsContinuousRiemannianBundle E
      (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
    ⟨⟨(S.limitMetric gTail hgTail).inner,
      (S.limitMetric gTail hgTail).contMDiff.continuous,
      by intro x v w; rfl⟩⟩
  have hcenter : ∀ n, S.toSeqSystem.incl n (tailCenter b j₀ n) = O := by
    intro n
    exact tail_ball_system_incl_center (I := I) b Ψ hbase g hnorm j₀ D₀ n
  have hlow : ∃ n₀, ∀ n, n₀ ≤ n →
      ∀ (x : tailBallOpen b j₀ n) (v : TangentSpace I x),
        (1 / 2 : ℝ) * (g (j₀ + n)).inner (x : M (j₀ + n)) v v ≤
          (gTail n).inner x v v := by
    simpa only [gTail] using
      half_ambient_le_tail (I := I) b j₀ Ψ g hU gInf hclose
  have hfinite : ∀ z : S.toSeqSystem.Lim,
      Manifold.riemannianEDist I O z ≠ ⊤ := by
    intro z
    exact Geometry.Riemannian.Exponential.riemannianEDist_ne_top (I := I) O z
  dsimp only
  intro z r hr
  exact finite_range_exhausts (I := I) (b := b) (j₀ := j₀) (S := S)
    (gTail := gTail) (hgTail := hgTail) (g := g) (hnorm := hnorm) (O := O)
    (hcenter := hcenter) (hlow := hlow) (hfinite := hfinite) (z := z) (r := r) hr

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
theorem tail_limit_complete
    [∀ j, ProperSpace (M j)]
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (hbase : ∀ j, (Ψ j : M j → M (j + 1)) (b j) = b (j + 1))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hnorm : ∀ j (x : M j) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g j).inner x v v)))
    (j₀ : ℕ) (hj₀ : 1 ≤ j₀)
    (D₀ : ∀ n k, PartialDiffeomorphMetricApproximation (I := I)
      (Metric.closedBall (b (j₀ + n)) ((2 : ℝ) ^ (j₀ + n))) (1 / 2) 0
      (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k)
      (g (j₀ + n)) (g ((j₀ + n) + k)))
    (hU : ∀ n k,
      (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n) : Set (M (j₀ + n))) ⊆
        (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k).source)
    (hmap : ∀ n,
      (chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1 :
        M (j₀ + n) → M (j₀ + (n + 1))) ''
          (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n) : Set (M (j₀ + n))) ⊆
        (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + (n + 1)) :
          Set (M (j₀ + (n + 1)))))
    (gInf : ∀ n, SmoothRiemannianMetric I
      (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)))
    (hstep : ∀ n,
      let F : ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n) →
          ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + (n + 1)) :=
        PartialDiffeomorph.opensMap
          (chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1) (hmap n)
      ∀ (x : ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n))
        (v w : TangentSpace I x),
        (gInf n).inner x v w =
          (gInf (n + 1)).inner (F x)
            (mfderiv I I F x v) (mfderiv I I F x w))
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
    letI : ∀ n, Nonempty (tailBallOpen b j₀ n) := fun n => tail_ball_nonempty b j₀ n
    letI : ∀ n, SigmaCompactSpace (tailBallOpen b j₀ n) := fun n =>
      isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I (tailBallOpen b j₀ n).isOpen)
    let S := tailBallSystem (I := I) b Ψ hbase g hnorm j₀ D₀
    let gTail := tailMetric (I := I) b j₀ gInf
    let hgTail : S.MetricCocycle gTail :=
      tail_ball_system_metric_cocycle (I := I) b Ψ hbase g hnorm j₀ D₀ hU hmap gInf hstep
    MetricComplete (I := I)
      (pointedDirectLimitOfMetricCocycle S (tailCenter b j₀ 0) gTail hgTail) := by
  let _ : ∀ n, PreconnectedSpace (tailBallOpen b j₀ n) := fun n =>
    tail_ball_preconnected (I := I) b j₀ n
  let _ : ∀ n, Nonempty (tailBallOpen b j₀ n) := fun n => tail_ball_nonempty b j₀ n
  let _ : ∀ n, SigmaCompactSpace (tailBallOpen b j₀ n) := fun n =>
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (tailBallOpen b j₀ n).isOpen)
  let S := tailBallSystem (I := I) b Ψ hbase g hnorm j₀ D₀
  let gTail := tailMetric (I := I) b j₀ gInf
  let hgTail : S.MetricCocycle gTail :=
    tail_ball_system_metric_cocycle (I := I) b Ψ hbase g hnorm j₀ D₀ hU hmap gInf hstep
  dsimp only
  have hexh : ∀ (z : S.toSeqSystem.Lim) (r : ENNReal), r ≠ ⊤ →
      letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
        ⟨(S.limitMetric gTail hgTail).toRiemannianMetric⟩
      ∃ n, ∀ q : S.toSeqSystem.Lim,
        Manifold.riemannianEDist I z q ≤ r →
          q ∈ Set.range (S.toSeqSystem.incl n) := by
    simpa only [S, gTail, hgTail] using
      tail_range_exhausts (I := I) b Ψ hbase g hnorm j₀ D₀ hU hmap gInf hstep hclose
  have hcompact : ∀ n, ∃ K : Set (tailBallOpen b j₀ (n + 1)), IsCompact K ∧
      Set.range (S.toSeqSystem.map (Nat.le_succ n)) ⊆ K := by
    simpa only [S] using
      tail_ball_system_step_range_compact (I := I) b Ψ hbase g hnorm j₀ hj₀ D₀
  have hcover : S.hasCompactBallCover gTail hgTail :=
    S.hasCompactBallCover_of_step gTail hgTail hexh hcompact
  exact limit_complete_of_compact_ball_cover S (tailCenter b j₀ 0) gTail hgTail hcover

end ApproxData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/Completeness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/Convergence.lean ======
section


open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff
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

omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] in
def ambientPointedRiemannianConvergence
    (j₀ : ℕ) (U : ∀ n, Opens (M (j₀ + n)))
    [∀ n, Nonempty (U n)] [∀ n, SigmaCompactSpace (U n)]
    (S : SmoothSeqSystem I (fun n => U n)) (O₀ : U 0)
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (gInf : ∀ n, SmoothRiemannianMetric I (U n))
    (hgInf : S.MetricCocycle gInf)
    (hstage : ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ K : Set (U k), IsCompact K →
        metricDerivNormSupOn (I := I) K p
          ((g (j₀ + k)).restrictOpen (I := I) (U k))
          (gInf k) (gInf k) < ε) :
    PointedRiemannianConverges (I := I)
      (chainAmbientSeq (I := I) j₀ U S O₀ g)
      (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf) id
      (chainAmbientMaps (I := I) j₀ U S O₀ g gInf hgInf) := by
  let Φ := chainAmbientMaps (I := I) j₀ U S O₀ g gInf hgInf
  have hσsource : ∀ k : ℕ,
      letI : TopologicalSpace (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M :=
        (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).topology
      IsSigmaCompact (Φ.source k) := by
    intro k
    let _ : TopologicalSpace (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M :=
      (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).topology
    let _ : ChartedSpace H (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M :=
      (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).charted
    let _ : SigmaCompactSpace (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M :=
      (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).sigmaCompact
    exact Geometry.isSigmaCompact_of_isOpen I (Φ.source_open k)
  have hσtarget : ∀ k : ℕ,
      letI : TopologicalSpace
          ((chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).M :=
        ((chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).topology
      IsSigmaCompact (Φ.target k) := by
    intro k
    let _ : TopologicalSpace
        ((chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).M :=
      ((chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).topology
    let _ : ChartedSpace H
        ((chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).M :=
      ((chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).charted
    let _ : SigmaCompactSpace
        ((chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).M :=
      ((chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).sigmaCompact
    exact Geometry.isSigmaCompact_of_isOpen I (Φ.target_open k)
  let refMetric : ∀ k : ℕ,
      letI : TopologicalSpace (MetricSourceDomain (I := I) Φ k) :=
        metricSourceDomainTopology (I := I) Φ k
      letI : ChartedSpace H (MetricSourceDomain (I := I) Φ k) :=
        metricSourceDomainChartedSpace (I := I) Φ k
      letI : IsManifold I ∞ (MetricSourceDomain (I := I) Φ k) :=
        metric_source_domain_smooth (I := I) Φ k
      SmoothRiemannianMetric I (MetricSourceDomain (I := I) Φ k) := fun k => by
    letI : TopologicalSpace (MetricSourceDomain (I := I) Φ k) :=
      metricSourceDomainTopology (I := I) Φ k
    letI : ChartedSpace H (MetricSourceDomain (I := I) Φ k) :=
      metricSourceDomainChartedSpace (I := I) Φ k
    letI : IsManifold I ∞ (MetricSourceDomain (I := I) Φ k) :=
      metric_source_domain_smooth (I := I) Φ k
    letI : SigmaCompactSpace (MetricSourceDomain (I := I) Φ k) :=
      metric_source_domain_sigma_compact (I := I) Φ k (hσsource k)
    letI : T2Space (MetricSourceDomain (I := I) Φ k) :=
      metric_source_domain_t2 (I := I) Φ k
    exact (S.limitMetric gInf hgInf).restrictOpen (I := I) (metricSourceOpenSubset (I := I) Φ k)
  refine PointedRiemannianConverges.ofRestrictPullback (I := I)
    Φ hσsource refMetric ?_
  intro K hK p ε hε
  obtain ⟨kSource, hkSource⟩ := Φ.source_subset hK
  obtain ⟨kConvergence, hkConvergence⟩ := hstage ε hε p
  refine ⟨max kSource kConvergence, fun k hk => ?_⟩
  have hkS : kSource ≤ k := le_trans (Nat.le_max_left kSource kConvergence) hk
  have hkC : kConvergence ≤ k := le_trans (Nat.le_max_right kSource kConvergence) hk
  let _ : TopologicalSpace (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M :=
    (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).topology
  let _ : ChartedSpace H (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M :=
    (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).charted
  let _ : TopologicalSpace
      ((chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).M :=
    ((chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).topology
  let _ : ChartedSpace H
      ((chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).M :=
    ((chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).charted
  let _ : TopologicalSpace (MetricSourceDomain (I := I) Φ k) :=
    metricSourceDomainTopology (I := I) Φ k
  let _ : ChartedSpace H (MetricSourceDomain (I := I) Φ k) :=
    metricSourceDomainChartedSpace (I := I) Φ k
  let _ : T2Space (MetricSourceDomain (I := I) Φ k) :=
    metric_source_domain_t2 (I := I) Φ k
  let _ : IsManifold I ∞ (MetricSourceDomain (I := I) Φ k) :=
    metric_source_domain_smooth (I := I) Φ k
  let _ : SigmaCompactSpace (MetricSourceDomain (I := I) Φ k) :=
    metric_source_domain_sigma_compact (I := I) Φ k (hσsource k)
  let _ : TopologicalSpace (MetricTargetDomain (I := I) Φ k) :=
    metricTargetDomainTopology (I := I) Φ k
  let _ : ChartedSpace H (MetricTargetDomain (I := I) Φ k) :=
    metricTargetDomainChartedSpace (I := I) Φ k
  let _ : T2Space (MetricTargetDomain (I := I) Φ k) :=
    metric_target_domain_t2 (I := I) Φ k
  let _ : IsManifold I ∞ (MetricTargetDomain (I := I) Φ k) :=
    metric_target_domain_smooth (I := I) Φ k
  let _ : SigmaCompactSpace (MetricTargetDomain (I := I) Φ k) :=
    metric_target_domain_sigma_compact (I := I) Φ k (hσtarget k)
  let F := metricSourceTargetDiffeomorph (I := I) Φ k
  let sourceMetric : SmoothRiemannianMetric I (MetricSourceDomain (I := I) Φ k) :=
    (S.limitMetric gInf hgInf).restrictOpen (I := I) (metricSourceOpenSubset (I := I) Φ k)
  let targetSeq : SmoothRiemannianMetric I (MetricTargetDomain (I := I) Φ k) := by
    change SmoothRiemannianMetric I (U k)
    exact (g (j₀ + k)).restrictOpen (I := I) (U k)
  let targetLim : SmoothRiemannianMetric I (MetricTargetDomain (I := I) Φ k) := by
    change SmoothRiemannianMetric I (U k)
    exact gInf k
  have hlim : sourceMetric = Diffeomorph.pullbackMetric (I := I) targetLim F := by
    have metric_ext : ∀ (g₁ g₂ : SmoothRiemannianMetric I
        (MetricSourceDomain (I := I) Φ k)),
        (∀ (x : MetricSourceDomain (I := I) Φ k) (v w : TangentSpace I x),
          g₁.inner x v w = g₂.inner x v w) → g₁ = g₂ := by
      intro g₁ g₂ h
      obtain ⟨i₁, s₁, p₁, b₁, c₁⟩ := g₁
      obtain ⟨i₂, s₂, p₂, b₂, c₂⟩ := g₂
      have hi : i₁ = i₂ :=
        funext fun x => ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => h x v w
      subst hi
      rfl
    apply metric_ext
    intro x v w
    let inclS : MetricSourceDomain (I := I) Φ k →
        (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M := Subtype.val
    have hsrc : sourceMetric.inner x v w =
        (S.limitMetric gInf hgInf).inner
          (x : (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M)
          (mfderiv I I inclS x v) (mfderiv I I inclS x w) := by
      rw [SmoothRiemannianMetric.restrictOpen_inner,
        mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
    have htgt :
        (Diffeomorph.pullbackMetric (I := I) targetLim F).inner x v w =
          (gInf k).inner (F x : U k)
            (mfderiv I I F x v) (mfderiv I I F x w) := by
      dsimp only [targetLim]
      rw [Diffeomorph.pullbackMetric_inner]
      rfl
    rw [hsrc, htgt]
    rw [S.limitMetric_of_mem gInf hgInf k x.2]
    rw [metric_source_target_diffeomorph_mfderiv (I := I) Φ k x v,
      metric_source_target_diffeomorph_mfderiv (I := I) Φ k x w]
    simp only [inclS, mfderiv_subtype_val_apply]
    let z : (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M := x
    have hxSource : z ∈ (S.inclPartialDiffeo k).source := by
      change z ∈ Set.range (S.toSeqSystem.incl k)
      exact x.2
    have hFx : (F x : U k) = Function.invFun (S.toSeqSystem.incl k) z := by
      apply Subtype.ext
      have hmapPoint : Φ.map k z =
          ((Function.invFun (S.toSeqSystem.incl k) z : U k) : M (j₀ + k)) := rfl
      exact (metric_source_target_diffeomorph_apply (I := I) Φ k x).trans hmapPoint
    have hmapv : mfderiv I I (Φ.map k) z v =
        mfderiv I I
          (S.inclPartialDiffeo k : (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M → U k)
          z v := by
      change mfderiv I I
        (PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo k) rfl :
          (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M → M (j₀ + k)) z v = _
      exact PartialDiffeomorph.mfderiv_liftTargetOpen
        (S.inclPartialDiffeo k) rfl hxSource v
    have hmapw : mfderiv I I (Φ.map k) z w =
        mfderiv I I
          (S.inclPartialDiffeo k : (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M → U k)
          z w := by
      change mfderiv I I
        (PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo k) rfl :
          (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M → M (j₀ + k)) z w = _
      exact PartialDiffeomorph.mfderiv_liftTargetOpen
        (S.inclPartialDiffeo k) rfl hxSource w
    rw [hFx, hmapv, hmapw]
    rfl
  change metricDerivNormSupOn (I := I)
      (metricSourceCompactSet (I := I) Φ k K) p
      (Diffeomorph.pullbackMetric (I := I) targetSeq F)
      sourceMetric sourceMetric < ε
  rw [hlim, metricDerivNormSupOn_pullback_image (I := I)]
  have hKsource : IsCompact (metricSourceCompactSet (I := I) Φ k K) :=
    metric_source_compact_set_is_compact (I := I) Φ k hK (hkSource k hkS)
  have hKtarget : IsCompact (F '' metricSourceCompactSet (I := I) Φ k K) :=
    hKsource.image F.continuous
  with_unfolding_all
    exact hkConvergence k hkC _ hKtarget

omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] in
def chainPointedRiemannianConvergence
    (j₀ : ℕ) (U : ∀ n, Opens (M (j₀ + n)))
    [∀ n, Nonempty (U n)] [∀ n, SigmaCompactSpace (U n)]
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hU : ∀ n k, (U n : Set (M (j₀ + n))) ⊆
      (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k).source)
    (hmap : ∀ n,
      (chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1 :
        M (j₀ + n) → M (j₀ + (n + 1))) '' (U n : Set (M (j₀ + n))) ⊆
        (U (n + 1) : Set (M (j₀ + (n + 1)))))
    (gInf : ∀ n, SmoothRiemannianMetric I (U n))
    (hstep : ∀ n,
      let F : U n → U (n + 1) := PartialDiffeomorph.opensMap
        (chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1) (hmap n)
      ∀ (x : U n) (v w : TangentSpace I x),
        (gInf n).inner x v w =
          (gInf (n + 1)).inner (F x)
            (mfderiv I I F x v) (mfderiv I I F x w))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n →
        letI : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
          (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
        ∀ l q : ℕ, q ≤ p → ∀ x : U n,
          metricDerivNorm (I := I) q
            (chainPullbackSeq (I := I) Ψ g (U n) (hU n) l)
            (gInf n) (gInf n) x ≤ ε)
    (O₀ : U 0) :
    let S := chainBallSystem (I := I) j₀ U Ψ hU hmap
    let gSeq : ∀ n, SmoothRiemannianMetric I (U n) := fun n =>
      chainPullbackSeq (I := I) Ψ g (U n) (hU n) 0
    let hgInf : S.MetricCocycle gInf :=
      chain_metric_cocycle (I := I) j₀ U Ψ hU hmap gInf hstep
    PointedRiemannianConverges (I := I)
      (factorSeq S O₀ gSeq) (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf) id
      (limitConvergenceMapsOf S O₀ gSeq gInf hgInf) := by
  let S := chainBallSystem (I := I) j₀ U Ψ hU hmap
  let gSeq : ∀ n, SmoothRiemannianMetric I (U n) := fun n =>
    chainPullbackSeq (I := I) Ψ g (U n) (hU n) 0
  let hgInf : S.MetricCocycle gInf :=
    chain_metric_cocycle (I := I) j₀ U Ψ hU hmap gInf hstep
  apply limitPointedRiemannianConvergence (I := I) S O₀ gSeq gInf hgInf
  intro ε hε p
  obtain ⟨n₀, hn₀⟩ := chain_pullback_metric_deriv_norm_sup_lt
    (I := I) j₀ U Ψ g hU gInf hclose ε hε p
  refine ⟨n₀, fun n hn K _ => ?_⟩
  simpa only [gSeq] using hn₀ n hn 0 K

omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] in
def chainAmbientPointedRiemannianConvergence
    (j₀ : ℕ) (U : ∀ n, Opens (M (j₀ + n)))
    [∀ n, Nonempty (U n)] [∀ n, SigmaCompactSpace (U n)]
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hU : ∀ n k, (U n : Set (M (j₀ + n))) ⊆
      (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k).source)
    (hmap : ∀ n,
      (chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1 :
        M (j₀ + n) → M (j₀ + (n + 1))) '' (U n : Set (M (j₀ + n))) ⊆
        (U (n + 1) : Set (M (j₀ + (n + 1)))))
    (gInf : ∀ n, SmoothRiemannianMetric I (U n))
    (hstep : ∀ n,
      let F : U n → U (n + 1) := PartialDiffeomorph.opensMap
        (chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1) (hmap n)
      ∀ (x : U n) (v w : TangentSpace I x),
        (gInf n).inner x v w =
          (gInf (n + 1)).inner (F x)
            (mfderiv I I F x v) (mfderiv I I F x w))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n →
        letI : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
          (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
        ∀ l q : ℕ, q ≤ p → ∀ x : U n,
          metricDerivNorm (I := I) q
            (chainPullbackSeq (I := I) Ψ g (U n) (hU n) l)
            (gInf n) (gInf n) x ≤ ε)
    (O₀ : U 0) :
    let S := chainBallSystem (I := I) j₀ U Ψ hU hmap
    let hgInf : S.MetricCocycle gInf :=
      chain_metric_cocycle (I := I) j₀ U Ψ hU hmap gInf hstep
    PointedRiemannianConverges (I := I)
      (chainAmbientSeq (I := I) j₀ U S O₀ g)
      (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf) id
      (chainAmbientMaps (I := I) j₀ U S O₀ g gInf hgInf) := by
  let S := chainBallSystem (I := I) j₀ U Ψ hU hmap
  let hgInf : S.MetricCocycle gInf :=
    chain_metric_cocycle (I := I) j₀ U Ψ hU hmap gInf hstep
  apply ambientPointedRiemannianConvergence (I := I) j₀ U S O₀ g gInf hgInf
  intro ε hε p
  obtain ⟨n₀, hn₀⟩ := chain_pullback_metric_deriv_norm_sup_lt
    (I := I) j₀ U Ψ g hU gInf hclose ε hε p
  refine ⟨n₀, fun n hn K _ => ?_⟩
  rw [← chain_pullback_zero (I := I) Ψ g (U n) (hU n)]
  exact hn₀ n hn 0 K

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
def tailAmbientPointedRiemannianConvergence
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (hbase : ∀ j, (Ψ j : M j → M (j + 1)) (b j) = b (j + 1))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hnorm : ∀ j (x : M j) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g j).inner x v v)))
    (j₀ : ℕ)
    (D₀ : ∀ n k, PartialDiffeomorphMetricApproximation (I := I)
      (Metric.closedBall (b (j₀ + n)) ((2 : ℝ) ^ (j₀ + n))) (1 / 2) 0
      (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k)
      (g (j₀ + n)) (g ((j₀ + n) + k)))
    (hU : ∀ n k,
      (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n) : Set (M (j₀ + n))) ⊆
        (chainComp (I := I) (Mf := M) Ψ (j₀ + n) k).source)
    (hmap : ∀ n,
      (chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1 :
        M (j₀ + n) → M (j₀ + (n + 1))) ''
          (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n) : Set (M (j₀ + n))) ⊆
        (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + (n + 1)) :
          Set (M (j₀ + (n + 1)))))
    (gInf : ∀ n, SmoothRiemannianMetric I
      (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)))
    (hstep : ∀ n,
      let F : ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n) →
          ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + (n + 1)) :=
        PartialDiffeomorph.opensMap
          (chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1) (hmap n)
      ∀ (x : ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n))
        (v w : TangentSpace I x),
        (gInf n).inner x v w =
          (gInf (n + 1)).inner (F x)
            (mfderiv I I F x v) (mfderiv I I F x w))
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
    letI : ∀ n, Nonempty (tailBallOpen b j₀ n) := fun n => tail_ball_nonempty b j₀ n
    letI : ∀ n, SigmaCompactSpace (tailBallOpen b j₀ n) := fun n =>
      isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I (tailBallOpen b j₀ n).isOpen)
    let S := tailBallSystem (I := I) b Ψ hbase g hnorm j₀ D₀
    let gTail := tailMetric (I := I) b j₀ gInf
    let hgTail : S.MetricCocycle gTail :=
      tail_ball_system_metric_cocycle (I := I) b Ψ hbase g hnorm j₀ D₀ hU hmap gInf hstep
    PointedRiemannianConverges (I := I)
      (chainAmbientSeq (I := I) j₀ (tailBallOpen b j₀) S (tailCenter b j₀ 0) g)
      (pointedDirectLimitOfMetricCocycle S (tailCenter b j₀ 0) gTail hgTail) id
      (chainAmbientMaps (I := I) j₀ (tailBallOpen b j₀) S
        (tailCenter b j₀ 0) g gTail hgTail) := by
  letI : ∀ n, Nonempty (tailBallOpen b j₀ n) := fun n => tail_ball_nonempty b j₀ n
  letI : ∀ n, SigmaCompactSpace (tailBallOpen b j₀ n) := fun n =>
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (tailBallOpen b j₀ n).isOpen)
  let S := tailBallSystem (I := I) b Ψ hbase g hnorm j₀ D₀
  let gTail := tailMetric (I := I) b j₀ gInf
  let hgTail : S.MetricCocycle gTail :=
    tail_ball_system_metric_cocycle (I := I) b Ψ hbase g hnorm j₀ D₀ hU hmap gInf hstep
  apply ambientPointedRiemannianConvergence (I := I) j₀ (tailBallOpen b j₀) S
    (tailCenter b j₀ 0) g gTail hgTail
  intro ε hε p
  obtain ⟨n₀, hn₀⟩ := tail_metric_deriv_norm_sup_lt (I := I) b j₀ Ψ g hU gInf hclose ε hε p
  exact ⟨n₀, fun n hn K _ => hn₀ n hn K⟩


end ApproxData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/Convergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Compactness/Construction.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff Topology

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable [I.Boundaryless]
variable [NeZero (Module.finrank ℝ E)]

def HasLimitReferenceMetric
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq}
    (C : PointedRiemannianConverges (I := I) X L subseq Phi) : Prop :=
  forall k : Nat,
    let D := C.metrics.domain k
    letI : TopologicalSpace (MetricSourceDomain (I := I) Phi k) := D.topology
    letI : ChartedSpace H (MetricSourceDomain (I := I) Phi k) := D.charted
    letI : IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) := D.smooth
    D.referenceMetric = D.limitMetric

def HasUniformPullbackMetricBounds
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq}
    (C : PointedRiemannianConverges (I := I) X L subseq Phi) : Prop :=
  (exists Crel : Real, 1 <= Crel ∧
    forall k : Nat,
      let D := C.metrics.domain k
      letI : TopologicalSpace (MetricSourceDomain (I := I) Phi k) := D.topology
      letI : ChartedSpace H (MetricSourceDomain (I := I) Phi k) := D.charted
      letI : IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) := D.smooth
      MetricUniformEquivalentOn (I := I)
        (Set.univ : Set (MetricSourceDomain (I := I) Phi k))
        D.limitMetric D.pullbackMetric Crel) ∧
  (forall q : Nat, exists Cq : Real, 0 <= Cq ∧
    forall (k : Nat) (x : MetricSourceDomain (I := I) Phi k),
      let D := C.metrics.domain k
      letI : TopologicalSpace (MetricSourceDomain (I := I) Phi k) := D.topology
      letI : ChartedSpace H (MetricSourceDomain (I := I) Phi k) := D.charted
      letI : T2Space (MetricSourceDomain (I := I) Phi k) := D.t2
      letI : IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) := D.smooth
      letI : SigmaCompactSpace (MetricSourceDomain (I := I) Phi k) := D.sigmaCompact
      metricCovDerivNorm (I := I) q D.pullbackMetric D.limitMetric x <= Cq)

structure ConvergentMetricChain
    {M : ℕ → Type u} [∀ j, MetricSpace (M j)] [∀ j, ChartedSpace H (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, SigmaCompactSpace (M j)] [∀ j, T2Space (M j)]
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j)) where
  start : ℕ
  one_le_start : 1 ≤ start
  zeroOrderApproximation : ∀ n k, PartialDiffeomorphMetricApproximation (I := I)
    (Metric.closedBall (b (start + n)) ((2 : ℝ) ^ (start + n))) (1 / 2) 0
    (chainComp (I := I) (Mf := M) Ψ (start + n) k)
    (g (start + n)) (g ((start + n) + k))
  sourceCoverage : ∀ n k,
    (ballOpen b (fun s => (2 : ℝ) ^ s) (start + n) : Set (M (start + n))) ⊆
      (chainComp (I := I) (Mf := M) Ψ (start + n) k).source
  successorCoverage : ∀ n,
    (chainComp (I := I) (Mf := M) Ψ (start + n) 1 :
      M (start + n) → M (start + (n + 1))) ''
        (ballOpen b (fun s => (2 : ℝ) ^ s) (start + n) : Set (M (start + n))) ⊆
      (ballOpen b (fun s => (2 : ℝ) ^ s) (start + (n + 1)) :
        Set (M (start + (n + 1))))
  limitMetric : ∀ n, SmoothRiemannianMetric I
    (ballOpen b (fun s => (2 : ℝ) ^ s) (start + n))
  derivativesConverge : ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
    ∀ n : ℕ, n₀ ≤ n →
      letI : SigmaCompactSpace
          (ballOpen b (fun s => (2 : ℝ) ^ s) (start + n)) :=
        isSigmaCompact_iff_sigmaCompactSpace.mp
          (Geometry.isSigmaCompact_of_isOpen I
            (ballOpen b (fun s => (2 : ℝ) ^ s) (start + n)).isOpen)
      ∀ l q : ℕ, q ≤ p →
        ∀ x : ballOpen b (fun s => (2 : ℝ) ^ s) (start + n),
          metricDerivNorm (I := I) q
            (chainPullbackSeq (I := I) Ψ g
              (ballOpen b (fun s => (2 : ℝ) ^ s) (start + n)) (sourceCoverage n) l)
            (limitMetric n) (limitMetric n) x ≤ ε
  successorIsometry : ∀ n,
    let F : ballOpen b (fun s => (2 : ℝ) ^ s) (start + n) →
        ballOpen b (fun s => (2 : ℝ) ^ s) (start + (n + 1)) :=
      PartialDiffeomorph.opensMap
        (chainComp (I := I) (Mf := M) Ψ (start + n) 1)
          (successorCoverage n)
    ∀ (x : ballOpen b (fun s => (2 : ℝ) ^ s) (start + n))
      (v w : TangentSpace I x),
      (limitMetric n).inner x v w =
        (limitMetric (n + 1)).inner (F x)
          (mfderiv I I F x v) (mfderiv I I F x w)

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem ConvergentMetricChain.tail_metric_derivatives_converge
    {M : ℕ → Type u} [∀ j, MetricSpace (M j)] [∀ j, ChartedSpace H (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, SigmaCompactSpace (M j)] [∀ j, T2Space (M j)]
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (D : ConvergentMetricChain (I := I) b Ψ g) :
    ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
      ∀ n, n₀ ≤ n → ∀ q, q ≤ p → ∀ x : tailBallOpen b D.start n,
        metricDerivNorm (I := I) q
          ((g (D.start + n)).restrictOpen (I := I) (tailBallOpen b D.start n))
          (tailMetric (I := I) b D.start D.limitMetric n)
          (tailMetric (I := I) b D.start D.limitMetric n) x ≤ ε := by
  intro ε hε p
  obtain ⟨n₀, hn₀⟩ := D.derivativesConverge ε hε p
  refine ⟨n₀, fun n hn q hqp x => ?_⟩
  let U := ballOpen b (fun s => (2 : ℝ) ^ s) (D.start + n)
  let V := tailBallOpen b D.start n
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  let inc : V → U := TopologicalSpace.Opens.inclusion
    (tail_ball_le_large b D.start n)
  have hbig := hn₀ n hn 0 q hqp (inc x)
  rw [chain_pullback_zero (I := I) Ψ g U (D.sourceCoverage n)] at hbig
  calc
    metricDerivNorm (I := I) q
        ((g (D.start + n)).restrictOpen (I := I) V)
        (tailMetric (I := I) b D.start D.limitMetric n)
        (tailMetric (I := I) b D.start D.limitMetric n) x =
      metricDerivNorm (I := I) q
        ((g (D.start + n)).restrictOpen (I := I) U)
        (D.limitMetric n) (D.limitMetric n) (inc x) := by
          simpa only [U, V, inc, tailMetric,
            SmoothRiemannianMetric.restrictOpen_flat] using
            metricDerivNorm_flat (I := I) (tail_ball_le_large b D.start n)
              ((g (D.start + n)).restrictOpen (I := I) U)
              (D.limitMetric n) (D.limitMetric n) q x
    _ ≤ ε := hbig

private def tailCollar
    {M : ℕ → Type u} [∀ j, MetricSpace (M j)]
    (b : ∀ j, M j) (j₀ n : ℕ) :
    Set (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)) :=
  {x | dist (x : M (j₀ + n)) (b (j₀ + n)) ≤ (2 : ℝ) ^ n}

private theorem tailCollar_compact
    {M : ℕ → Type u} [∀ j, MetricSpace (M j)] [∀ j, ProperSpace (M j)]
    (b : ∀ j, M j) (j₀ n : ℕ) (hj₀ : 1 ≤ j₀) :
    IsCompact (tailCollar b j₀ n) := by
  rw [Subtype.isCompact_iff]
  have hpow : (2 : ℝ) ^ n < (2 : ℝ) ^ (j₀ + n) := by
    apply pow_lt_pow_right₀ one_lt_two
    omega
  have hval : Subtype.val '' tailCollar b j₀ n =
      Metric.closedBall (b (j₀ + n)) ((2 : ℝ) ^ n) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [tailCollar, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_comm] using hx
    · intro hy
      have hy' : dist y (b (j₀ + n)) ≤ (2 : ℝ) ^ n := by
        simpa only [Metric.mem_closedBall, dist_comm] using hy
      refine ⟨⟨y, ?_⟩, ?_, rfl⟩
      · change dist y (b (j₀ + n)) < (2 : ℝ) ^ (j₀ + n)
        exact hy'.trans_lt hpow
      · exact hy'
  rw [hval]
  exact isCompact_closedBall _ _

private theorem tailBall_mem
    {M : ℕ → Type u} [∀ j, MetricSpace (M j)]
    (b : ∀ j, M j) (j₀ n : ℕ) (x : tailBallOpen b j₀ n) :
    TopologicalSpace.Opens.inclusion (tail_ball_le_large b j₀ n) x ∈
      tailCollar b j₀ n := by
  change dist (x : M (j₀ + n)) (b (j₀ + n)) ≤ (2 : ℝ) ^ n
  exact x.2.le

def HasUniformMetricChainBounds
    {M : ℕ → Type u} [∀ j, MetricSpace (M j)] [∀ j, ChartedSpace H (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, SigmaCompactSpace (M j)] [∀ j, T2Space (M j)]
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (D : ConvergentMetricChain (I := I) b Ψ g) : Prop :=
  (∃ Crel : ℝ, 1 ≤ Crel ∧ ∀ n : ℕ,
    MetricUniformEquivalentOn (I := I)
      (Set.univ : Set (tailBallOpen b D.start n))
      (tailMetric (I := I) b D.start D.limitMetric n)
      ((g (D.start + n)).restrictOpen (I := I) (tailBallOpen b D.start n)) Crel) ∧
  (∀ q : ℕ, ∃ Cq : ℝ, 0 ≤ Cq ∧
    ∀ (n : ℕ) (x : tailBallOpen b D.start n),
      metricCovDerivNorm (I := I) q
        ((g (D.start + n)).restrictOpen (I := I) (tailBallOpen b D.start n))
        (tailMetric (I := I) b D.start D.limitMetric n) x ≤ Cq)

omit [I.Boundaryless] in
omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private theorem alignedProper
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)} (k : ℕ)
    (P : ProperMetricOn (I := I) (X.obj k)) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : MetricSpace (X.obj k).M := ProperMetricOn.alignedMetricSpace (X.obj k) P
    ProperSpace (X.obj k).M := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : MetricSpace (X.obj k).M := ProperMetricOn.alignedMetricSpace (X.obj k) P
  constructor
  intro x r
  have hcompact :
      @IsCompact (X.obj k).M
        P.ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (letI : MetricSpace (X.obj k).M := P.ms
         Metric.closedBall x r) := by
    let : MetricSpace (X.obj k).M := P.ms
    let : ProperSpace (X.obj k).M := P.proper
    exact isCompact_closedBall x r
  rw [ProperMetricOn.top_eq (X.obj k) P] at hcompact
  exact hcompact

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
noncomputable def tailMemberMaps
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, ProperMetricOn (I := I) (X.obj k)) (σ : ℕ → ℕ) :
    letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
    letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
    letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
    letI : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
    letI : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
    letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j =>
      ProperMetricOn.alignedMetricSpace (X.obj (σ j)) (P (σ j))
    letI : ∀ j, IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.obj (σ j)).M := fun j => by
      change IsManifold I ∞ (X.obj (σ j)).M
      infer_instance
    letI : ∀ j, Bundle.RiemannianBundle
        (fun x : (X.obj (σ j)).M => TangentSpace I x) :=
      fun j => (X.obj (σ j)).riemBundle
    letI : ∀ j, IsRiemannianManifold I (X.obj (σ j)).M := fun j => by
      refine ⟨fun x y => ?_⟩
      have hreal := (P (σ j)).realizes x y
      rw [edist_dist, ← hreal]
      rfl
    ∀ (Ψ : ∀ j, PartialDiffeomorph I I (X.obj (σ j)).M
        (X.obj (σ (j + 1))).M (∞ : WithTop ℕ∞))
      (hbase : ∀ j, (Ψ j : (X.obj (σ j)).M → (X.obj (σ (j + 1))).M)
        (X.obj (σ j)).basepoint = (X.obj (σ (j + 1))).basepoint)
      (j₀ : ℕ)
      (D₀ : ∀ n k, PartialDiffeomorphMetricApproximation (I := I)
        (Metric.closedBall (X.obj (σ (j₀ + n))).basepoint ((2 : ℝ) ^ (j₀ + n)))
        (1 / 2) 0
        (chainComp (I := I) (Mf := fun j => (X.obj (σ j)).M) Ψ (j₀ + n) k)
        (X.obj (σ (j₀ + n))).metric (X.obj (σ ((j₀ + n) + k))).metric),
      let b := fun j => (X.obj (σ j)).basepoint
      let g := fun j => (X.obj (σ j)).metric
      letI : ∀ n, Nonempty (tailBallOpen b j₀ n) := fun n => tail_ball_nonempty b j₀ n
      let S := tailBallSystem (I := I) b Ψ hbase g (by
        intro j x v
        with_unfolding_all exact
          (DifferentialGeometry.Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) (g j) x v)) j₀ D₀
      letI : ∀ n, SigmaCompactSpace (tailBallOpen b j₀ n) := fun n =>
        isSigmaCompact_iff_sigmaCompactSpace.mp
          (Geometry.isSigmaCompact_of_isOpen I (tailBallOpen b j₀ n).isOpen)
      ∀ (gTail : ∀ n, SmoothRiemannianMetric I (tailBallOpen b j₀ n))
        (hgTail : S.MetricCocycle gTail),
        PointedRiemannianConvergenceMaps (I := I) X
          (pointedDirectLimitOfMetricCocycle S (tailCenter b j₀ 0) gTail hgTail)
          (fun n => σ (j₀ + n)) := by
  letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
  letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
  letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
  letI : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
  letI : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
  letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j =>
    ProperMetricOn.alignedMetricSpace (X.obj (σ j)) (P (σ j))
  letI : ∀ j, IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.obj (σ j)).M := fun j => by
    change IsManifold I ∞ (X.obj (σ j)).M
    infer_instance
  letI : ∀ j, Bundle.RiemannianBundle
      (fun x : (X.obj (σ j)).M => TangentSpace I x) :=
    fun j => (X.obj (σ j)).riemBundle
  letI : ∀ j, IsRiemannianManifold I (X.obj (σ j)).M := fun j => by
    refine ⟨fun x y => ?_⟩
    have hreal := (P (σ j)).realizes x y
    rw [edist_dist, ← hreal]
    rfl
  intro Ψ hbase j₀ D₀
  let b := fun j => (X.obj (σ j)).basepoint
  let g := fun j => (X.obj (σ j)).metric
  letI : ∀ n, Nonempty (tailBallOpen b j₀ n) := fun n => tail_ball_nonempty b j₀ n
  let S := tailBallSystem (I := I) b Ψ hbase g (by
    intro j x v
    with_unfolding_all exact
      (DifferentialGeometry.Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := I) (g j) x v)) j₀ D₀
  letI : ∀ n, SigmaCompactSpace (tailBallOpen b j₀ n) := fun n =>
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (tailBallOpen b j₀ n).isOpen)
  dsimp only
  intro gTail hgTail
  let Φ : ∀ n, PartialDiffeomorph I I S.toSeqSystem.Lim
      (X.obj (σ (j₀ + n))).M (∞ : WithTop ℕ∞) := fun n =>
    PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo n) rfl
  refine
    { partialDiffeomorph := Φ
      source_exhausts := ?_
      base_mem := fun n => ?_
      basepoint_map := fun n => ?_ }
  · change ExhaustsByOpen (fun k => Set.range (S.toSeqSystem.incl k))
    exact range_exhausts S
  · change S.toSeqSystem.incl 0 (tailCenter b j₀ 0) ∈
      Set.range (S.toSeqSystem.incl n)
    exact ⟨S.toSeqSystem.map (Nat.zero_le n) (tailCenter b j₀ 0),
      S.toSeqSystem.incl_comp (Nat.zero_le n) (tailCenter b j₀ 0)⟩
  · calc
      Φ n (S.toSeqSystem.incl 0 (tailCenter b j₀ 0)) =
          (S.toSeqSystem.map (Nat.zero_le n) (tailCenter b j₀ 0) :
            (X.obj (σ (j₀ + n))).M) :=
        congrArg Subtype.val
          (S.invIncl_incl_le (Nat.zero_le n) (tailCenter b j₀ 0))
      _ = (X.obj (σ (j₀ + n))).basepoint := by
        exact congrArg Subtype.val
          (tail_ball_system_map_center (I := I) b Ψ hbase g (by
            intro j x v
            with_unfolding_all exact
              (Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
                (I := I) (g j) x v)) j₀ D₀ n)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
noncomputable def tailMemberConvergence
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, ProperMetricOn (I := I) (X.obj k)) (σ : ℕ → ℕ) :
    letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
    letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
    letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
    letI : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
    letI : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
    letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j =>
      ProperMetricOn.alignedMetricSpace (X.obj (σ j)) (P (σ j))
    letI : ∀ j, IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.obj (σ j)).M := fun j => by
      change IsManifold I ∞ (X.obj (σ j)).M
      infer_instance
    letI : ∀ j, Bundle.RiemannianBundle
        (fun x : (X.obj (σ j)).M => TangentSpace I x) :=
      fun j => (X.obj (σ j)).riemBundle
    letI : ∀ j, IsRiemannianManifold I (X.obj (σ j)).M := fun j => by
      refine ⟨fun x y => ?_⟩
      have hreal := (P (σ j)).realizes x y
      rw [edist_dist, ← hreal]
      rfl
    ∀ (Ψ : ∀ j, PartialDiffeomorph I I (X.obj (σ j)).M
        (X.obj (σ (j + 1))).M (∞ : WithTop ℕ∞))
      (hbase : ∀ j, (Ψ j : (X.obj (σ j)).M → (X.obj (σ (j + 1))).M)
        (X.obj (σ j)).basepoint = (X.obj (σ (j + 1))).basepoint)
      (j₀ : ℕ)
      (D₀ : ∀ n k, PartialDiffeomorphMetricApproximation (I := I)
        (Metric.closedBall (X.obj (σ (j₀ + n))).basepoint ((2 : ℝ) ^ (j₀ + n)))
        (1 / 2) 0
        (chainComp (I := I) (Mf := fun j => (X.obj (σ j)).M) Ψ (j₀ + n) k)
        (X.obj (σ (j₀ + n))).metric (X.obj (σ ((j₀ + n) + k))).metric),
      let b := fun j => (X.obj (σ j)).basepoint
      let g := fun j => (X.obj (σ j)).metric
      letI : ∀ n, Nonempty (tailBallOpen b j₀ n) := fun n => tail_ball_nonempty b j₀ n
      let S := tailBallSystem (I := I) b Ψ hbase g (by
        intro j x v
        with_unfolding_all exact
          (DifferentialGeometry.Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) (g j) x v)) j₀ D₀
      letI : ∀ n, SigmaCompactSpace (tailBallOpen b j₀ n) := fun n =>
        isSigmaCompact_iff_sigmaCompactSpace.mp
          (Geometry.isSigmaCompact_of_isOpen I (tailBallOpen b j₀ n).isOpen)
      ∀ (gTail : ∀ n, SmoothRiemannianMetric I (tailBallOpen b j₀ n))
        (hgTail : S.MetricCocycle gTail),
        PointedRiemannianConverges (I := I)
            (chainAmbientSeq (I := I) j₀ (tailBallOpen b j₀) S
              (tailCenter b j₀ 0) g)
            (pointedDirectLimitOfMetricCocycle S (tailCenter b j₀ 0) gTail hgTail) id
            (chainAmbientMaps (I := I) j₀ (tailBallOpen b j₀) S
              (tailCenter b j₀ 0) g gTail hgTail) →
          PointedRiemannianConverges (I := I) X
            (pointedDirectLimitOfMetricCocycle S (tailCenter b j₀ 0) gTail hgTail)
            (fun n => σ (j₀ + n))
            (tailMemberMaps (I := I) P σ Ψ hbase j₀ D₀ gTail hgTail) := by
  letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
  letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
  letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
  letI : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
  letI : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
  letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j =>
    ProperMetricOn.alignedMetricSpace (X.obj (σ j)) (P (σ j))
  letI : ∀ j, IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.obj (σ j)).M := fun j => by
    change IsManifold I ∞ (X.obj (σ j)).M
    infer_instance
  letI : ∀ j, Bundle.RiemannianBundle
      (fun x : (X.obj (σ j)).M => TangentSpace I x) :=
    fun j => (X.obj (σ j)).riemBundle
  letI : ∀ j, IsRiemannianManifold I (X.obj (σ j)).M := fun j => by
    refine ⟨fun x y => ?_⟩
    have hreal := (P (σ j)).realizes x y
    rw [edist_dist, ← hreal]
    rfl
  intro Ψ hbase j₀ D₀
  let b := fun j => (X.obj (σ j)).basepoint
  let g := fun j => (X.obj (σ j)).metric
  letI : ∀ n, Nonempty (tailBallOpen b j₀ n) := fun n => tail_ball_nonempty b j₀ n
  let S := tailBallSystem (I := I) b Ψ hbase g (by
    intro j x v
    with_unfolding_all exact
      (DifferentialGeometry.Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := I) (g j) x v)) j₀ D₀
  letI : ∀ n, SigmaCompactSpace (tailBallOpen b j₀ n) := fun n =>
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (tailBallOpen b j₀ n).isOpen)
  dsimp only
  intro gTail hgTail C
  let XTail := X.subseq (fun n => σ (j₀ + n))
  let bTail : ∀ n, (XTail.obj n).M := fun n =>
    (S.toSeqSystem.map (Nat.zero_le n) (tailCenter b j₀ 0) :
      (X.obj (σ (j₀ + n))).M)
  let L := pointedDirectLimitOfMetricCocycle S (tailCenter b j₀ 0) gTail hgTail
  let Φr : PointedRiemannianConvergenceMaps (I := I) (XTail.repoint bTail) L id := by
    change PointedRiemannianConvergenceMaps (I := I)
      (chainAmbientSeq (I := I) j₀ (tailBallOpen b j₀) S
        (tailCenter b j₀ 0) g) L id
    exact chainAmbientMaps (I := I) j₀ (tailBallOpen b j₀) S
      (tailCenter b j₀ 0) g gTail hgTail
  have hbase' : ∀ n,
      letI : TopologicalSpace L.M := L.topology
      letI : ChartedSpace H L.M := L.charted
      letI : TopologicalSpace (XTail.obj (id n)).M := (XTail.obj (id n)).topology
      letI : ChartedSpace H (XTail.obj (id n)).M := (XTail.obj (id n)).charted
      Φr.partialDiffeomorph n L.basepoint = (XTail.obj (id n)).basepoint := by
    intro n
    with_unfolding_all
      change ((Function.invFun (S.toSeqSystem.incl n)
          (S.toSeqSystem.incl 0 (tailCenter b j₀ 0)) :
            tailBallOpen b j₀ n) :
          (X.obj (σ (j₀ + n))).M) =
        (X.obj (σ (j₀ + n))).basepoint
    have hfirst :=
      congrArg Subtype.val
        (S.invIncl_incl_le (Nat.zero_le n) (tailCenter b j₀ 0))
    with_unfolding_all rw [hfirst]
    exact congrArg Subtype.val
      (tail_ball_system_map_center (I := I) b Ψ hbase g (by
        intro j x v
        with_unfolding_all exact
          (Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) (g j) x v)) j₀ D₀ n)
  have Cr : PointedRiemannianConverges (I := I) (XTail.repoint bTail) L id Φr := by
    change PointedRiemannianConverges (I := I)
      (chainAmbientSeq (I := I) j₀ (tailBallOpen b j₀) S
        (tailCenter b j₀ 0) g) L id
      (chainAmbientMaps (I := I) j₀ (tailBallOpen b j₀) S
        (tailCenter b j₀ 0) g gTail hgTail)
    exact C
  have Cu := Cr.unrepoint bTail hbase'
  exact Cu.ofSubseq (fun n => σ (j₀ + n))

namespace CanonicalMetricCompactness

noncomputable def canonicalReferenceMetric
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    (Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq) (k : Nat) :
    letI : TopologicalSpace (MetricSourceDomain (I := I) Phi k) :=
      metricSourceDomainTopology (I := I) Phi k
    letI : ChartedSpace H (MetricSourceDomain (I := I) Phi k) :=
      metricSourceDomainChartedSpace (I := I) Phi k
    letI : IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) :=
      metric_source_domain_smooth (I := I) Phi k
    SmoothRiemannianMetric I (MetricSourceDomain (I := I) Phi k) := by
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace H L.M := L.charted
  letI : T2Space L.M := L.t2
  letI : IsManifold I ∞ L.M := L.smooth
  letI : SigmaCompactSpace L.M := L.sigmaCompact
  letI : TopologicalSpace (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainTopology (I := I) Phi k
  letI : ChartedSpace H (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainChartedSpace (I := I) Phi k
  letI : T2Space (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_t2 (I := I) Phi k
  letI : IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_smooth (I := I) Phi k
  letI : SigmaCompactSpace (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_sigma_compact (I := I) Phi k (PointedRiemannianConvergenceMaps.isSigmaCompact_source (I := I) Phi k)
  exact L.metric.restrictOpen (I := I) (metricSourceOpenSubset (I := I) Phi k)

noncomputable def canonicalSourceData
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    (Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq) (k : Nat) :
    MetricSourceData (I := I) Phi k :=
  MetricSourceData.ofRestrictPullback (I := I)
    (Φ := Phi) (k := k) (PointedRiemannianConvergenceMaps.isSigmaCompact_source (I := I) Phi k)
    (canonicalReferenceMetric (I := I) Phi k)

end CanonicalMetricCompactness

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
private theorem chain_limit_metric_eq_pullback
    {M : ℕ → Type u} [∀ j, MetricSpace (M j)] [∀ j, ChartedSpace H (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, SigmaCompactSpace (M j)] [∀ j, T2Space (M j)]
    (j₀ : ℕ) (U : ∀ n, TopologicalSpace.Opens (M (j₀ + n))) [∀ n, Nonempty (U n)]
    [∀ n, SigmaCompactSpace (U n)]
    (S : SmoothSeqSystem I (fun n => U n)) (O₀ : U 0)
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (gInf : ∀ n, SmoothRiemannianMetric I (U n))
    (hgInf : S.MetricCocycle gInf) (k : ℕ) :
    let Φ := chainAmbientMaps (I := I) j₀ U S O₀ g gInf hgInf
    let D := CanonicalMetricCompactness.canonicalSourceData (I := I) Φ k
    letI : TopologicalSpace (MetricSourceDomain (I := I) Φ k) := D.topology
    letI : ChartedSpace H (MetricSourceDomain (I := I) Φ k) := D.charted
    letI : T2Space (MetricSourceDomain (I := I) Φ k) := D.t2
    letI : IsManifold I ∞ (MetricSourceDomain (I := I) Φ k) := D.smooth
    letI : SigmaCompactSpace (MetricSourceDomain (I := I) Φ k) := D.sigmaCompact
    D.limitMetric = Diffeomorph.pullbackMetric (I := I) (gInf k)
      (metricSourceTargetDiffeomorph (I := I) Φ k) := by
  let Φ := chainAmbientMaps (I := I) j₀ U S O₀ g gInf hgInf
  let D := CanonicalMetricCompactness.canonicalSourceData (I := I) Φ k
  let : TopologicalSpace (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M :=
    (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).topology
  let : ChartedSpace H (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M :=
    (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).charted
  let : TopologicalSpace
      ((chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).M :=
    ((chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).topology
  let : ChartedSpace H
      ((chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).M :=
    ((chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).charted
  let : TopologicalSpace (MetricSourceDomain (I := I) Φ k) := D.topology
  let : ChartedSpace H (MetricSourceDomain (I := I) Φ k) := D.charted
  let : T2Space (MetricSourceDomain (I := I) Φ k) := D.t2
  let : IsManifold I ∞ (MetricSourceDomain (I := I) Φ k) := D.smooth
  let : SigmaCompactSpace (MetricSourceDomain (I := I) Φ k) := D.sigmaCompact
  let : TopologicalSpace (MetricTargetDomain (I := I) Φ k) :=
    metricTargetDomainTopology (I := I) Φ k
  let : ChartedSpace H (MetricTargetDomain (I := I) Φ k) :=
    metricTargetDomainChartedSpace (I := I) Φ k
  let : T2Space (MetricTargetDomain (I := I) Φ k) :=
    metric_target_domain_t2 (I := I) Φ k
  let : IsManifold I ∞ (MetricTargetDomain (I := I) Φ k) :=
    metric_target_domain_smooth (I := I) Φ k
  let : SigmaCompactSpace (MetricTargetDomain (I := I) Φ k) :=
    metric_target_domain_sigma_compact (I := I) Φ k (PointedRiemannianConvergenceMaps.isSigmaCompact_target (I := I) Φ k)
  let F := metricSourceTargetDiffeomorph (I := I) Φ k
  have metric_ext : ∀ (g₁ g₂ : SmoothRiemannianMetric I
      (MetricSourceDomain (I := I) Φ k)),
      (∀ (x : MetricSourceDomain (I := I) Φ k) (v w : TangentSpace I x),
        g₁.inner x v w = g₂.inner x v w) → g₁ = g₂ := by
    intro g₁ g₂ h
    obtain ⟨i₁, s₁, p₁, b₁, c₁⟩ := g₁
    obtain ⟨i₂, s₂, p₂, b₂, c₂⟩ := g₂
    have hi : i₁ = i₂ :=
      funext fun x => ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => h x v w
    subst hi
    rfl
  apply metric_ext
  intro x v w
  let z : (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M := x
  with_unfolding_all
    change (S.limitMetric gInf hgInf).inner
      z v w =
    (gInf k).inner (F x : U k)
      (mfderiv I I F x v) (mfderiv I I F x w)
  have hz : z ∈ Set.range (S.toSeqSystem.incl k) := x.2
  rw [S.limitMetric_of_mem gInf hgInf k hz v w]
  with_unfolding_all
    change (gInf k).inner (Function.invFun (S.toSeqSystem.incl k) z)
        (mfderiv I I (Function.invFun (S.toSeqSystem.incl k)) z v)
        (mfderiv I I (Function.invFun (S.toSeqSystem.incl k)) z w) =
      (gInf k).inner
        (metricSourceTargetDiffeomorph (I := I) Φ k x : U k)
        (mfderiv I I (metricSourceTargetDiffeomorph (I := I) Φ k) x v)
        (mfderiv I I (metricSourceTargetDiffeomorph (I := I) Φ k) x w)
  have hFv :
      mfderiv I I (metricSourceTargetDiffeomorph (I := I) Φ k) x v =
        mfderiv I I (Φ.map k) z v := by
    convert! metric_source_target_diffeomorph_mfderiv (I := I) Φ k x v using 1
  have hFw :
      mfderiv I I (metricSourceTargetDiffeomorph (I := I) Φ k) x w =
        mfderiv I I (Φ.map k) z w := by
    convert! metric_source_target_diffeomorph_mfderiv (I := I) Φ k x w using 1
  rw [hFv, hFw]
  have hxSource : z ∈ (S.inclPartialDiffeo k).source := by
    change z ∈ Set.range (S.toSeqSystem.incl k)
    exact x.2
  have hFx : (F x : U k) = Function.invFun (S.toSeqSystem.incl k) z := by
    apply Subtype.ext
    have hmapPoint : Φ.map k z =
        ((Function.invFun (S.toSeqSystem.incl k) z : U k) : M (j₀ + k)) := rfl
    exact (metric_source_target_diffeomorph_apply (I := I) Φ k x).trans hmapPoint
  have hmapv : mfderiv I I (Φ.map k) z v =
      mfderiv I I
        (S.inclPartialDiffeo k : (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M → U k)
        z v := by
    change mfderiv I I
      (PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo k) rfl :
        (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M → M (j₀ + k)) z v = _
    exact PartialDiffeomorph.mfderiv_liftTargetOpen
      (S.inclPartialDiffeo k) rfl hxSource v
  have hmapw : mfderiv I I (Φ.map k) z w =
      mfderiv I I
        (S.inclPartialDiffeo k : (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M → U k)
        z w := by
    change mfderiv I I
      (PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo k) rfl :
        (pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M → M (j₀ + k)) z w = _
    exact PartialDiffeomorph.mfderiv_liftTargetOpen
      (S.inclPartialDiffeo k) rfl hxSource w
  rw [hFx, hmapv, hmapw]
  rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem covFlat_eq
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [T2Space U] [T2Space V]
    (h gRef : SmoothRiemannianMetric I U) (a : ℕ) (x : V) :
    metricCovDerivNorm (I := I) a
        (h.restrictOpenOfSubset (I := I) hVU)
        (gRef.restrictOpenOfSubset (I := I) hVU) x =
      metricCovDerivNorm (I := I) a h gRef
        (TopologicalSpace.Opens.inclusion hVU x) := by
  let W := nestedOpen (M := M) (U := U) (V := V)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  let : IsManifold I 1 V := IsManifold.of_le (I := I) (M := V) (n := ∞) (by decide)
  let : IsManifold I 2 V := IsManifold.of_le (I := I) (M := V) (n := ∞) (by decide)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) V := by
    change IsManifold I ∞ V
    infer_instance
  let : IsManifold I 1 W := IsManifold.of_le (I := I) (M := W) (n := ∞) (by decide)
  let : IsManifold I 2 W := IsManifold.of_le (I := I) (M := W) (n := ∞) (by decide)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) W := by
    change IsManifold I ∞ W
    infer_instance
  let F := flatNestedDiffeo (H := H) (I := I) (M := M) hVU
  rw [restrictSubset_pull (I := I) hVU h, restrictSubset_pull (I := I) hVU gRef]
  calc
    metricCovDerivNorm (I := I) a
        (Diffeomorph.pullbackMetric (I := I) (h.restrictOpen (I := I) W) F)
        (Diffeomorph.pullbackMetric (I := I) (gRef.restrictOpen (I := I) W) F) x =
      metricCovDerivNorm (I := I) a
        (h.restrictOpen (I := I) W) (gRef.restrictOpen (I := I) W) (F x) :=
      metricCovDerivNorm_pullback (I := I) a
        (h.restrictOpen (I := I) W) (gRef.restrictOpen (I := I) W) F x
    _ = metricCovDerivNorm (I := I) a h gRef ((F x : W) : U) :=
      covNorm_restrictOpen (I := I) h gRef W a (F x)
    _ = metricCovDerivNorm (I := I) a h gRef
        (TopologicalSpace.Opens.inclusion hVU x) := by rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem ConvergentMetricChain.uniform_metric_bounds
    {M : ℕ → Type u} [∀ j, MetricSpace (M j)] [∀ j, ChartedSpace H (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, SigmaCompactSpace (M j)] [∀ j, T2Space (M j)]
    [∀ j, ProperSpace (M j)]
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (D : ConvergentMetricChain (I := I) b Ψ g) :
    HasUniformMetricChainBounds (I := I) b Ψ g D := by
  classical
  constructor
  · set dim : ℝ := (Module.finrank ℝ E : ℝ) with hdim
    have hdim0 : 0 ≤ dim := by rw [hdim]; positivity
    set ε₀ : ℝ := 1 / (2 * dim + 2) with hε₀
    have hε₀pos : 0 < ε₀ := by rw [hε₀]; positivity
    obtain ⟨n₀, hn₀⟩ := D.tail_metric_derivatives_converge b Ψ g ε₀ hε₀pos 0
    have htail : ∀ n, n₀ ≤ n →
        MetricUniformEquivalentOn (I := I)
          (Set.univ : Set (tailBallOpen b D.start n))
          (tailMetric (I := I) b D.start D.limitMetric n)
          ((g (D.start + n)).restrictOpen (I := I) (tailBallOpen b D.start n)) 2 := by
      intro n hn
      have htwo : (2 : ℝ) = (1 - (1 / 2 : ℝ))⁻¹ := by norm_num
      rw [htwo]
      refine metricUniformEquivalentOn_of_metricDerivNorm
        ((g (D.start + n)).restrictOpen (I := I) (tailBallOpen b D.start n))
        (tailMetric (I := I) b D.start D.limitMetric n) (by norm_num) (by norm_num) ?_
      intro x _
      have hfr : (Module.finrank ℝ (TangentSpace I x) : ℝ) = dim := by
        rw [hdim]
        rfl
      rw [hfr]
      have hmd := hn₀ n hn 0 (le_refl 0) x
      calc
        dim * metricDerivNorm (I := I) 0
            ((g (D.start + n)).restrictOpen (I := I) (tailBallOpen b D.start n))
            (tailMetric (I := I) b D.start D.limitMetric n)
            (tailMetric (I := I) b D.start D.limitMetric n) x ≤ dim * ε₀ :=
          mul_le_mul_of_nonneg_left hmd hdim0
        _ ≤ 1 / 2 := by
          rw [hε₀, mul_one_div, div_le_iff₀ (by positivity)]
          nlinarith
    have hhead : ∀ n : ℕ, ∃ Cn : ℝ,
        MetricUniformEquivalentOn (I := I)
          (Set.univ : Set (tailBallOpen b D.start n))
          (tailMetric (I := I) b D.start D.limitMetric n)
          ((g (D.start + n)).restrictOpen (I := I) (tailBallOpen b D.start n)) Cn := by
      intro n
      let U := ballOpen b (fun s => (2 : ℝ) ^ s) (D.start + n)
      let V := tailBallOpen b D.start n
      let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
      let inc : V → U := TopologicalSpace.Opens.inclusion
        (tail_ball_le_large b D.start n)
      obtain ⟨Cn, hCn⟩ := equivOn_compact (I := I)
        (tailCollar_compact b D.start n D.one_le_start)
        (D.limitMetric n) ((g (D.start + n)).restrictOpen (I := I) U)
      refine ⟨Cn, hCn.1, fun x _ v => ?_⟩
      have hx := hCn.2 (inc x) (tailBall_mem b D.start n x) v
      with_unfolding_all exact hx
    choose Chead hChead using hhead
    have hChead0 : ∀ n, 0 ≤ Chead n := fun n =>
      le_trans zero_le_one (hChead n).1
    let Crel : ℝ := 2 + ∑ n ∈ Finset.range n₀, Chead n
    have hsum0 : 0 ≤ ∑ n ∈ Finset.range n₀, Chead n :=
      Finset.sum_nonneg fun n _ => hChead0 n
    refine ⟨Crel, by dsimp only [Crel]; linarith, fun n => ?_⟩
    by_cases hn : n₀ ≤ n
    · exact metricUniformEquivalentOn_of_le (htail n hn) (by
        dsimp only [Crel]
        linarith)
    · have hnlt : n < n₀ := Nat.lt_of_not_le hn
      refine metricUniformEquivalentOn_of_le (hChead n) ?_
      have hsingle : Chead n ≤ ∑ j ∈ Finset.range n₀, Chead j :=
        Finset.single_le_sum (fun j _ => hChead0 j) (Finset.mem_range.mpr hnlt)
      dsimp only [Crel]
      linarith
  · intro q
    obtain ⟨n₀, hn₀⟩ := D.tail_metric_derivatives_converge b Ψ g 1 one_pos q
    set dim : ℝ := (Module.finrank ℝ E : ℝ) with hdim
    let Ctail : ℝ := Real.sqrt dim + 1
    have hsqrt0 : 0 ≤ Real.sqrt dim := Real.sqrt_nonneg _
    have hCtail0 : 0 ≤ Ctail := by
      dsimp only [Ctail]
      positivity
    have htail : ∀ n, n₀ ≤ n → ∀ x : tailBallOpen b D.start n,
        metricCovDerivNorm (I := I) q
          ((g (D.start + n)).restrictOpen (I := I) (tailBallOpen b D.start n))
          (tailMetric (I := I) b D.start D.limitMetric n) x ≤ Ctail := by
      intro n hn x
      have hdiff := hn₀ n hn q (le_refl q) x
      refine (covNorm_le_add (I := I) q
        ((g (D.start + n)).restrictOpen (I := I) (tailBallOpen b D.start n))
        (tailMetric (I := I) b D.start D.limitMetric n)
        (tailMetric (I := I) b D.start D.limitMetric n) x).trans ?_
      cases q with
      | zero =>
          have hself := covNorm0_le (I := I)
            (tailMetric (I := I) b D.start D.limitMetric n)
            (tailMetric (I := I) b D.start D.limitMetric n) x
            (C := 1) (le_refl 1) (by
              intro v
              simp only [inv_one, one_mul]
              exact ⟨le_rfl, le_rfl⟩)
          rw [← hdim] at hself
          dsimp only [Ctail]
          linarith
      | succ a =>
          rw [covNorm_self_succ (I := I)]
          dsimp only [Ctail]
          linarith
    have hhead : ∀ n : ℕ, ∃ Cn : ℝ, 0 ≤ Cn ∧
        ∀ x : tailBallOpen b D.start n,
          metricCovDerivNorm (I := I) q
            ((g (D.start + n)).restrictOpen (I := I) (tailBallOpen b D.start n))
            (tailMetric (I := I) b D.start D.limitMetric n) x ≤ Cn := by
      intro n
      let U := ballOpen b (fun s => (2 : ℝ) ^ s) (D.start + n)
      let V := tailBallOpen b D.start n
      let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
      let inc : V → U := TopologicalSpace.Opens.inclusion
        (tail_ball_le_large b D.start n)
      obtain ⟨Cn, hCn⟩ := metricCovDerivNorm_bddOn (I := I)
        (tailCollar_compact b D.start n D.one_le_start) q
        ((g (D.start + n)).restrictOpen (I := I) U) (D.limitMetric n)
      refine ⟨max 0 Cn, le_max_left _ _, fun x => ?_⟩
      have hflat := covFlat_eq (I := I) (tail_ball_le_large b D.start n)
        ((g (D.start + n)).restrictOpen (I := I) U) (D.limitMetric n) q x
      have heq :
          metricCovDerivNorm (I := I) q
              ((g (D.start + n)).restrictOpen (I := I) V)
              (tailMetric (I := I) b D.start D.limitMetric n) x =
            metricCovDerivNorm (I := I) q
              ((g (D.start + n)).restrictOpen (I := I) U) (D.limitMetric n) (inc x) := by
        simpa only [U, V, inc, tailMetric,
          SmoothRiemannianMetric.restrictOpen_flat] using hflat
      rw [heq]
      exact (hCn (inc x) (tailBall_mem b D.start n x)).trans (le_max_right _ _)
    choose Chead hChead0 hChead using hhead
    let Cq : ℝ := Ctail + ∑ n ∈ Finset.range n₀, Chead n
    have hsum0 : 0 ≤ ∑ n ∈ Finset.range n₀, Chead n :=
      Finset.sum_nonneg fun n hn => hChead0 n
    refine ⟨Cq, by dsimp only [Cq]; linarith, fun n x => ?_⟩
    by_cases hn : n₀ ≤ n
    · exact (htail n hn x).trans (by
        dsimp only [Cq]
        linarith)
    · have hnlt : n < n₀ := Nat.lt_of_not_le hn
      have hsingle : Chead n ≤ ∑ j ∈ Finset.range n₀, Chead j :=
        Finset.single_le_sum (fun j _ => hChead0 j) (Finset.mem_range.mpr hnlt)
      exact (hChead n x).trans (by
        dsimp only [Cq]
        linarith)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
structure CanonicalMetricCompactness
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I)) where
  compactness : MetricCompactLimit (I := I) X
  domain_eq_canonical : forall k : Nat,
    compactness.convergence.metrics.domain k =
      CanonicalMetricCompactness.canonicalSourceData (I := I) compactness.maps k
  reference_eq_limit : forall k : Nat,
    let D := compactness.convergence.metrics.domain k
    letI : TopologicalSpace (MetricSourceDomain (I := I) compactness.maps k) := D.topology
    letI : ChartedSpace H (MetricSourceDomain (I := I) compactness.maps k) := D.charted
    letI : IsManifold I ∞ (MetricSourceDomain (I := I) compactness.maps k) := D.smooth
    D.referenceMetric = D.limitMetric
  uniformly_equivalent : exists Crel : Real, 1 <= Crel ∧
    forall k : Nat,
      let D := compactness.convergence.metrics.domain k
      letI : TopologicalSpace (MetricSourceDomain (I := I) compactness.maps k) := D.topology
      letI : ChartedSpace H (MetricSourceDomain (I := I) compactness.maps k) := D.charted
      letI : IsManifold I ∞ (MetricSourceDomain (I := I) compactness.maps k) := D.smooth
      MetricUniformEquivalentOn (I := I)
        (Set.univ : Set (MetricSourceDomain (I := I) compactness.maps k))
        D.limitMetric D.pullbackMetric Crel
  covariant_derivatives_bounded : forall q : Nat, exists Cq : Real, 0 <= Cq ∧
    forall (k : Nat) (x : MetricSourceDomain (I := I) compactness.maps k),
      let D := compactness.convergence.metrics.domain k
      letI : TopologicalSpace (MetricSourceDomain (I := I) compactness.maps k) := D.topology
      letI : ChartedSpace H (MetricSourceDomain (I := I) compactness.maps k) := D.charted
      letI : T2Space (MetricSourceDomain (I := I) compactness.maps k) := D.t2
      letI : IsManifold I ∞ (MetricSourceDomain (I := I) compactness.maps k) := D.smooth
      letI : SigmaCompactSpace (MetricSourceDomain (I := I) compactness.maps k) :=
        D.sigmaCompact
      metricCovDerivNorm (I := I) q D.pullbackMetric D.limitMetric x <= Cq

namespace CanonicalMetricCompactness

def ofSubsequence
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat) (hf : StrictMono f)
    (D : CanonicalMetricCompactness (I := I) (X.subseq f)) :
    CanonicalMetricCompactness (I := I) X where
  compactness := D.compactness.ofSeqSubseq f hf
  domain_eq_canonical := by
    intro k
    change MetricSourceData.ofSeqSubseq (I := I) f k
        (D.compactness.convergence.metrics.domain k) =
      canonicalSourceData (I := I) (D.compactness.maps.ofSeqSubseq f) k
    rw [D.domain_eq_canonical k]
    rfl
  reference_eq_limit := by
    intro k
    with_unfolding_all exact D.reference_eq_limit k
  uniformly_equivalent := by
    obtain ⟨Crel, hCrel, hrel⟩ := D.uniformly_equivalent
    refine ⟨Crel, hCrel, fun k => ?_⟩
    with_unfolding_all exact hrel k
  covariant_derivatives_bounded := by
    intro q
    obtain ⟨Cq, hCq, hcov⟩ := D.covariant_derivatives_bounded q
    refine ⟨Cq, hCq, fun k x => ?_⟩
    with_unfolding_all exact hcov k x

end CanonicalMetricCompactness

structure ConnectedCanonicalMetricCompactness
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I)) where
  canonical : CanonicalMetricCompactness (I := I) X
  connected :
    letI : TopologicalSpace canonical.compactness.limit.M :=
      canonical.compactness.limit.topology
    ConnectedSpace canonical.compactness.limit.M
  source_precompact :
    letI : TopologicalSpace canonical.compactness.limit.M :=
      canonical.compactness.limit.topology
    ∀ n, IsCompact (closure (canonical.compactness.maps.source n))
  source_connected :
    letI : TopologicalSpace canonical.compactness.limit.M :=
      canonical.compactness.limit.topology
    ∀ n, IsConnected (canonical.compactness.maps.source n)
  source_closure_subset :
    letI : TopologicalSpace canonical.compactness.limit.M :=
      canonical.compactness.limit.topology
    ∀ n, closure (canonical.compactness.maps.source n) ⊆
      canonical.compactness.maps.source (n + 1)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
noncomputable def connectedCanonicalMetricCompactnessOfConvergentChain
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, ProperMetricOn (I := I) (X.obj k))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (Ψ : letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
         letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
         letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
         ∀ j, PartialDiffeomorph I I ((X.obj (σ j)).M) ((X.obj (σ (j + 1))).M)
           (∞ : WithTop ℕ∞))
    (hbase : ∀ j, Ψ j (X.obj (σ j)).basepoint = (X.obj (σ (j + 1))).basepoint)
    (D : letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
         letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
         letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
         letI : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
         letI : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
         letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j => ProperMetricOn.alignedMetricSpace (X.obj (σ j)) (P (σ j))
         ConvergentMetricChain (I := I) (fun j => (X.obj (σ j)).basepoint) Ψ
           (fun j => (X.obj (σ j)).metric)) :
    ConnectedCanonicalMetricCompactness (I := I) X := by
  classical
  letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
  letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
  letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
  letI : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
  letI : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
  letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j =>
    ProperMetricOn.alignedMetricSpace (X.obj (σ j)) (P (σ j))
  letI : ∀ j, IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.obj (σ j)).M := fun j => by
    change IsManifold I ∞ (X.obj (σ j)).M
    infer_instance
  letI : ∀ j, Bundle.RiemannianBundle
      (fun x : (X.obj (σ j)).M => TangentSpace I x) :=
    fun j => (X.obj (σ j)).riemBundle
  letI : ∀ j, IsRiemannianManifold I (X.obj (σ j)).M := fun j => by
    refine ⟨fun x y => ?_⟩
    have hreal := (P (σ j)).realizes x y
    rw [edist_dist, ← hreal]
    rfl
  letI : ∀ j, ProperSpace (X.obj (σ j)).M := fun j =>
    alignedProper (I := I) (σ j) (P (σ j))
  let b := fun j => (X.obj (σ j)).basepoint
  let g := fun j => (X.obj (σ j)).metric
  let j₀ := D.start
  have hj₀ : 1 ≤ j₀ := D.one_le_start
  let D₀ := D.zeroOrderApproximation
  let hU := D.sourceCoverage
  let hmap := D.successorCoverage
  let gInf := D.limitMetric
  have hclose := D.derivativesConverge
  have hstep := D.successorIsometry
  letI : ∀ n, Nonempty (tailBallOpen b j₀ n) := fun n => tail_ball_nonempty b j₀ n
  letI : ∀ n, SigmaCompactSpace (tailBallOpen b j₀ n) := fun n =>
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (tailBallOpen b j₀ n).isOpen)
  let S := tailBallSystem (I := I) b Ψ hbase g (by
    intro j x v
    with_unfolding_all exact
      (DifferentialGeometry.Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := I) (g j) x v)) j₀ D₀
  let gTail := tailMetric (I := I) b j₀ gInf
  let hgTail : S.MetricCocycle gTail :=
    tail_ball_system_metric_cocycle (I := I) b Ψ hbase g (by
      intro j x v
      with_unfolding_all exact
        (DifferentialGeometry.Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) (g j) x v)) j₀ D₀ hU hmap gInf hstep
  let L := pointedDirectLimitOfMetricCocycle S (tailCenter b j₀ 0) gTail hgTail
  let maps := tailMemberMaps (I := I) P σ Ψ hbase j₀ D₀ gTail hgTail
  have hcomplete : MetricComplete (I := I) L := by
    exact tail_limit_complete (I := I) b Ψ hbase g (by
      intro j x v
      with_unfolding_all exact
        (DifferentialGeometry.Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) (g j) x v)) j₀ hj₀ D₀
      hU hmap gInf hstep hclose
  let hchain := tailAmbientPointedRiemannianConvergence (I := I) b Ψ hbase g (by
    intro j x v
    with_unfolding_all exact
      (DifferentialGeometry.Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
      (I := I) (g j) x v)) j₀ D₀
    hU hmap gInf hstep hclose
  have hchain_ref : HasLimitReferenceMetric (I := I) hchain := by
    intro k
    simp only [hchain, tailAmbientPointedRiemannianConvergence,
      ambientPointedRiemannianConvergence,
      PointedRiemannianConverges.ofRestrictPullback,
      MetricConvergenceData.ofRestrictPullback,
      MetricConvergenceData.ofDerivNormSupOn,
      MetricSourceData.ofRestrictPullback, MetricSourceData.ofCanonical,
      pointedDirectLimitOfMetricCocycle, pointedDirectLimit]
    with_unfolding_all rfl
  have hchain_domain : forall k : Nat,
      hchain.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I)
          (chainAmbientMaps (I := I) j₀ (tailBallOpen b j₀) S
            (tailCenter b j₀ 0) g gTail hgTail) k := by
    intro k
    simp only [hchain, tailAmbientPointedRiemannianConvergence,
      ambientPointedRiemannianConvergence,
      PointedRiemannianConverges.ofRestrictPullback,
      MetricConvergenceData.ofRestrictPullback,
      MetricConvergenceData.ofDerivNormSupOn,
      CanonicalMetricCompactness.canonicalSourceData, CanonicalMetricCompactness.canonicalReferenceMetric,
      pointedDirectLimitOfMetricCocycle, pointedDirectLimit]
    rfl
  have hstage : HasUniformMetricChainBounds (I := I) b Ψ g D :=
    D.uniform_metric_bounds (I := I) b Ψ g
  have hchain_bounds : HasUniformPullbackMetricBounds (I := I) hchain := by
    constructor
    · obtain ⟨Crel, hCrel, hrel⟩ := hstage.1
      refine ⟨Crel, hCrel, fun k => ?_⟩
      simp only [hchain, tailAmbientPointedRiemannianConvergence,
        ambientPointedRiemannianConvergence,
        PointedRiemannianConverges.ofRestrictPullback,
        MetricConvergenceData.ofRestrictPullback,
        MetricConvergenceData.ofDerivNormSupOn,
        pointedDirectLimitOfMetricCocycle, pointedDirectLimit]
      let Φc := chainAmbientMaps (I := I) j₀ (tailBallOpen b j₀) S
        (tailCenter b j₀ 0) g gTail hgTail
      let Dc := CanonicalMetricCompactness.canonicalSourceData (I := I) Φc k
      let : TopologicalSpace (MetricSourceDomain (I := I) Φc k) := Dc.topology
      let : ChartedSpace H (MetricSourceDomain (I := I) Φc k) := Dc.charted
      let : T2Space (MetricSourceDomain (I := I) Φc k) := Dc.t2
      let : IsManifold I ∞ (MetricSourceDomain (I := I) Φc k) := Dc.smooth
      let : SigmaCompactSpace (MetricSourceDomain (I := I) Φc k) := Dc.sigmaCompact
      let : TopologicalSpace (MetricTargetDomain (I := I) Φc k) :=
        metricTargetDomainTopology (I := I) Φc k
      let : ChartedSpace H (MetricTargetDomain (I := I) Φc k) :=
        metricTargetDomainChartedSpace (I := I) Φc k
      let : T2Space (MetricTargetDomain (I := I) Φc k) :=
        metric_target_domain_t2 (I := I) Φc k
      let : IsManifold I ∞ (MetricTargetDomain (I := I) Φc k) :=
        metric_target_domain_smooth (I := I) Φc k
      let : SigmaCompactSpace (MetricTargetDomain (I := I) Φc k) :=
        metric_target_domain_sigma_compact (I := I) Φc k
          (PointedRiemannianConvergenceMaps.isSigmaCompact_target (I := I) Φc k)
      let F := metricSourceTargetDiffeomorph (I := I) Φc k
      change MetricUniformEquivalentOn (I := I) Set.univ
        Dc.limitMetric Dc.pullbackMetric Crel
      rw [chain_limit_metric_eq_pullback (I := I) j₀ (tailBallOpen b j₀) S
        (tailCenter b j₀ 0) g gTail hgTail k]
      change MetricUniformEquivalentOn (I := I) Set.univ
        (Diffeomorph.pullbackMetric (I := I) (gTail k) F)
        (Diffeomorph.pullbackMetric (I := I)
          ((g (j₀ + k)).restrictOpen (I := I) (tailBallOpen b j₀ k)) F) Crel
      exact metricUniformEquivalentOn_pullback (I := I)
        (Set.univ : Set (tailBallOpen b j₀ k)) (gTail k)
        ((g (j₀ + k)).restrictOpen (I := I) (tailBallOpen b j₀ k))
        Crel (hrel k) F (by simp)
    · intro q
      obtain ⟨Cq, hCq, hcov⟩ := hstage.2 q
      refine ⟨Cq, hCq, fun k x => ?_⟩
      simp only [hchain, tailAmbientPointedRiemannianConvergence,
        ambientPointedRiemannianConvergence,
        PointedRiemannianConverges.ofRestrictPullback,
        MetricConvergenceData.ofRestrictPullback,
        MetricConvergenceData.ofDerivNormSupOn,
        pointedDirectLimitOfMetricCocycle, pointedDirectLimit]
      let Φc := chainAmbientMaps (I := I) j₀ (tailBallOpen b j₀) S
        (tailCenter b j₀ 0) g gTail hgTail
      let Dc := CanonicalMetricCompactness.canonicalSourceData (I := I) Φc k
      let : TopologicalSpace (MetricSourceDomain (I := I) Φc k) := Dc.topology
      let : ChartedSpace H (MetricSourceDomain (I := I) Φc k) := Dc.charted
      let : T2Space (MetricSourceDomain (I := I) Φc k) := Dc.t2
      let : IsManifold I ∞ (MetricSourceDomain (I := I) Φc k) := Dc.smooth
      let : SigmaCompactSpace (MetricSourceDomain (I := I) Φc k) := Dc.sigmaCompact
      let : TopologicalSpace (MetricTargetDomain (I := I) Φc k) :=
        metricTargetDomainTopology (I := I) Φc k
      let : ChartedSpace H (MetricTargetDomain (I := I) Φc k) :=
        metricTargetDomainChartedSpace (I := I) Φc k
      let : T2Space (MetricTargetDomain (I := I) Φc k) :=
        metric_target_domain_t2 (I := I) Φc k
      let : IsManifold I ∞ (MetricTargetDomain (I := I) Φc k) :=
        metric_target_domain_smooth (I := I) Φc k
      let : SigmaCompactSpace (MetricTargetDomain (I := I) Φc k) :=
        metric_target_domain_sigma_compact (I := I) Φc k
          (PointedRiemannianConvergenceMaps.isSigmaCompact_target (I := I) Φc k)
      let F := metricSourceTargetDiffeomorph (I := I) Φc k
      change metricCovDerivNorm (I := I) q
        Dc.pullbackMetric Dc.limitMetric x ≤ Cq
      rw [chain_limit_metric_eq_pullback (I := I) j₀ (tailBallOpen b j₀) S
        (tailCenter b j₀ 0) g gTail hgTail k]
      change metricCovDerivNorm (I := I) q
        (Diffeomorph.pullbackMetric (I := I)
          ((g (j₀ + k)).restrictOpen (I := I) (tailBallOpen b j₀ k)) F)
        (Diffeomorph.pullbackMetric (I := I) (gTail k) F) x ≤ Cq
      have hpull :
          metricCovDerivNorm (I := I) q
            (Diffeomorph.pullbackMetric (I := I)
              ((g (j₀ + k)).restrictOpen (I := I) (tailBallOpen b j₀ k)) F)
            (Diffeomorph.pullbackMetric (I := I) (gTail k) F) x =
          metricCovDerivNorm (I := I) q
            ((g (j₀ + k)).restrictOpen (I := I) (tailBallOpen b j₀ k))
            (gTail k) (F x) := by
        let : TopologicalSpace (MetricSourceDomain (I := I) Φc k) :=
          metricSourceDomainTopology (I := I) Φc k
        let : ChartedSpace H (MetricSourceDomain (I := I) Φc k) :=
          metricSourceDomainChartedSpace (I := I) Φc k
        let : T2Space (MetricSourceDomain (I := I) Φc k) :=
          metric_source_domain_t2 (I := I) Φc k
        let : IsManifold I ∞ (MetricSourceDomain (I := I) Φc k) :=
          metric_source_domain_smooth (I := I) Φc k
        let : SigmaCompactSpace (MetricSourceDomain (I := I) Φc k) :=
          metric_source_domain_sigma_compact (I := I) Φc k
            (PointedRiemannianConvergenceMaps.isSigmaCompact_source
              (I := I) Φc k)
        with_unfolding_all
          convert metricCovDerivNorm_pullback (I := I) q
            ((g (j₀ + k)).restrictOpen (I := I) (tailBallOpen b j₀ k))
            (gTail k) F x using 1
      rw [hpull]
      exact hcov k (F x)
  let XTail := X.subseq (fun n => σ (j₀ + n))
  let bTail : forall n, (XTail.obj n).M := fun n =>
    (S.toSeqSystem.map (Nat.zero_le n) (tailCenter b j₀ 0) :
      (X.obj (σ (j₀ + n))).M)
  let Φr : PointedRiemannianConvergenceMaps (I := I) (XTail.repoint bTail) L id := by
    change PointedRiemannianConvergenceMaps (I := I)
      (chainAmbientSeq (I := I) j₀ (tailBallOpen b j₀) S
        (tailCenter b j₀ 0) g) L id
    exact chainAmbientMaps (I := I) j₀ (tailBallOpen b j₀) S
      (tailCenter b j₀ 0) g gTail hgTail
  have hbase' : forall n,
      letI : TopologicalSpace L.M := L.topology
      letI : ChartedSpace H L.M := L.charted
      letI : TopologicalSpace (XTail.obj (id n)).M := (XTail.obj (id n)).topology
      letI : ChartedSpace H (XTail.obj (id n)).M := (XTail.obj (id n)).charted
      Φr.partialDiffeomorph n L.basepoint = (XTail.obj (id n)).basepoint := by
    intro n
    with_unfolding_all
      change ((Function.invFun (S.toSeqSystem.incl n)
          (S.toSeqSystem.incl 0 (tailCenter b j₀ 0)) :
            tailBallOpen b j₀ n) :
          (X.obj (σ (j₀ + n))).M) =
        (X.obj (σ (j₀ + n))).basepoint
    have hfirst :=
      congrArg Subtype.val
        (S.invIncl_incl_le (Nat.zero_le n) (tailCenter b j₀ 0))
    with_unfolding_all rw [hfirst]
    exact congrArg Subtype.val
      (tail_ball_system_map_center (I := I) b Ψ hbase g (by
        intro j x v
        with_unfolding_all exact
          (DifferentialGeometry.Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) (g j) x v)) j₀ D₀ n)
  let hconverges : PointedRiemannianConverges (I := I) X L
      (fun n => σ (j₀ + n)) maps :=
    tailMemberConvergence (I := I) P σ Ψ hbase j₀ D₀ gTail hgTail hchain
  have hconverges_ref : HasLimitReferenceMetric (I := I) hconverges := by
    intro k
    with_unfolding_all exact hchain_ref k
  have hconverges_domain : forall k : Nat,
      hconverges.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) maps k := by
    intro k
    change MetricSourceData.ofSubseq (I := I) (fun n => σ (j₀ + n)) k
        (MetricSourceData.unrepoint (I := I) bTail hbase' k
          (hchain.metrics.domain k)) =
      CanonicalMetricCompactness.canonicalSourceData (I := I) maps k
    rw [hchain_domain k]
    rfl
  let mc : MetricCompactLimit (I := I) X :=
    { subseq := fun n => σ (j₀ + n)
      strictMono := fun _ _ hnm => hσ (Nat.add_lt_add_left hnm j₀)
      limit := L
      limit_complete := hcomplete
      maps := maps
      convergence := hconverges }
  have hbounds : HasUniformPullbackMetricBounds (I := I) hconverges := by
    with_unfolding_all exact hchain_bounds
  let C : CanonicalMetricCompactness (I := I) X :=
    { compactness := mc
      domain_eq_canonical := by
        intro k
        exact hconverges_domain k
      reference_eq_limit := by
        intro k
        exact hconverges_ref k
      uniformly_equivalent := by
        simpa only [mc] using hbounds.1
      covariant_derivatives_bounded := by
        simpa only [mc] using hbounds.2 }
  have hsource : ∀ n, IsCompact (closure (Set.range (S.toSeqSystem.incl n))) ∧
      closure (Set.range (S.toSeqSystem.incl n)) ⊆
        Set.range (S.toSeqSystem.incl (n + 1)) := by
    intro n
    obtain ⟨K, hK, hmap⟩ := tail_ball_system_step_range_compact
      (I := I) b Ψ hbase g (by
        intro j x v
        with_unfolding_all exact
          (DifferentialGeometry.Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) (g j) x v)) j₀ hj₀ D₀ n
    have hcompactImage : IsCompact
        (S.toSeqSystem.incl (n + 1) '' K) :=
      hK.image (S.toSeqSystem.continuous_incl (n + 1))
    have hclosedImage : IsClosed (S.toSeqSystem.incl (n + 1) '' K) :=
      hcompactImage.isClosed
    have hsource : Set.range (S.toSeqSystem.incl n) ⊆
        S.toSeqSystem.incl (n + 1) '' K := by
      rintro z ⟨x, rfl⟩
      rw [← S.toSeqSystem.incl_comp (Nat.le_succ n) x]
      exact ⟨S.toSeqSystem.map (Nat.le_succ n) x,
        hmap ⟨x, rfl⟩, rfl⟩
    have hclosure : closure (Set.range (S.toSeqSystem.incl n)) ⊆
        S.toSeqSystem.incl (n + 1) '' K :=
      closure_minimal hsource hclosedImage
    have hcompact : IsCompact (closure (Set.range (S.toSeqSystem.incl n))) :=
      hcompactImage.of_isClosed_subset isClosed_closure hclosure
    have hnext : closure (Set.range (S.toSeqSystem.incl n)) ⊆
        Set.range (S.toSeqSystem.incl (n + 1)) := by
      intro z hz
      obtain ⟨y, _hyK, rfl⟩ := hclosure hz
      exact ⟨y, rfl⟩
    exact ⟨hcompact, hnext⟩
  let : ∀ n, PreconnectedSpace (tailBallOpen b j₀ n) := fun n =>
    tail_ball_preconnected (I := I) b j₀ n
  refine
    { canonical := C
      connected := ?_
      source_precompact := ?_
      source_connected := ?_
      source_closure_subset := ?_ }
  · change ConnectedSpace S.toSeqSystem.Lim
    infer_instance
  · intro n
    change IsCompact (closure (Set.range (S.toSeqSystem.incl n)))
    exact (hsource n).1
  · intro n
    change IsConnected (Set.range (S.toSeqSystem.incl n))
    exact ⟨Set.range_nonempty _, isPreconnected_range (S.toSeqSystem.continuous_incl n)⟩
  · intro n
    change closure (Set.range (S.toSeqSystem.incl n)) ⊆
      Set.range (S.toSeqSystem.incl (n + 1))
    exact (hsource n).2

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private opaque connectedCanonicalMetricCompactness
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, ProperMetricOn (I := I) (X.obj k))
    (B : HasPairwiseApproximateIsometries (X := X) P) :
    ConnectedCanonicalMetricCompactness (I := I) X := by
  classical
  let hdirectedEx := exists_directed_approximate_isometry_subsequence (I := I) P B
  let σ := Classical.choose hdirectedEx
  have hσpack := Classical.choose_spec hdirectedEx
  have hσ : StrictMono σ := hσpack.1
  have hdirected := hσpack.2
  letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
  letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
  letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
  letI : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
  letI : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
  letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j => (P (σ j)).ms
  let Ψ := Classical.choose hdirected
  have hΨpack := Classical.choose_spec hdirected
  have hbase := hΨpack.1
  have hdata := hΨpack.2
  letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j =>
    ProperMetricOn.alignedMetricSpace (X.obj (σ j)) (P (σ j))
  letI : ∀ j, IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.obj (σ j)).M := fun j => by
    change IsManifold I ∞ (X.obj (σ j)).M
    infer_instance
  letI : ∀ j, Bundle.RiemannianBundle
      (fun x : (X.obj (σ j)).M => TangentSpace I x) :=
    fun j => (X.obj (σ j)).riemBundle
  letI : ∀ j, IsRiemannianManifold I (X.obj (σ j)).M := fun j => by
    refine ⟨fun x y => ?_⟩
    have hreal := (P (σ j)).realizes x y
    rw [edist_dist, ← hreal]
    rfl
  letI : ∀ j, ProperSpace (X.obj (σ j)).M := fun j =>
    alignedProper (I := I) (σ j) (P (σ j))
  let b := fun j => (X.obj (σ j)).basepoint
  let g := fun j => (X.obj (σ j)).metric
  have hD : Nonempty (ConvergentMetricChain (I := I) b Ψ g) := by
    obtain ⟨j₀, hj₀, D₀, hU, hmap, _φ, _hφ, gInf, _hconv, hclose, hstep⟩ :=
      exists_compatible_chain_pullback_metric_limits (I := I) b Ψ hbase g (by
        intro j x v
        with_unfolding_all exact
          (DifferentialGeometry.Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) (g j) x v)) hdata
    exact ⟨
      { start := j₀
        one_le_start := hj₀
        zeroOrderApproximation := D₀
        sourceCoverage := hU
        successorCoverage := hmap
        limitMetric := gInf
        derivativesConverge := hclose
        successorIsometry := hstep }⟩
  let D := Classical.choice hD
  exact connectedCanonicalMetricCompactnessOfConvergentChain (I := I) P σ hσ Ψ hbase D

noncomputable def canonicalMetricCompactness
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, ProperMetricOn (I := I) (X.obj k))
    (B : HasPairwiseApproximateIsometries (X := X) P) :
    CanonicalMetricCompactness (I := I) X :=
  (connectedCanonicalMetricCompactness (I := I) P B).canonical

omit [NeZero (Module.finrank ℝ E)] in
theorem canonical_metric_compactness_connected
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, ProperMetricOn (I := I) (X.obj k))
    (B : HasPairwiseApproximateIsometries (X := X) P) :
    let C := canonicalMetricCompactness (I := I) P B
    letI : TopologicalSpace C.compactness.limit.M := C.compactness.limit.topology
    ConnectedSpace C.compactness.limit.M := by
  with_unfolding_all exact
    (connectedCanonicalMetricCompactness (I := I) P B).connected

omit [NeZero (Module.finrank ℝ E)] in
theorem canonical_metric_compactness_source_precompact
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, ProperMetricOn (I := I) (X.obj k))
    (B : HasPairwiseApproximateIsometries (X := X) P) :
    let C := canonicalMetricCompactness (I := I) P B
    letI : TopologicalSpace C.compactness.limit.M := C.compactness.limit.topology
    ∀ n, IsCompact (closure (C.compactness.maps.source n)) := by
  with_unfolding_all exact
    (connectedCanonicalMetricCompactness (I := I) P B).source_precompact

omit [NeZero (Module.finrank ℝ E)] in
theorem canonical_metric_compactness_source_connected
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, ProperMetricOn (I := I) (X.obj k))
    (B : HasPairwiseApproximateIsometries (X := X) P) :
    let C := canonicalMetricCompactness (I := I) P B
    letI : TopologicalSpace C.compactness.limit.M := C.compactness.limit.topology
    ∀ n, IsConnected (C.compactness.maps.source n) := by
  with_unfolding_all exact
    (connectedCanonicalMetricCompactness (I := I) P B).source_connected

omit [NeZero (Module.finrank ℝ E)] in
theorem canonical_metric_compactness_source_closure_subset
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, ProperMetricOn (I := I) (X.obj k))
    (B : HasPairwiseApproximateIsometries (X := X) P) :
    let C := canonicalMetricCompactness (I := I) P B
    letI : TopologicalSpace C.compactness.limit.M := C.compactness.limit.topology
    ∀ n, closure (C.compactness.maps.source n) ⊆
      C.compactness.maps.source (n + 1) := by
  with_unfolding_all exact
    (connectedCanonicalMetricCompactness (I := I) P B).source_closure_subset

noncomputable def metricCompactnessOfPairwiseApproximateIsometries
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, ProperMetricOn (I := I) (X.obj k))
    (B : HasPairwiseApproximateIsometries (X := X) P) :
    MetricCompactLimit (I := I) X :=
  (canonicalMetricCompactness (I := I) P B).compactness

def HasSubsequencePairwiseApproximateIsometries
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (P : ∀ k, ProperMetricOn (I := I) (X.obj k)) : Prop :=
  ∃ σ : Nat → Nat, StrictMono σ ∧
    HasPairwiseApproximateIsometries (I := I) (X := X.subseq σ) (fun k => P (σ k))

theorem exists_connectedCanonicalMetricCompactness_of_hasSubsequencePairwiseApproximateIsometries
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : Nat,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hsub : HasSubsequencePairwiseApproximateIsometries (I := I) X
      (fun k => properMetricOn (I := I) (X.obj k)
        (hcomplete.complete k) (hconnected k))) :
    Nonempty (ConnectedCanonicalMetricCompactness (I := I) X) := by
  obtain ⟨σ, hσ, hpair⟩ := hsub
  let Pσ : ∀ k : Nat, ProperMetricOn (I := I) ((X.subseq σ).obj k) :=
    fun k => properMetricOn (I := I) ((X.subseq σ).obj k)
      ((hcomplete.subseq σ).complete k)
      (PointedRiemannianSeq.connected_subseq hconnected σ k)
  have hpair' : HasPairwiseApproximateIsometries (I := I) (X := X.subseq σ) Pσ := hpair
  let Cσ : CanonicalMetricCompactness (I := I) (X.subseq σ) :=
    canonicalMetricCompactness (I := I) Pσ hpair'
  have hconnσ := canonical_metric_compactness_connected (I := I) Pσ hpair'
  let C : CanonicalMetricCompactness (I := I) X := Cσ.ofSubsequence σ hσ
  refine ⟨
    { canonical := C
      connected := ?_
      source_precompact := ?_
      source_connected := ?_
      source_closure_subset := ?_ }⟩
  · have hlim : C.compactness.limit = Cσ.compactness.limit := rfl
    rw [hlim]
    exact hconnσ
  · with_unfolding_all exact
      canonical_metric_compactness_source_precompact (I := I) Pσ hpair'
  · with_unfolding_all exact
      canonical_metric_compactness_source_connected (I := I) Pσ hpair'
  · with_unfolding_all exact
      canonical_metric_compactness_source_closure_subset (I := I) Pσ hpair'

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Compactness/Construction.lean ======
