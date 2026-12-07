-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Convergence/Metric/Pairwise.lean, DifferentialGeometry/Geometry/Metric/Convergence/DerivativeNorm/PartialDiffeomorph.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Relative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Compactness.LocallyCompact
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Continuity
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Norm.Comparison
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Restriction
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Restriction
import Submission.DG.Geometry.Metric.Convergence.Naturality.PullbackCross
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens
import Submission.DG.Topology.Manifold.PartialDiffeomorphTrans
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Locality
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.OfMetricDerivNorm
import Submission.DG.Geometry.Metric.Pullback.PartialDiffeomorph.CompactExtension

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Convergence/Metric/Pairwise.lean ======
section


set_option autoImplicit false
noncomputable section
universe u uE uH
namespace DifferentialGeometry
namespace CheegerGromovCompactness
open scoped Manifold ContDiff
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M]

theorem MetricCPConvergenceOn.eventually_pairwise_metric_deriv_norm
    (G : Nat → SmoothRiemannianMetric I M)
    (gInf : SmoothRiemannianMetric I M)
    {K L : Set M} (hL : IsCompact L) (hKL : K ⊆ interior L)
    (p : Nat) (hconv : MetricCPConvergenceOn (I := I) L p G gInf gInf)
    {eps : Real} (heps : 0 < eps) :
    ∃ N : Nat, ∀ m : Nat, N ≤ m → ∀ l : Nat, N ≤ l →
      ∀ a : Nat, a ≤ p → ∀ x : M, x ∈ K →
        metricDerivNorm (I := I) a (G m) (G l) (G l) x < eps := by
  let : CompleteSpace E := FiniteDimensional.complete Real E
  obtain ⟨δ, hδpos, hδlt, hδdim, hδbudget⟩ :=
    exists_metric_reference_change_delta (E := E) p (show 0 < eps / 2 by positivity)
  obtain ⟨N, hN⟩ := hconv δ hδpos
  have hsmall : ∀ j : Nat, N ≤ j → ∀ y ∈ interior L, ∀ q : Nat, q ≤ p →
      metricDerivNorm (I := I) q (G j) gInf gInf y ≤ δ := by
    intro j hj y hy q hq
    exact ((derivNorm_le_sup (I := I) hL hq (G j) gInf gInf
      (interior_subset hy)).trans_lt (hN j hj)).le
  refine ⟨N, fun m hm l hl a ha x hx => ?_⟩
  have hchange := metric_deriv_norm_reference_change_le (I := I) isOpen_interior
    (G m) (G l) gInf p hδpos.le hδlt.le hδdim hδbudget
    (hsmall m hm) (hsmall l hl) x (hKL hx) a ha
  exact hchange.trans_lt (half_lt_self heps)

theorem MetricCInfConvergenceOnCompacts.eventually_pairwise_metric_deriv_norm
    (G : Nat → SmoothRiemannianMetric I M)
    (gInf : SmoothRiemannianMetric I M)
    (hconv : MetricCInfConvergenceOnCompacts (I := I) G gInf gInf)
    {K : Set M} (hK : IsCompact K) (p : Nat) {eps : Real} (heps : 0 < eps) :
    ∃ N : Nat, ∀ m : Nat, N ≤ m → ∀ l : Nat, N ≤ l →
      ∀ a : Nat, a ≤ p → ∀ x : M, x ∈ K →
        metricDerivNorm (I := I) a (G m) (G l) (G l) x < eps := by
  let : CompleteSpace E := FiniteDimensional.complete Real E
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨L, hL, hKL, _⟩ := exists_compact_between hK isOpen_univ (Set.subset_univ K)
  exact MetricCPConvergenceOn.eventually_pairwise_metric_deriv_norm G gInf hL hKL p
    (hconv L hL p) heps

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Convergence/Metric/Pairwise.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Convergence/DerivativeNorm/PartialDiffeomorph.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open scoped Manifold ContDiff Topology

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private theorem metricDerivNorm_restrict_open
    (A B gRef : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (a : ℕ) (x : U) :
    metricDerivNorm (I := I) a (A.restrictOpen U) (B.restrictOpen U)
      (gRef.restrictOpen U) x = metricDerivNorm (I := I) a A B gRef (x : M) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let _ : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let _ : IsManifold I 1 U := IsManifold.of_le (I := I) (M := U) (n := ∞) (by decide)
  let _ : IsManifold I 2 U := IsManifold.of_le (I := I) (M := U) (n := ∞) (by decide)
  have hcov (g : SmoothRiemannianMetric I M) :
      metricCovDeriv (I := I) (g.restrictOpen U) (gRef.restrictOpen U) a x =
        metricCovDeriv (I := I) g gRef a (x : M) := by
    ext slots
    rw [metricCovDeriv_eq_covDerivOfField, metricCovDeriv_eq_covDerivOfField]
    exact covDerivOfField_restrictOpen (I := I) gRef U
      (Tensor0SBundle.metricTensorField (I := I) (g.restrictOpen U))
      (Tensor0SBundle.metricTensorField (I := I) g)
      (by intro y v; rfl) a x slots
  have hdiff : metricDiffCovDerivAt (I := I) a (A.restrictOpen U) (B.restrictOpen U)
      (gRef.restrictOpen U) x = metricDiffCovDerivAt (I := I) a A B gRef (x : M) := by
    unfold metricDiffCovDerivAt
    rw [hcov A, hcov B]
    rfl
  unfold metricDerivNorm
  rw [hdiff]
  exact congrArg Real.sqrt
    (Tensor0SBundle.normSq0S_restrictOpen_apply (I := I) gRef U (a + 2) x _)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

private theorem metricDerivNorm_eq_of_partialDiffeomorph_inner
    (Phi : PartialDiffeomorph I J M N ∞) {U : TopologicalSpace.Opens M}
    [SigmaCompactSpace U] (hU : (U : Set M) ⊆ Phi.source)
    (gk gInf gRef : SmoothRiemannianMetric J N)
    (Gk GInf GRef : SmoothRiemannianMetric I U)
    (hk : ∀ (y : U) (v w : TangentSpace I y),
      Gk.inner y v w = gk.inner (Phi (y : M))
        (mfderiv I J Phi (y : M) v) (mfderiv I J Phi (y : M) w))
    (hInf : ∀ (y : U) (v w : TangentSpace I y),
      GInf.inner y v w = gInf.inner (Phi (y : M))
        (mfderiv I J Phi (y : M) v) (mfderiv I J Phi (y : M) w))
    (hRef : ∀ (y : U) (v w : TangentSpace I y),
      GRef.inner y v w = gRef.inner (Phi (y : M))
        (mfderiv I J Phi (y : M) v) (mfderiv I J Phi (y : M) w))
    (a : ℕ) (x : U) :
    metricDerivNorm (I := I) a Gk GInf GRef x =
      metricDerivNorm (I := J) a gk gInf gRef (Phi (x : M)) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : CompleteSpace F := FiniteDimensional.complete ℝ F
  let V : TopologicalSpace.Opens N :=
    ⟨(Phi : M → N) '' (U : Set M), image_opens_isOpen Phi hU⟩
  let D : U ≃ₘ⟮I, J⟯ V := PartialDiffeomorph.toOpensDiffeo Phi hU
  let _ : IsManifold I 1 U := IsManifold.of_le (I := I) (M := U) (n := ∞) (by decide)
  let _ : IsManifold I 2 U := IsManifold.of_le (I := I) (M := U) (n := ∞) (by decide)
  let _ : IsManifold J 1 V := IsManifold.of_le (I := J) (M := V) (n := ∞) (by decide)
  let _ : IsManifold J 2 V := IsManifold.of_le (I := J) (M := V) (n := ∞) (by decide)
  have hmetric (A : SmoothRiemannianMetric I U) (g : SmoothRiemannianMetric J N)
      (h : ∀ (y : U) (v w : TangentSpace I y),
        A.inner y v w = g.inner (Phi (y : M))
          (mfderiv I J Phi (y : M) v) (mfderiv I J Phi (y : M) w)) :
      A = Diffeomorph.pullbackMetricCross (g.restrictOpen V) D := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner]
    change A.inner y v w = g.inner (Phi (y : M))
      (mfderiv I J (PartialDiffeomorph.toOpensDiffeo Phi hU) y v)
      (mfderiv I J (PartialDiffeomorph.toOpensDiffeo Phi hU) y w)
    rw [PartialDiffeomorph.mfderiv_toOpensDiffeo, PartialDiffeomorph.mfderiv_toOpensDiffeo]
    exact h y v w
  rw [hmetric Gk gk hk, hmetric GInf gInf hInf, hmetric GRef gRef hRef]
  exact (metricDerivNorm_pullbackCross (I := I) (J := J)
    (gk.restrictOpen V) (gInf.restrictOpen V) (gRef.restrictOpen V) D a x).trans
      (metricDerivNorm_restrict_open (I := J) gk gInf gRef V a (D x))

end DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.CheegerGromovCompactness
open Set Filter
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
variable {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [T2Space Q] [IsManifold I ∞ Q]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [IsManifold J ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]

omit [T2Space N] in
theorem metricDerivNorm_relative_pullback
    (Φ : PartialDiffeomorph I J Q M (∞ : WithTop ℕ∞))
    (Ψ : PartialDiffeomorph I J Q N (∞ : WithTop ℕ∞))
    (U : TopologicalSpace.Opens Q) [SigmaCompactSpace U]
    (hΦ : (U : Set Q) ⊆ Φ.source) (hΨ : (U : Set Q) ⊆ Ψ.source)
    (g : SmoothRiemannianMetric J M) (h : SmoothRiemannianMetric J N)
    (GΦ GΨ : SmoothRiemannianMetric I U)
    (hGΦ : ∀ (z : U) (v w : TangentSpace I z),
      GΦ.inner z v w = g.inner ((Φ : Q → M) z)
        (mfderiv I J (Φ : Q → M) (z : Q) v) (mfderiv I J (Φ : Q → M) (z : Q) w))
    (hGΨ : ∀ (z : U) (v w : TangentSpace I z),
      GΨ.inner z v w = h.inner ((Ψ : Q → N) z)
        (mfderiv I J (Ψ : Q → N) (z : Q) v) (mfderiv I J (Ψ : Q → N) (z : Q) w))
    (A : SmoothRiemannianMetric J M) (a : ℕ) (x : U)
    (hA : ∀ᶠ y in nhds ((Φ : Q → M) x), ∀ v w : TangentSpace J y,
      A.inner y v w = h.inner ((Φ.symm.trans Ψ) y)
        (mfderiv J J (Φ.symm.trans Ψ : M → N) y v)
        (mfderiv J J (Φ.symm.trans Ψ : M → N) y w)) :
    metricDerivNorm (I := J) a A g g ((Φ : Q → M) x) =
      metricDerivNorm (I := I) a GΨ GΦ GΦ x := by
  let W : TopologicalSpace.Opens M :=
    ⟨(Φ : Q → M) '' (U : Set Q), image_opens_isOpen Φ hΦ⟩
  let e : Diffeomorph I J U W (∞ : WithTop ℕ∞) := PartialDiffeomorph.toOpensDiffeo Φ hΦ
  let AΦ : SmoothRiemannianMetric I U := Diffeomorph.pullbackMetricCross (A.restrictOpen W) e
  have hAΦ : ∀ (z : U) (v w : TangentSpace I z),
      AΦ.inner z v w = A.inner ((Φ : Q → M) z)
        (mfderiv I J (Φ : Q → M) (z : Q) v) (mfderiv I J (Φ : Q → M) (z : Q) w) := by
    intro z v w
    rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner,
      PartialDiffeomorph.mfderiv_toOpensDiffeo, PartialDiffeomorph.mfderiv_toOpensDiffeo]
    rfl
  have hinner : ∀ᶠ z : U in nhds x, ∀ v w : TangentSpace I z,
      AΦ.inner z v w = GΨ.inner z v w := by
    have hc : ContinuousAt (fun z : U => (Φ : Q → M) z) x :=
      ((Φ.contMDiffOn_toFun.continuousOn.mono hΦ).continuousAt
        (U.isOpen.mem_nhds x.2)).comp continuous_subtype_val.continuousAt
    filter_upwards [hc.eventually hA] with z hz v w
    rw [hAΦ z v w, hGΨ z v w]
    have hmap : (Φ.symm.trans Ψ) ((Φ : Q → M) z) = (Ψ : Q → N) z := by
      rw [_root_.PartialDiffeomorph.trans_apply, _root_.PartialDiffeomorph.symm_apply_apply Φ (hΦ z.2)]
    have hΦd : MDifferentiableAt I J (Φ : Q → M) (z : Q) :=
      (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (hΦ z.2))).mdifferentiableAt (by decide)
    have hmem : ((Φ : Q → M) z) ∈ (Φ.symm.trans Ψ).source := by
      rw [_root_.PartialDiffeomorph.trans_source]
      refine ⟨Φ.map_source (hΦ z.2), ?_⟩
      simpa only [Set.mem_preimage, _root_.PartialDiffeomorph.symm_apply_apply Φ (hΦ z.2)] using hΨ z.2
    have hFd : MDifferentiableAt J J (Φ.symm.trans Ψ : M → N) ((Φ : Q → M) z) :=
      ((Φ.symm.trans Ψ).contMDiffOn_toFun.contMDiffAt
        ((Φ.symm.trans Ψ).open_source.mem_nhds hmem)).mdifferentiableAt (by decide)
    have hcomp : (mfderiv J J (Φ.symm.trans Ψ : M → N) ((Φ : Q → M) z)).comp
          (mfderiv I J (Φ : Q → M) (z : Q)) = mfderiv I J (Ψ : Q → N) (z : Q) := by
      rw [← mfderiv_comp (z : Q) hFd hΦd]
      apply Filter.EventuallyEq.mfderiv_eq
      filter_upwards [Φ.open_source.mem_nhds (hΦ z.2)] with q hq
      rw [Function.comp_apply, _root_.PartialDiffeomorph.trans_apply,
        _root_.PartialDiffeomorph.symm_apply_apply Φ hq]
    rw [hz _ _]
    change h.inner ((Φ.symm.trans Ψ) ((Φ : Q → M) z))
      (((mfderiv J J (Φ.symm.trans Ψ : M → N) ((Φ : Q → M) z)).comp
        (mfderiv I J (Φ : Q → M) (z : Q))) v)
      (((mfderiv J J (Φ.symm.trans Ψ : M → N) ((Φ : Q → M) z)).comp
        (mfderiv I J (Φ : Q → M) (z : Q))) w) = _
    rw [hcomp, hmap]
  have heqnorm : metricDerivNorm (I := I) a AΦ GΦ GΦ x =
      metricDerivNorm (I := I) a GΨ GΦ GΦ x :=
    metricDerivNorm_eq_of_metric_eventuallyEq (I := I) a AΦ GΨ GΦ GΦ x hinner
  have hnorm := metricDerivNorm_eq_of_partialDiffeomorph_inner Φ hΦ A g g AΦ GΦ GΦ hAΦ hGΦ hGΦ a x
  exact hnorm.symm.trans heqnorm

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Convergence/DerivativeNorm/PartialDiffeomorph.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Relative.lean ======
section


set_option autoImplicit false
noncomputable section
universe u uQ uE uF uH uH'
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness
open Set Filter
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {H' : Type uH'} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
variable {Q : Type uQ} [TopologicalSpace Q] [ChartedSpace H Q] [T2Space Q] [IsManifold I ∞ Q]
variable {M N : Type u} [TopologicalSpace M] [ChartedSpace H' M] [T2Space M]
  [IsManifold J ∞ M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [T2Space N]
  [IsManifold J ∞ N] [SigmaCompactSpace N]

omit [T2Space N] [SigmaCompactSpace N] in
theorem exists_relative_map_metric_approximation_of_pullback_bound
    (Φ : PartialDiffeomorph I J Q M ∞) (Ψ : PartialDiffeomorph I J Q N ∞)
    (U : TopologicalSpace.Opens Q) [SigmaCompactSpace U]
    (hΦ : (U : Set Q) ⊆ Φ.source) (hΨ : (U : Set Q) ⊆ Ψ.source)
    (g : SmoothRiemannianMetric J M) (h : SmoothRiemannianMetric J N)
    (GΦ GΨ : SmoothRiemannianMetric I U)
    (hGΦ : ∀ (z : U) (v w : TangentSpace I z),
      GΦ.inner z v w = g.inner ((Φ : Q → M) z)
        (mfderiv I J (Φ : Q → M) (z : Q) v) (mfderiv I J (Φ : Q → M) (z : Q) w))
    (hGΨ : ∀ (z : U) (v w : TangentSpace I z),
      GΨ.inner z v w = h.inner ((Ψ : Q → N) z)
        (mfderiv I J (Ψ : Q → N) (z : Q) v) (mfderiv I J (Ψ : Q → N) (z : Q) w))
    {K K' : Set M} {L : Set U} (hK' : IsCompact K') (hKK' : K ⊆ interior K')
    (hsrc : K' ⊆ (Φ.symm.trans Ψ).source)
    (hcapture : K ⊆ (fun z : U => (Φ : Q → M) z) '' L)
    {p : ℕ} {eps : ℝ} (heps : 0 < eps) (heps1 : eps < 1)
    (hbound : ∀ a ≤ p, ∀ z ∈ L, metricDerivNorm (I := I) a GΨ GΦ GΦ z ≤ eps) :
    Nonempty (MapMetricApproximationOn (I := J) K eps p (Φ.symm.trans Ψ : M → N) g h) := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hKK : K ⊆ K' := hKK'.trans interior_subset
  have hKsrc : K ⊆ (Φ.symm.trans Ψ).source := hKK.trans hsrc
  obtain ⟨P, A, hPA, hA, hP⟩ :=
    exists_metric_tensor_field_eq_pullback_on_compact (I := J) (Φ.symm.trans Ψ) hK' hsrc h g
  refine ⟨MapMetricApproximationOn.ofMetricDerivNorm A g h heps heps1
    ((Φ.symm.trans Ψ).contMDiffOn_toFun.mono hKsrc) ?_ ?_⟩
  · intro y hy v
    rw [← hPA]
    exact hP y (hKK hy) v
  · intro a ha y hy
    obtain ⟨z, hz, rfl⟩ := hcapture hy
    have hnear : ∀ᶠ y in nhds ((Φ : Q → M) z), ∀ v w : TangentSpace J y,
        A.inner y v w = h.inner ((Φ.symm.trans Ψ) y)
          (mfderiv J J (Φ.symm.trans Ψ : M → N) y v)
          (mfderiv J J (Φ.symm.trans Ψ : M → N) y w) := by
      filter_upwards [isOpen_interior.mem_nhds (hKK' hy)] with y hy
      exact hA y (interior_subset hy)
    rw [metricDerivNorm_relative_pullback Φ Ψ U hΦ hΨ g h GΦ GΨ hGΦ hGΨ A a z hnear]
    exact hbound a ha z hz

theorem exists_relative_partial_diffeomorph_metric_approximation_of_pullback_bounds
    (Φ : PartialDiffeomorph I J Q M ∞) (Ψ : PartialDiffeomorph I J Q N ∞)
    (U : TopologicalSpace.Opens Q) [SigmaCompactSpace U]
    (hΦ : (U : Set Q) ⊆ Φ.source) (hΨ : (U : Set Q) ⊆ Ψ.source)
    (g : SmoothRiemannianMetric J M) (h : SmoothRiemannianMetric J N)
    (GΦ GΨ : SmoothRiemannianMetric I U)
    (hGΦ : ∀ (z : U) (v w : TangentSpace I z),
      GΦ.inner z v w = g.inner ((Φ : Q → M) z)
        (mfderiv I J (Φ : Q → M) (z : Q) v) (mfderiv I J (Φ : Q → M) (z : Q) w))
    (hGΨ : ∀ (z : U) (v w : TangentSpace I z),
      GΨ.inner z v w = h.inner ((Ψ : Q → N) z)
        (mfderiv I J (Ψ : Q → N) (z : Q) v) (mfderiv I J (Ψ : Q → N) (z : Q) w))
    {K K' : Set M} {L : Set U} (hK' : IsCompact K') (hKK' : K ⊆ interior K')
    (hsrc : K' ⊆ (Φ.symm.trans Ψ).source)
    (hcapture : K ⊆ (fun z : U => (Φ : Q → M) z) '' L)
    {p : ℕ} {eps : ℝ} (heps : 0 < eps) (heps1 : eps < 1)
    (hforward : ∀ a ≤ p, ∀ z ∈ L, metricDerivNorm (I := I) a GΨ GΦ GΦ z ≤ eps)
    (hreverse : ∀ a ≤ p, ∀ z ∈ L, metricDerivNorm (I := I) a GΦ GΨ GΨ z ≤ eps) :
    Nonempty (PartialDiffeomorphMetricApproximation (I := J) K eps p (Φ.symm.trans Ψ) g h) := by
  let R := Φ.symm.trans Ψ
  obtain ⟨hfwd⟩ := exists_relative_map_metric_approximation_of_pullback_bound Φ Ψ U hΦ hΨ
    g h GΦ GΨ hGΦ hGΨ hK' hKK' hsrc hcapture heps heps1 hforward
  have hKK : K ⊆ K' := hKK'.trans interior_subset
  have hRK' : IsCompact ((R : M → N) '' K') :=
    hK'.image_of_continuousOn (R.contMDiffOn_toFun.continuousOn.mono hsrc)
  have hRinterior : (R : M → N) '' K ⊆ interior ((R : M → N) '' K') := by
    apply (Set.image_mono hKK').trans
    exact interior_maximal (Set.image_mono interior_subset)
      (R.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_interior
        (interior_subset.trans hsrc))
  have hRsrc : (R : M → N) '' K' ⊆ (Ψ.symm.trans Φ).source := by
    rintro y ⟨x, hx, rfl⟩
    change R x ∈ R.target
    exact R.map_source (hsrc hx)
  have hRcapture : (R : M → N) '' K ⊆ (fun z : U => (Ψ : Q → N) z) '' L := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hcapture hx
    refine ⟨z, hz, ?_⟩
    change Ψ z = (Φ.symm.trans Ψ) (Φ z)
    rw [_root_.PartialDiffeomorph.trans_apply,
      _root_.PartialDiffeomorph.symm_apply_apply Φ (hΦ z.property)]
  obtain ⟨hrev⟩ := exists_relative_map_metric_approximation_of_pullback_bound Ψ Φ U hΨ hΦ
    h g GΨ GΦ hGΨ hGΦ hRK' hRinterior hRsrc hRcapture heps heps1 hreverse
  exact ⟨{ source_sub := hKK.trans hsrc, forward := hfwd, reverse := hrev }⟩


theorem MetricCInfConvergenceOnCompacts.eventually_relative_partial_diffeomorph_metric_approximation
    {Y : ℕ → Type u} [∀ k, TopologicalSpace (Y k)] [∀ k, ChartedSpace H' (Y k)]
    [∀ k, T2Space (Y k)] [∀ k, IsManifold J ∞ (Y k)] [∀ k, SigmaCompactSpace (Y k)]
    (U : TopologicalSpace.Opens Q) [SigmaCompactSpace U]
    (G : ℕ → SmoothRiemannianMetric I U) (gInf : SmoothRiemannianMetric I U)
    (hconv : MetricCInfConvergenceOnCompacts (I := I) G gInf gInf)
    (g : ∀ k, SmoothRiemannianMetric J (Y k))
    {L : Set U} (hL : IsCompact L) (p : ℕ) {eps : ℝ}
    (heps : 0 < eps) (heps1 : eps < 1) :
    ∃ n₀ : ℕ, ∀ k : ℕ, n₀ ≤ k → ∀ l : ℕ, n₀ ≤ l →
      ∀ (Φ : PartialDiffeomorph I J Q (Y k) ∞)
        (Ψ : PartialDiffeomorph I J Q (Y l) ∞),
      (U : Set Q) ⊆ Φ.source → (U : Set Q) ⊆ Ψ.source →
      (∀ (z : U) (v w : TangentSpace I z),
        (G k).inner z v w = (g k).inner ((Φ : Q → Y k) z)
          (mfderiv I J (Φ : Q → Y k) (z : Q) v)
          (mfderiv I J (Φ : Q → Y k) (z : Q) w)) →
      (∀ (z : U) (v w : TangentSpace I z),
        (G l).inner z v w = (g l).inner ((Ψ : Q → Y l) z)
          (mfderiv I J (Ψ : Q → Y l) (z : Q) v)
          (mfderiv I J (Ψ : Q → Y l) (z : Q) w)) →
      ∀ K K' : Set (Y k), IsCompact K' → K ⊆ interior K' →
        K' ⊆ (Φ.symm.trans Ψ).source →
        K ⊆ (fun z : U => (Φ : Q → Y k) z) '' L →
        Nonempty (PartialDiffeomorphMetricApproximation (I := J) K eps p
          (Φ.symm.trans Ψ) (g k) (g l)) := by
  obtain ⟨n₀, hn₀⟩ := hconv.eventually_pairwise_metric_deriv_norm G gInf hL p heps
  refine ⟨n₀, ?_⟩
  intro k hk l hl Φ Ψ hΦ hΨ hGΦ hGΨ K K' hK' hKK' hsrc hcapture
  exact exists_relative_partial_diffeomorph_metric_approximation_of_pullback_bounds Φ Ψ U
    hΦ hΨ (g k) (g l) (G k) (G l) hGΦ hGΨ hK' hKK' hsrc hcapture heps heps1
    (fun a ha z hz => (hn₀ l hl k hk a ha z hz).le)
    (fun a ha z hz => (hn₀ k hk l hl a ha z hz).le)

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Relative.lean ======
