-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/DirectLimit/Convergence.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/QuadraticBounds.lean, DifferentialGeometry/Geometry/Metric/Pullback/PartialDiffeomorph/Curvature.lean, DifferentialGeometry/Geometry/Metric/DirectLimit/Curvature.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/ScalarConvergence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.DirectLimit.Defs
import Submission.DG.Geometry.Metric.Convergence.Metric.QuadraticBounds
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Basic
import Submission.DG.Geometry.Compactness.CheegerGromov.Limit.Metric.BallSystem.Basic
import Submission.DG.Geometry.Metric.Pullback.PartialDiffeomorph.Basic
import Submission.DG.Geometry.Curvature.Naturality.Pullback.LocalCross
import Submission.DG.Geometry.Metric.Convergence.Curvature.Scalar

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/DirectLimit/Convergence.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.SmoothSeqSystem

open Filter Set
open CheegerGromovCompactness
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {A : ℕ → Type*} [∀ j, TopologicalSpace (A j)] [∀ j, ChartedSpace H (A j)]
  [∀ j, IsManifold I ∞ (A j)] [∀ j, T2Space (A j)]
  [∀ j, Nonempty (A j)]
  {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)]

private theorem mfderiv_incl_surjective
    (S : SmoothSeqSystem I A) (gInf : ∀ j, SmoothRiemannianMetric I (A j))
    (hg : S.MetricCocycle gInf) (j : ℕ) (a : A j) :
    Function.Surjective (mfderiv I I (S.toSeqSystem.incl j) a) := by
  let D := mfderiv I I (S.toSeqSystem.incl j) a
  have hinj : Function.Injective D := by
    intro v w hvw
    have hzero : D (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have hinner := S.limitMetric_pullback gInf hg j a (v - w) (v - w)
    change (S.limitMetric gInf hg).inner _ (D (v - w)) (D (v - w)) = _ at hinner
    rw [hzero] at hinner
    have hvanish : (gInf j).inner a (v - w) (v - w) = 0 := by simpa using hinner.symm
    by_contra hvw'
    exact (ne_of_gt ((gInf j).pos a (v - w) (sub_ne_zero.mpr hvw'))) hvanish
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rfl : Module.finrank ℝ (TangentSpace I a) =
      Module.finrank ℝ (TangentSpace I (S.toSeqSystem.incl j a)))
    (f := D.toLinearMap)).1 hinj

theorem eventually_quadratic_bounds_of_pullback_convergence
    (S : SmoothSeqSystem I A) (gInf : ∀ j, SmoothRiemannianMetric I (A j))
    (hg : S.MetricCocycle gInf)
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (Φ : ∀ k, PartialDiffeomorph I I S.toSeqSystem.Lim (M k) ∞)
    (hsource : ∀ j, ∀ᶠ k in atTop, Set.range (S.toSeqSystem.incl j) ⊆ (Φ k).source)
    (gPull : ∀ j, ℕ → SmoothRiemannianMetric I (A j))
    (gRef : ∀ j, SmoothRiemannianMetric I (A j))
    (hconv : ∀ j, ∀ K : Set (A j), IsCompact K →
      MetricCPConvergenceOn K 0 (gPull j) (gInf j) (gRef j))
    (hinner : ∀ j, ∀ᶠ k in atTop, ∀ (a : A j) (v : TangentSpace I a),
      (gPull j k).inner a v v =
        (g k).inner ((Φ k) (S.toSeqSystem.incl j a))
          (mfderiv I I ((Φ k : S.toSeqSystem.Lim → M k) ∘ S.toSeqSystem.incl j) a v)
          (mfderiv I I ((Φ k : S.toSeqSystem.Lim → M k) ∘ S.toSeqSystem.incl j) a v))
    {K : Set S.toSeqSystem.Lim} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, K ⊆ (Φ k).source ∧ ∀ z ∈ K, ∀ v : TangentSpace I z,
      (1 - ε) * (S.limitMetric gInf hg).inner z v v ≤
        (g k).inner (Φ k z) (mfderiv I I (Φ k : S.toSeqSystem.Lim → M k) z v)
          (mfderiv I I (Φ k : S.toSeqSystem.Lim → M k) z v) ∧
      (g k).inner (Φ k z) (mfderiv I I (Φ k : S.toSeqSystem.Lim → M k) z v)
          (mfderiv I I (Φ k : S.toSeqSystem.Lim → M k) z v) ≤
        (1 + ε) * (S.limitMetric gInf hg).inner z v v := by
  obtain ⟨j, Kj, hKj, rfl⟩ := S.toSeqSystem.exists_compact_stage_representation hK
  filter_upwards [hsource j, hinner j,
    (hconv j Kj hKj).eventually_quadratic_bounds hKj hε] with k hsrc hmetric hquad
  refine ⟨(Set.image_subset_range _ _).trans hsrc, ?_⟩
  rintro z ⟨a, ha, rfl⟩ v
  obtain ⟨w, rfl⟩ := mfderiv_incl_surjective S gInf hg j a v
  rw [S.limitMetric_pullback gInf hg j a w w]
  have hΦ := (Φ k).mdifferentiableAt (by simp) (hsrc ⟨a, rfl⟩)
  have hincl := (S.contMDiff_incl j a).mdifferentiableAt (by simp)
  have hmetric' := hmetric a w
  rw [mfderiv_comp_apply a hΦ hincl] at hmetric'
  rw [← hmetric']
  exact hquad a ha w

end DifferentialGeometry.SmoothSeqSystem
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/DirectLimit/Convergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/QuadraticBounds.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : ℕ → Type*} [∀ j, MetricSpace (M j)] [∀ j, ChartedSpace H (M j)]
  [∀ j, IsManifold I ∞ (M j)]

theorem eventually_quadratic_bounds_of_chain_pullback_convergence
    (U : ∀ j, Opens (M j)) [∀ j, Nonempty (U j)]
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) ∞)
    (hUstep : ∀ j, (U j : Set (M j)) ⊆ (Ψ j).source)
    (hmap : ∀ j, (Ψ j : M j → M (j + 1)) '' (U j : Set (M j)) ⊆
      (U (j + 1) : Set (M (j + 1))))
    (hU : ∀ j l, (U j : Set (M j)) ⊆ (chainComp Ψ j l).source)
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (gInf gRef : ∀ j, SmoothRiemannianMetric I (U j))
    (hg : (SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap).MetricCocycle gInf)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hconv : ∀ j, ∀ K : Set (U j), IsCompact K → MetricCPConvergenceOn K 0
      (fun k => chainPullbackSeq Ψ g (U j) (hU j) (φ k - j)) (gInf j) (gRef j)) :
    let S := SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap
    ∀ K : Set S.toSeqSystem.Lim, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop,
        let Φ := PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo (φ k)) rfl
        K ⊆ Φ.source ∧ ∀ z ∈ K, ∀ v : TangentSpace I z,
          (1 - ε) * (S.limitMetric gInf hg).inner z v v ≤
            (g (φ k)).inner (Φ z) (mfderiv I I Φ z v) (mfderiv I I Φ z v) ∧
          (g (φ k)).inner (Φ z) (mfderiv I I Φ z v) (mfderiv I I Φ z v) ≤
            (1 + ε) * (S.limitMetric gInf hg).inner z v v := by
  let S := SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap
  dsimp only
  intro K hK ε hε
  let Φ : ∀ m, PartialDiffeomorph I I S.toSeqSystem.Lim (M m) ∞ :=
    fun m => PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo m) rfl
  apply S.eventually_quadratic_bounds_of_pullback_convergence gInf hg
    (fun k => g (φ k)) (fun k => Φ (φ k)) ?_
    (fun j k => chainPullbackSeq Ψ g (U j) (hU j) (φ k - j)) gRef hconv ?_ hK hε
  · intro j
    filter_upwards [eventually_ge_atTop j] with k hk
    exact S.toSeqSystem.range_incl_mono (hk.trans (hφ.id_le k))
  · intro j
    filter_upwards [eventually_ge_atTop j] with k hk
    have hj : j ≤ φ k := hk.trans (hφ.id_le k)
    have hgeneral (l : ℕ) (a : U j) (v : TangentSpace I a) :
        (chainPullbackSeq Ψ g (U j) (hU j) l).inner a v v =
          (g (j + l)).inner (Φ (j + l) (S.toSeqSystem.incl j a))
            (mfderiv I I ((Φ (j + l) : S.toSeqSystem.Lim → M (j + l)) ∘
              S.toSeqSystem.incl j) a v)
            (mfderiv I I ((Φ (j + l) : S.toSeqSystem.Lim → M (j + l)) ∘
              S.toSeqSystem.incl j) a v) := by
      have hfun : (Φ (j + l) : S.toSeqSystem.Lim → M (j + l)) ∘ S.toSeqSystem.incl j =
          fun x : U j => chainComp Ψ j l (x : M j) := by
        funext x
        exact SmoothSeqSystem.ofPartialDiffeomorphs_invIncl_incl U Ψ hUstep hmap j l x
      have hpoint : Φ (j + l) (S.toSeqSystem.incl j a) = chainComp Ψ j l (a : M j) :=
        congrFun hfun a
      rw [hfun, hpoint, chainPullbackSeq, PartialDiffeomorph.pullbackMetricOn_inner]
      have hdiff := (chainComp Ψ j l).mdifferentiableAt (by simp) (hU j l a.2)
      have hval := (contMDiff_subtype_val (I := I) (U := U j) (n := ∞)).mdifferentiableAt
        (by simp) (x := a)
      have hcomp := mfderiv_comp_apply a hdiff hval v
      rw [mfderiv_subtype_val_apply] at hcomp
      change mfderiv I I (fun x : U j => chainComp Ψ j l (x : M j)) a v = _ at hcomp
      rw [hcomp]
    intro a v
    generalize φ k = m at hj ⊢
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
    simpa only [Nat.add_sub_cancel_left] using hgeneral l a v

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem eventually_enorm_mfderiv_le_of_chain_pullback_convergence
    (U : ∀ j, Opens (M j)) [∀ j, Nonempty (U j)]
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) ∞)
    (hUstep : ∀ j, (U j : Set (M j)) ⊆ (Ψ j).source)
    (hmap : ∀ j, (Ψ j : M j → M (j + 1)) '' (U j : Set (M j)) ⊆
      (U (j + 1) : Set (M (j + 1))))
    (hU : ∀ j l, (U j : Set (M j)) ⊆ (chainComp Ψ j l).source)
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (gInf gRef : ∀ j, SmoothRiemannianMetric I (U j))
    (hg : (SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap).MetricCocycle gInf)
    [Bundle.RiemannianBundle (fun z :
      (SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap).toSeqSystem.Lim => TangentSpace I z)]
    [∀ j, Bundle.RiemannianBundle (fun z : M j => TangentSpace I z)]
    (hGNorm : Geometry.Riemannian.IsMetricNorm
      ((SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap).limitMetric gInf hg))
    (hgNorm : ∀ j, Geometry.Riemannian.IsMetricNorm (g j))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hconv : ∀ j, ∀ K : Set (U j), IsCompact K → MetricCPConvergenceOn K 0
      (fun k => chainPullbackSeq Ψ g (U j) (hU j) (φ k - j)) (gInf j) (gRef j)) :
    let S := SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap
    ∀ K : Set S.toSeqSystem.Lim, IsCompact K → ∀ L : ℝ, 1 < L →
      ∀ᶠ k in atTop,
        let Φ : PartialDiffeomorph I I S.toSeqSystem.Lim (M (φ k)) ∞ :=
          PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo (φ k)) rfl
        K ⊆ Φ.source ∧ (∀ z ∈ K, ContMDiffAt I I 1 Φ z) ∧
          ∀ z ∈ K, ∀ v : TangentSpace I z,
            ‖mfderiv I I (Φ : S.toSeqSystem.Lim → M (φ k)) z v‖ₑ ≤ ENNReal.ofReal L * ‖v‖ₑ := by
  let S := SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap
  dsimp only
  intro K hK L hL
  have hL0 : 0 ≤ L := by linarith
  have hε : 0 < L ^ 2 - 1 := by nlinarith
  filter_upwards [eventually_quadratic_bounds_of_chain_pullback_convergence
    U Ψ hUstep hmap hU g gInf gRef hg φ hφ hconv K hK (L ^ 2 - 1) hε] with k hk
  let Φ := PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo (φ k)) rfl
  refine ⟨hk.1, ?_, ?_⟩
  · intro z hz
    exact ((Φ.contMDiffOn_toFun.contMDiffAt
      (Φ.open_source.mem_nhds (hk.1 hz))).of_le (by simp))
  · intro z hz v
    rw [hgNorm, hGNorm, ← ENNReal.ofReal_mul hL0]
    apply ENNReal.ofReal_le_ofReal
    have hupper := (hk.2 z hz v).2
    have heq : 1 + (L ^ 2 - 1) = L ^ 2 := by ring
    rw [heq] at hupper
    calc
      _ ≤ Real.sqrt (L ^ 2 * (S.limitMetric gInf hg).inner z v v) :=
        Real.sqrt_le_sqrt hupper
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL0]

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/QuadraticBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Pullback/PartialDiffeomorph/Curvature.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Set TopologicalSpace
open Geometry.Curvature
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

namespace PartialDiffeomorph

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

theorem metricScalarAt_pullbackMetricOn
    (Φ : PartialDiffeomorph I I M N ∞) (U : Opens M) (hU : (U : Set M) ⊆ Φ.source)
    (g : SmoothRiemannianMetric I N) (x : U) :
    metricScalarAt (I := I) (PartialDiffeomorph.pullbackMetricOn Φ U hU g) x =
      metricScalarAt (I := I) g (Φ x) := by
  have hloc : IsLocalDiffeomorph I I ∞ (fun x : U => Φ (x : M)) := by
    intro x
    exact IsLocalDiffeomorphAt.comp I N
      (isLocalDiffeomorph_subtype_val U x) (Φ.isLocalDiffeomorphAt I I ∞ (hU x.2))
  have heq : PartialDiffeomorph.pullbackMetricOn Φ U hU g = localPullMetric g (fun x : U => Φ (x : M)) hloc := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [pullbackMetricOn_inner, localPullMetric_inner]
    have hcomp := mfderiv_comp_apply x
      ((Φ.isLocalDiffeomorphAt I I ∞ (hU x.2)).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_subtype_val U x).mdifferentiableAt (by simp))
    simp only [mfderiv_subtype_val_apply] at hcomp
    exact congrArg₂ (fun v w => g.inner (Φ (x : M)) v w) (hcomp v).symm (hcomp w).symm
  rw [heq, metricScalarAt_localPull]

end PartialDiffeomorph

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Pullback/PartialDiffeomorph/Curvature.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/DirectLimit/Curvature.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Set TopologicalSpace
open Geometry.Curvature
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

namespace SmoothSeqSystem

variable {A : ℕ → Type*} [∀ j, TopologicalSpace (A j)] [∀ j, ChartedSpace H (A j)]
  [∀ j, IsManifold I ∞ (A j)] [∀ j, T2Space (A j)] [∀ j, Nonempty (A j)]

theorem metricScalarAt_limitMetric_incl
    (S : SmoothSeqSystem I A) (gInf : ∀ j, SmoothRiemannianMetric I (A j))
    (hg : S.MetricCocycle gInf) (j : ℕ) (a : A j) :
    metricScalarAt (I := I) (S.limitMetric gInf hg) (S.toSeqSystem.incl j a) =
      metricScalarAt (I := I) (gInf j) a := by
  have hloc : IsLocalDiffeomorph I I ∞ (S.toSeqSystem.incl j) := fun a =>
    (S.inclPartialDiffeo j).symm.isLocalDiffeomorphAt I I ∞ (show a ∈ Set.univ from mem_univ a)
  have heq : gInf j = localPullMetric (S.limitMetric gInf hg) (S.toSeqSystem.incl j) hloc := by
    apply SmoothRiemannianMetric.ext_inner
    intro a v w
    rw [localPullMetric_inner, S.limitMetric_pullback]
  rw [heq, metricScalarAt_localPull]

end SmoothSeqSystem

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/DirectLimit/Curvature.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/ScalarConvergence.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Filter Set TopologicalSpace
open Geometry.Curvature
open scoped Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type*} [∀ j, MetricSpace (M j)] [∀ j, ChartedSpace H (M j)]
  [∀ j, IsManifold I ∞ (M j)]

section ScalarCompatibility

variable {M0 : Type*} [TopologicalSpace M0] [ChartedSpace H M0]
  [T2Space M0] [IsManifold I ∞ M0] [SigmaCompactSpace M0]

theorem MetricCPConvergenceOn.tendstoUniformlyOn_metricScalarAt
    {gSeq : ℕ → SmoothRiemannianMetric I M0} {gInf gRef : SmoothRiemannianMetric I M0}
    {K : Set M0} (hconv : MetricCPConvergenceOn K 2 gSeq gInf gRef) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x => metricScalarAt (I := I) (gSeq n) x)
      (fun x => metricScalarAt (I := I) gInf x) atTop K := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hzero : MetricCPConvergenceOn K 0 gSeq gInf gRef := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hconv (ε / 2) (by positivity)
    refine ⟨n₀, fun n hn => ?_⟩
    apply lt_of_le_of_lt (metricDerivNormSupOn_le_of_forall K 0 (gSeq n) gInf gRef
      (ε / 2) (by positivity) ?_) (by linarith)
    intro a ha x hx
    exact (derivNorm_le_sup hK (by omega : a ≤ 2) (gSeq n) gInf gRef hx).trans
      (hn₀ n hn).le
  obtain ⟨c, hc, hcBound⟩ := metric_lower_on hK gInf gRef
  have hquad := hzero.eventually_quadratic_bounds hK (show 0 < (1 / 2 : ℝ) by norm_num)
  have hlower : ∀ᶠ n in atTop, ∀ x ∈ K, ∀ v : TangentSpace I x,
      (c / 2) * gRef.inner x v v ≤ (gSeq n).inner x v v := by
    filter_upwards [hquad] with n hn
    intro x hx v
    have hb := hcBound x hx v
    have hq := (hn x hx v).1
    nlinarith
  obtain ⟨B₀, hB₀⟩ := metricCovDerivNorm_bddOn hK 0 gInf gRef
  obtain ⟨B₁, hB₁⟩ := metricCovDerivNorm_bddOn hK 1 gInf gRef
  obtain ⟨B₂, hB₂⟩ := metricCovDerivNorm_bddOn hK 2 gInf gRef
  let B := max 0 (max B₀ (max B₁ B₂)) + 1
  have hBlim : ∀ x ∈ K, ∀ a : ℕ, a ≤ 2 → metricCovDerivNorm a gInf gRef x ≤ B - 1 := by
    intro x hx a ha
    have h0 : B₀ ≤ B - 1 := by dsimp [B]; grind
    have h1 : B₁ ≤ B - 1 := by dsimp [B]; grind
    have h2 : B₂ ≤ B - 1 := by dsimp [B]; grind
    interval_cases a
    · exact (hB₀ x hx).trans h0
    · exact (hB₁ x hx).trans h1
    · exact (hB₂ x hx).trans h2
  obtain ⟨n₀, hn₀⟩ := hconv 1 zero_lt_one
  have hBseq : ∀ᶠ n in atTop, ∀ x ∈ K, ∀ a : ℕ, a ≤ 2 →
      metricCovDerivNorm a (gSeq n) gRef x ≤ B := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    intro x hx a ha
    have hb := covNorm_le_add a (gSeq n) gInf gRef x
    have hd := (derivNorm_le_sup hK ha (gSeq n) gInf gRef hx).trans_lt (hn₀ n hn)
    linarith [hBlim x hx a ha]
  obtain ⟨C, hC, hbound⟩ := exists_abs_metricScalarAt_sub_le gRef hK (c / 2) B (by positivity)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ := ε / (3 * C + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨n₁, hn₁⟩ := hconv δ hδ
  filter_upwards [hlower, hBseq, eventually_ge_atTop n₁] with n hnlow hnB hn
  intro x hx
  have hsmall : ∑ q ∈ Finset.range 3, metricDerivNorm q (gSeq n) gInf gRef x ≤ 3 * δ := by
    calc
      _ ≤ ∑ _q ∈ Finset.range 3, δ := Finset.sum_le_sum fun q hq =>
        ((derivNorm_le_sup hK (by have := Finset.mem_range.mp hq; omega : q ≤ 2) (gSeq n) gInf gRef hx).trans_lt
          (hn₁ n hn)).le
      _ = _ := by simp
  have hresult := hbound (gSeq n) gInf hnlow (fun y hy v => by
      have hnn := metric_inner_self_nonneg gRef y v
      have hb := hcBound y hy v
      nlinarith) hnB (fun y hy a ha => (hBlim y hy a ha).trans (by linarith)) x hx
  have hδC : C * (3 * δ) < ε := by
    have hid : δ * (3 * C + 1) = ε := by dsimp [δ]; field_simp
    nlinarith
  rw [Real.dist_eq, abs_sub_comm]
  exact hresult.trans_lt ((mul_le_mul_of_nonneg_left hsmall hC.le).trans_lt hδC)

theorem MetricCPConvergenceOn.tendsto_metricScalarAt_sub_of_eventually_mem
    {gSeq : ℕ → SmoothRiemannianMetric I M0} {gInf gRef : SmoothRiemannianMetric I M0}
    {K : Set M0} (hconv : MetricCPConvergenceOn K 2 gSeq gInf gRef) (hK : IsCompact K)
    {x : ℕ → M0} (hx : ∀ᶠ n in atTop, x n ∈ K) :
    Tendsto (fun n => metricScalarAt (I := I) (gSeq n) (x n) - metricScalarAt (I := I) gInf (x n))
      atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hu := Metric.tendstoUniformlyOn_iff.mp (hconv.tendstoUniformlyOn_metricScalarAt hK) ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.and hx)
  refine ⟨N, fun n hn => ?_⟩
  simpa only [Real.dist_eq, sub_zero, abs_sub_comm] using (hN n hn).1 (x n) (hN n hn).2

end ScalarCompatibility

theorem tendstoUniformlyOn_metricScalarAt_of_chain_pullback_convergence
    (U : ∀ j, Opens (M j)) [∀ j, Nonempty (U j)] [∀ j, SigmaCompactSpace (U j)]
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) ∞)
    (hUstep : ∀ j, (U j : Set (M j)) ⊆ (Ψ j).source)
    (hmap : ∀ j, (Ψ j : M j → M (j + 1)) '' (U j : Set (M j)) ⊆
      (U (j + 1) : Set (M (j + 1))))
    (hU : ∀ j l, (U j : Set (M j)) ⊆ (chainComp Ψ j l).source)
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (gInf gRef : ∀ j, SmoothRiemannianMetric I (U j))
    (hg : (SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap).MetricCocycle gInf)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hconv : ∀ j, ∀ K : Set (U j), IsCompact K → MetricCPConvergenceOn K 2
      (fun k => chainPullbackSeq Ψ g (U j) (hU j) (φ k - j)) (gInf j) (gRef j)) :
    let S := SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap
    let Φ : ∀ k, PartialDiffeomorph I I S.toSeqSystem.Lim (M (φ k)) ∞ :=
      fun k => PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo (φ k)) rfl
    ∀ K : Set S.toSeqSystem.Lim, IsCompact K →
      TendstoUniformlyOn (fun k z => metricScalarAt (I := I) (g (φ k)) (Φ k z))
        (fun z => metricScalarAt (I := I) (S.limitMetric gInf hg) z) atTop K := by
  let S := SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap
  let Φ : ∀ m, PartialDiffeomorph I I S.toSeqSystem.Lim (M m) ∞ :=
    fun m => PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo m) rfl
  dsimp only
  intro K hK
  obtain ⟨j, Kj, hKj, rfl⟩ := S.toSeqSystem.exists_compact_stage_representation hK
  have hstage := (hconv j Kj hKj).tendstoUniformlyOn_metricScalarAt hKj
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hstage ε hε, eventually_ge_atTop j] with k hk hkj
  rintro z ⟨a, ha, rfl⟩
  have hj : j ≤ φ k := hkj.trans (hφ.id_le k)
  have hscalar : metricScalarAt (I := I)
      (chainPullbackSeq Ψ g (U j) (hU j) (φ k - j)) a =
        metricScalarAt (I := I) (g (φ k)) (Φ (φ k) (S.toSeqSystem.incl j a)) := by
    have hgeneral (l : ℕ) : metricScalarAt (I := I)
        (chainPullbackSeq Ψ g (U j) (hU j) l) a =
          metricScalarAt (I := I) (g (j + l)) (Φ (j + l) (S.toSeqSystem.incl j a)) := by
      rw [chainPullbackSeq, PartialDiffeomorph.metricScalarAt_pullbackMetricOn]
      have hpoint : Φ (j + l) (S.toSeqSystem.incl j a) = chainComp Ψ j l (a : M j) :=
        SmoothSeqSystem.ofPartialDiffeomorphs_invIncl_incl U Ψ hUstep hmap j l a
      rw [hpoint]
    generalize φ k = m at hj ⊢
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
    simpa only [Nat.add_sub_cancel_left] using hgeneral l
  change dist (metricScalarAt (I := I) (S.limitMetric gInf hg) (S.toSeqSystem.incl j a))
    (metricScalarAt (I := I) (g (φ k)) (Φ (φ k) (S.toSeqSystem.incl j a))) < ε
  rw [S.metricScalarAt_limitMetric_incl gInf hg j a, ← hscalar]
  exact hk a ha

theorem tendsto_metricScalarAt_inverse_sub_of_chain_pullback_convergence
    (U : ∀ j, Opens (M j)) [∀ j, Nonempty (U j)] [∀ j, SigmaCompactSpace (U j)]
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) ∞)
    (hUstep : ∀ j, (U j : Set (M j)) ⊆ (Ψ j).source)
    (hmap : ∀ j, (Ψ j : M j → M (j + 1)) '' (U j : Set (M j)) ⊆
      (U (j + 1) : Set (M (j + 1))))
    (hU : ∀ j l, (U j : Set (M j)) ⊆ (chainComp Ψ j l).source)
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (gInf gRef : ∀ j, SmoothRiemannianMetric I (U j))
    (hg : (SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap).MetricCocycle gInf)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hconv : ∀ j, ∀ K : Set (U j), IsCompact K → MetricCPConvergenceOn K 2
      (fun k => chainPullbackSeq Ψ g (U j) (hU j) (φ k - j)) (gInf j) (gRef j))
    (y : ∀ k, M (φ k)) :
    let S := SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap
    let Φ : ∀ k, PartialDiffeomorph I I S.toSeqSystem.Lim (M (φ k)) ∞ :=
      fun k => PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo (φ k)) rfl
    (∃ K : Set S.toSeqSystem.Lim, IsCompact K ∧ ∀ᶠ k in atTop,
      (Φ k).symm (y k) ∈ K ∧ Φ k ((Φ k).symm (y k)) = y k) →
    Tendsto (fun k => metricScalarAt (I := I) (g (φ k)) (y k) -
      metricScalarAt (I := I) (S.limitMetric gInf hg) ((Φ k).symm (y k))) atTop (𝓝 0) := by
  let S := SmoothSeqSystem.ofPartialDiffeomorphs U Ψ hUstep hmap
  let Φ : ∀ k, PartialDiffeomorph I I S.toSeqSystem.Lim (M (φ k)) ∞ :=
    fun k => PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo (φ k)) rfl
  dsimp only
  rintro ⟨K, hK, htrap⟩
  have hu := tendstoUniformlyOn_metricScalarAt_of_chain_pullback_convergence
    U Ψ hUstep hmap hU g gInf gRef hg φ hφ hconv K hK
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hu ε hε).and htrap)
  refine ⟨N, fun k hk => ?_⟩
  have hb := (hN k hk).1 ((Φ k).symm (y k)) (hN k hk).2.1
  have hforward : Φ k ((Φ k).symm (y k)) = y k := (hN k hk).2.2
  change dist (metricScalarAt (I := I) (S.limitMetric gInf hg) ((Φ k).symm (y k)))
    (metricScalarAt (I := I) (g (φ k)) (Φ k ((Φ k).symm (y k)))) < ε at hb
  rw [hforward] at hb
  simpa only [Real.dist_eq, sub_zero, abs_sub_comm] using hb

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/ScalarConvergence.lean ======
