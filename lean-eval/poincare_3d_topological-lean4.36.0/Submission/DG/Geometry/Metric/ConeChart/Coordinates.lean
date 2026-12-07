-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/LeviCivita/ConcurrentField.lean, DifferentialGeometry/Geometry/Curvature/Naturality/Pullback/PartialDiffeomorph.lean, DifferentialGeometry/Geometry/Metric/Construction/LocalExtension.lean, DifferentialGeometry/Geometry/Metric/Pullback/PartialDiffeomorph/LocalExtension.lean, DifferentialGeometry/Geometry/Metric/ConeChart/Connection.lean, DifferentialGeometry/Geometry/Metric/ConeChart/Curvature.lean, DifferentialGeometry/Geometry/Metric/ConeChart/Coordinates.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.Naturality.Pullback.Cross
import Submission.DG.Geometry.Curvature.Naturality.OpenSubtype
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens
import Submission.DG.Geometry.Curvature.Naturality.Pullback.LocalCross
import Submission.DG.Geometry.Curvature.Algebraic.CurvatureOperatorConeMetric
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Submission.DG.Geometry.Metric.Construction.OpenExtension
import Submission.DG.Geometry.Metric.Pullback.Cross
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Submission.DG.Geometry.Connection.LeviCivita.Koszul.Metric
import Submission.DG.Geometry.Metric.TensorInner.Fiber.MetricData
import Mathlib.Tactic.FinCases
import Submission.DG.Geometry.Curvature.Metric.ConcurrentField
import Submission.DG.Geometry.Metric.ConeChart.Defs
import Submission.DG.Geometry.Metric.Euclidean.Construction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/ConcurrentField.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold I ∞ N] [T2Space N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] [T2Space M]

theorem exists_concurrent_field_of_partialDiffeomorph
    (g : SmoothRiemannianMetric J M)
    (Φ : PartialDiffeomorph I J N M ∞)
    (gE : SmoothRiemannianMetric I N)
    (V : Opens N) (hV : (V : Set N) ⊆ Φ.source)
    (hmetric : ∀ y ∈ V, ∀ v w : TangentSpace I y, gE.inner y v w =
      g.inner (Φ y) (mfderiv I J Φ y v)
        (mfderiv I J Φ y w))
    (Z : ContMDiffSection I E ∞ (TangentSpace I : N → Type _))
    (hZ : ∀ y ∈ V, ∀ v : TangentSpace I y, metricCov gE Z y v = v) :
    ∃ W : Opens M, (W : Set M) = Φ '' (V : Set N) ∧
      ∃ ZM : ContMDiffSection J F ∞ (TangentSpace J : W → Type _),
        ∀ y : W, ∀ v : TangentSpace J y,
          metricCov (g.restrictOpen W) ZM y v = v := by
  let W : Opens M := ⟨Φ '' (V : Set N), image_opens_isOpen Φ hV⟩
  let Ψ : Diffeomorph I J V W ∞ :=
    DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ hV
  let ZV : ContMDiffSection I E ∞ (TangentSpace I : V → Type _) :=
    ⟨restrictOpenTangentField V Z, contMDiff_restrictOpen_section V Z⟩
  have hd (y : V) (v : TangentSpace I y) : mfderiv I J Ψ y v =
      mfderiv I J Φ (y : N) v :=
    DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo Φ hV y v
  have hg : gE.restrictOpen V = Diffeomorph.pullbackMetricCross (g.restrictOpen W) Ψ := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    erw [SmoothRiemannianMetric.restrictOpen_inner,
      Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner,
      hd, hd]
    exact hmetric y y.2 v w
  refine ⟨W, rfl, pushFwdSectionCross Ψ ZV, ?_⟩
  intro y v
  obtain ⟨x, rfl⟩ := Ψ.surjective y
  let dΨ := Ψ.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0) x
  let a := dΨ.symm v
  have ha : mfderiv I J Ψ x a = v := by
    rw [← Ψ.mfderivToContinuousLinearEquiv_coe
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)]
    exact dΨ.apply_symm_apply v
  have hcov : metricCov (gE.restrictOpen V) ZV x a = a := by
    change metricCov (gE.restrictOpen V) (restrictOpenTangentField V Z) x a = a
    rw [metricCov_restrictOpen_globalSection gE V Z x a]
    exact hZ x x.2 a
  rw [hg] at hcov
  have h := metricCov_pullbackCross (g.restrictOpen W) Ψ ZV x a
  rw [hcov, ha] at h
  exact h.symm

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/ConcurrentField.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/Naturality/Pullback/PartialDiffeomorph.lean ======
section


noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.Geometry.Curvature

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

omit [I.Boundaryless] in
private theorem partialDiffeomorph_restriction_metric_eq_pullback
    (Phi : PartialDiffeomorph I I M N ∞) (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ Phi.source)
    (g : SmoothRiemannianMetric I U) (h : SmoothRiemannianMetric I N)
    (hmet : ∀ x : U, ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (Phi x) (mfderiv I I (Phi : M → N) x v)
        (mfderiv I I (Phi : M → N) x w)) :
    g = Diffeomorph.pullbackMetricCross
      (h.restrictOpen ⟨Phi '' (U : Set M), image_opens_isOpen Phi hU⟩)
      (PartialDiffeomorph.toOpensDiffeo Phi hU) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner]
  exact (hmet x v w).trans
    (congrArg₂ (fun v' w' => h.inner (Phi (x : M)) v' w')
      (PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x v)
      (PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x w)).symm

theorem metricScalarAt_eq_of_partialDiffeomorph_restriction
    (Phi : PartialDiffeomorph I I M N ∞) (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ Phi.source)
    (g : SmoothRiemannianMetric I U) (h : SmoothRiemannianMetric I N)
    (hmet : ∀ x : U, ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (Phi x) (mfderiv I I (Phi : M → N) x v)
        (mfderiv I I (Phi : M → N) x w)) (x : U) :
    metricScalarAt g x = metricScalarAt h (Phi x) := by
  rw [partialDiffeomorph_restriction_metric_eq_pullback Phi U hU g h hmet,
    Diffeomorph.pullbackMetricCross_eq_localPullMetric, metricScalarAt_localPull,
    ← localPullMetric_subtype_val h ⟨Phi '' (U : Set M), image_opens_isOpen Phi hU⟩,
    metricScalarAt_localPull]
  rfl

omit [I.Boundaryless] in
theorem curvatureOperatorLowerBoundAt_of_partialDiffeomorph_restriction
    (Phi : PartialDiffeomorph I I M N ∞) (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ Phi.source)
    (g : SmoothRiemannianMetric I U) (h : SmoothRiemannianMetric I N)
    (hmet : ∀ x : U, ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (Phi x) (mfderiv I I (Phi : M → N) x v)
        (mfderiv I I (Phi : M → N) x w)) (x : U) (K : ℝ)
    (hbound : curvatureOperatorLowerBoundAt h (Phi x)
      (metricAlgebraicCurvatureTensorAt h (Phi x)) K) :
    curvatureOperatorLowerBoundAt g x (metricAlgebraicCurvatureTensorAt g x) K := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by decide)
  have hrm (a b c d : TangentSpace I x) :
      metricRm04StandardAt g x a b c d =
        metricRm04StandardAt h (Phi x) (mfderiv I I Phi x a)
          (mfderiv I I Phi x b) (mfderiv I I Phi x c) (mfderiv I I Phi x d) := by
    rw [partialDiffeomorph_restriction_metric_eq_pullback Phi U hU g h hmet,
      metricRm04Standard_pullbackCross, metricRm04StandardAt_restrictOpen]
    simp only [PartialDiffeomorph.mfderiv_toOpensDiffeo]
    rw [mfderiv_subtype_val (I := I)
      (⟨Phi '' (U : Set M), image_opens_isOpen Phi hU⟩ : TopologicalSpace.Opens N)]
    rfl
  intro n a v w
  have hb := hbound n a (fun i => mfderiv I I Phi x (v i))
    (fun i => mfderiv I I Phi x (w i))
  change 0 ≤ (∑ i, ∑ j, a i * a j * metricRm04StandardAt g x (v i) (w i) (w j) (v j)) + _
  simp_rw [hrm]
  change 0 ≤ (∑ i, ∑ j, a i * a j * metricRm04StandardAt h (Phi x)
    (mfderiv I I Phi x (v i)) (mfderiv I I Phi x (w i))
    (mfderiv I I Phi x (w j)) (mfderiv I I Phi x (v j))) + _ at hb
  simpa only [algebraicCurvatureIdentityQuadraticEval, hmet] using hb

end DifferentialGeometry.CheegerGromovCompactness


open Manifold

namespace DifferentialGeometry.Geometry.Curvature

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

theorem metricRm04StandardAt_eq_of_partialDiffeomorph_restriction
    (Phi : PartialDiffeomorph I J M N ∞) (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ Phi.source)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (hmet : ∀ x : U, ∀ v w : TangentSpace I x,
      g.inner x.val v w = h.inner (Phi x.val) (mfderiv I J (Phi : M → N) x.val v)
        (mfderiv I J (Phi : M → N) x.val w))
    (x : U) (a b c d : TangentSpace I x) :
    metricRm04StandardAt g x.val a b c d =
      metricRm04StandardAt h (Phi x.val) (mfderiv I J Phi x.val a)
        (mfderiv I J Phi x.val b) (mfderiv I J Phi x.val c)
        (mfderiv I J Phi x.val d) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : CompleteSpace F := FiniteDimensional.complete ℝ F
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by decide)
  let V : TopologicalSpace.Opens N := ⟨Phi '' (U : Set M), image_opens_isOpen Phi hU⟩
  let Ψ := PartialDiffeomorph.toOpensDiffeo Phi hU
  have hmetric : g.restrictOpen U = Diffeomorph.pullbackMetricCross (h.restrictOpen V) Ψ := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner]
    exact (hmet y v w).trans
      (congrArg₂ (fun v' w' => h.inner (Phi y.val) v' w')
        (PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU y v)
        (PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU y w)).symm
  have hr := metricRm04StandardAt_restrictOpen g U x a b c d
  simp only [mfderiv_subtype_val_apply] at hr
  rw [← hr, hmetric, metricRm04Standard_pullbackCross,
    metricRm04StandardAt_restrictOpen]
  simp only [mfderiv_subtype_val_apply]
  change metricRm04StandardAt h (Phi x.val) (mfderiv I J Ψ x a)
    (mfderiv I J Ψ x b) (mfderiv I J Ψ x c) (mfderiv I J Ψ x d) = _
  rw [show mfderiv I J Ψ x a = mfderiv I J Phi x.val a from
      PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x a,
    show mfderiv I J Ψ x b = mfderiv I J Phi x.val b from
      PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x b,
    show mfderiv I J Ψ x c = mfderiv I J Phi x.val c from
      PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x c,
    show mfderiv I J Ψ x d = mfderiv I J Phi x.val d from
      PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x d]

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Naturality/Pullback/PartialDiffeomorph.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Construction/LocalExtension.lean ======
section


set_option autoImplicit false
noncomputable section
open TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem model_metric_nonempty :
    Nonempty (SmoothRiemannianMetric 𝓘(ℝ, E) E) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  obtain ⟨g⟩ := DifferentialGeometry.Geometry.nonempty_smoothRiemannianMetric
    (I := 𝓘(ℝ, F)) (M := F)
  exact ⟨Diffeomorph.pullbackMetricCross g (toEuclidean (E := E)).toDiffeomorph⟩

theorem exists_model_metric_extension (U : Opens E)
    (gU : SmoothRiemannianMetric 𝓘(ℝ, E) U) (x : U) :
    ∃ g : SmoothRiemannianMetric 𝓘(ℝ, E) E,
      ∃ V : Opens E, ∃ hVU : V ≤ U,
        (x : E) ∈ V ∧ ∀ y : V, ∀ v w : E,
          g.inner (y : E) v w = gU.inner (Opens.inclusion hVU y) v w := by
  obtain ⟨R⟩ := model_metric_nonempty (E := E)
  obtain ⟨g, V, hxV, hVU, heq, _⟩ :=
    DifferentialGeometry.exists_smooth_metric_agrees_on_neighborhood_of_is_closed
      R U gU (K := {(x : E)}) isClosed_singleton
      (Set.singleton_subset_iff.mpr x.2)
  refine ⟨g, V, hVU, hxV (Set.mem_singleton _), ?_⟩
  intro y v w
  exact heq y y.2 v w

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Construction/LocalExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Pullback/PartialDiffeomorph/LocalExtension.lean ======
section


set_option autoImplicit false
noncomputable section
open TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] [T2Space M]

theorem exists_model_metric_eq_pullback_on_nhds
    (g : SmoothRiemannianMetric J M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) J E M ∞) {x : E} (hx : x ∈ Φ.source) :
    ∃ gE : SmoothRiemannianMetric 𝓘(ℝ, E) E,
      ∃ V : Opens E, x ∈ V ∧ (V : Set E) ⊆ Φ.source ∧
        ∀ y ∈ V, ∀ v w : E, gE.inner y v w =
          g.inner (Φ y) (mfderiv 𝓘(ℝ, E) J Φ y v)
            (mfderiv 𝓘(ℝ, E) J Φ y w) := by
  let U : Opens E := ⟨Φ.source, Φ.open_source⟩
  let W : Opens M := ⟨Φ '' (U : Set E), image_opens_isOpen Φ (Set.Subset.refl _)⟩
  let Ψ : Diffeomorph 𝓘(ℝ, E) J U W ∞ :=
    DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ (Set.Subset.refl _)
  let gU := Diffeomorph.pullbackMetricCross (g.restrictOpen W) Ψ
  obtain ⟨gE, V, hVU, hxV, heq⟩ := exists_model_metric_extension U gU ⟨x, hx⟩
  refine ⟨gE, V, hxV, hVU, ?_⟩
  intro y hy v w
  erw [heq ⟨y, hy⟩ v w, Diffeomorph.pullbackMetricCross_inner,
    SmoothRiemannianMetric.restrictOpen_inner]
  have hd (a : E) : mfderiv 𝓘(ℝ, E) J Ψ (Opens.inclusion hVU ⟨y, hy⟩) a =
      mfderiv 𝓘(ℝ, E) J Φ y a :=
    DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo
      Φ (Set.Subset.refl _) (Opens.inclusion hVU ⟨y, hy⟩) a
  erw [hd, hd]
  rfl

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Pullback/PartialDiffeomorph/LocalExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ConeChart/Connection.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local instance angularOneNormedAddCommGroup : NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance angularOneNormedSpace : NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance angularTwoNormedAddCommGroup : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  inferInstance
local instance angularTwoNormedSpace : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance productOneNormedAddCommGroup : NormedAddCommGroup ((ℝ × V) →L[ℝ] ℝ) :=
  inferInstance
local instance productOneNormedSpace : NormedSpace ℝ ((ℝ × V) →L[ℝ] ℝ) := inferInstance
local instance productTwoNormedAddCommGroup :
    NormedAddCommGroup ((ℝ × V) →L[ℝ] (ℝ × V) →L[ℝ] ℝ) := inferInstance
local instance productTwoNormedSpace :
    NormedSpace ℝ ((ℝ × V) →L[ℝ] (ℝ × V) →L[ℝ] ℝ) := inferInstance

def coneAngularForm (B : V →L[ℝ] V →L[ℝ] ℝ) :
    (ℝ × V) →L[ℝ] (ℝ × V) →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.snd ℝ ℝ V)).comp
    (B.comp (ContinuousLinearMap.snd ℝ ℝ V))

@[simp] theorem coneAngularForm_apply (B : V →L[ℝ] V →L[ℝ] ℝ)
    (v w : ℝ × V) : coneAngularForm B v w = B v.2 w.2 := by
  rfl

def coneForm (h : V → V →L[ℝ] V →L[ℝ] ℝ) (z : ℝ × V) :
    (ℝ × V) →L[ℝ] (ℝ × V) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ V).smulRight (ContinuousLinearMap.fst ℝ ℝ V) +
    z.1 ^ 2 • coneAngularForm (h z.2)

@[simp] theorem coneForm_apply (h : V → V →L[ℝ] V →L[ℝ] ℝ)
    (z v w : ℝ × V) :
    coneForm h z v w = v.1 * w.1 + z.1 ^ 2 * h z.2 v.2 w.2 := by
  rfl

theorem coneForm_differentiableAt
    {h : V → V →L[ℝ] V →L[ℝ] ℝ} {z : ℝ × V}
    (hh : DifferentiableAt ℝ h z.2) : DifferentiableAt ℝ (coneForm h) z := by
  have ha : DifferentiableAt ℝ (fun y : ℝ × V => coneAngularForm (h y.2)) z :=
    (differentiableAt_const _).clm_comp
      ((hh.comp z differentiableAt_snd).clm_comp (differentiableAt_const _))
  exact (differentiableAt_const _).add ((differentiableAt_fst.pow 2).smul ha)

theorem fderiv_coneForm_apply
    {h : V → V →L[ℝ] V →L[ℝ] ℝ} {z : ℝ × V}
    (hh : DifferentiableAt ℝ h z.2) (v w u : ℝ × V) :
    fderiv ℝ (coneForm h) z v w u =
      2 * z.1 * v.1 * h z.2 w.2 u.2 +
        z.1 ^ 2 * fderiv ℝ h z.2 v.2 w.2 u.2 := by
  have hw : HasFDerivAt (fun _ : ℝ × V => w) 0 z :=
    hasFDerivAt_const (𝕜 := ℝ) w z
  have hu : HasFDerivAt (fun _ : ℝ × V => u) 0 z :=
    hasFDerivAt_const (𝕜 := ℝ) u z
  have heval := ((coneForm_differentiableAt hh).hasFDerivAt.clm_apply hw).clm_apply hu
  have heq : fderiv ℝ (fun y : ℝ × V => coneForm h y w u) z v =
      fderiv ℝ (coneForm h) z v w u := by
    simpa using DFunLike.congr_fun heval.fderiv v
  have hc : HasFDerivAt (fun y : ℝ × V => h y.2)
      ((fderiv ℝ h z.2).comp (ContinuousLinearMap.snd ℝ ℝ V)) z :=
    hh.hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have hfirst := hc.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w.2 z)
  have hangular := hfirst.clm_apply (hasFDerivAt_const (𝕜 := ℝ) u.2 z)
  have hformula := (hasFDerivAt_const (𝕜 := ℝ) (w.1 * u.1) z).add
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).pow 2).mul hangular)
  simp only [coneForm_apply] at heq
  erw [hformula.fderiv] at heq
  simpa [mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm, add_comm] using heq.symm

theorem koszulCov_coneForm_radial
    {h : V → V →L[ℝ] V →L[ℝ] ℝ} {z : ℝ × V}
    (hh : DifferentiableAt ℝ h z.2) (v u : ℝ × V) :
    MetricKoszul.koszulCov (fderiv ℝ (coneForm h) z) v (1, 0) u =
      z.1 * h z.2 v.2 u.2 := by
  rw [MetricKoszul.koszul_cov_apply]
  simp only [fderiv_coneForm_apply hh, map_zero,
    zero_apply, mul_zero, zero_add, add_zero, mul_one, sub_zero]
  ring

theorem koszulCov_coneForm_radial_eq
    {h : V → V →L[ℝ] V →L[ℝ] ℝ} {z : ℝ × V}
    (hh : DifferentiableAt ℝ h z.2) (hr : z.1 ≠ 0) (v : ℝ × V) :
    MetricKoszul.koszulCov (fderiv ℝ (coneForm h) z) v (1, 0) =
      coneForm h z (0, z.1⁻¹ • v.2) := by
  apply ContinuousLinearMap.ext
  intro u
  rw [koszulCov_coneForm_radial hh, coneForm_apply]
  simp only [zero_mul, zero_add, map_smul, smul_apply, smul_eq_mul]
  field_simp [hr]

variable [FiniteDimensional ℝ V]

theorem leviCivita_radial_of_coneForm
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ × V) (ℝ × V))
    {h : V → V →L[ℝ] V →L[ℝ] ℝ} {z : ℝ × V}
    (hmetric : (fun y => tangentBilinearFormToModel y (g.inner y)) =ᶠ[𝓝 z]
      coneForm h)
    (hh : DifferentiableAt ℝ h z.2) (hr : z.1 ≠ 0) (v : ℝ × V) :
    tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ × V)) z
      ((leviCivitaConnectionOfMetric (I := 𝓘(ℝ, ℝ × V)) g
        (constantModelVectorField (1, 0)) z)
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ × V)) z).symm v)) =
      (0, z.1⁻¹ • v.2) := by
  let e := tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ × V)) z
  let a := (leviCivitaConnectionOfMetric (I := 𝓘(ℝ, ℝ × V)) g
    (constantModelVectorField (1, 0)) z) (e.symm v)
  have hflat := const_flat_eq_nhds g (coneForm h) hmetric
    (coneForm_differentiableAt hh) v (1, 0)
  rw [koszulCov_coneForm_radial_eq hh hr] at hflat
  have hmetric0 := hmetric.self_of_nhds
  have ha : a = e.symm (0, z.1⁻¹ • v.2) := by
    apply tangentFlatLinear_injective (I := 𝓘(ℝ, ℝ × V)) g z
    ext w
    have hpair := DFunLike.congr_fun hflat (e w)
    rw [← hmetric0, tangentBilinearFormToModel_apply,
      tangentBilinearFormToModel_apply] at hpair
    simpa only [e, a, ContinuousLinearEquiv.symm_apply_apply,
      tangentFlatLinear_apply] using hpair
  change e a = _
  rw [ha, e.apply_symm_apply]

def coneEulerField (z : ℝ × V) : TangentSpace 𝓘(ℝ, ℝ × V) z :=
  z.1 • constantModelVectorField (1, 0) z

omit [FiniteDimensional ℝ V] in
theorem coneEulerField_contMDiff :
    ContMDiff 𝓘(ℝ, ℝ × V) (𝓘(ℝ, ℝ × V).tangent) ∞
      (T% (coneEulerField (V := V))) := by
  apply contMDiff_vectorSpace_iff_contDiff.mpr
  exact contDiff_fst.smul contDiff_const

theorem leviCivita_coneEuler_of_coneForm
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ × V) (ℝ × V))
    {h : V → V →L[ℝ] V →L[ℝ] ℝ} {z : ℝ × V}
    (hmetric : (fun y => tangentBilinearFormToModel y (g.inner y)) =ᶠ[𝓝 z]
      coneForm h)
    (hh : DifferentiableAt ℝ h z.2) (hr : z.1 ≠ 0)
    (v : TangentSpace 𝓘(ℝ, ℝ × V) z) :
    (leviCivitaConnectionOfMetric (I := 𝓘(ℝ, ℝ × V)) g
      (coneEulerField (V := V)) z) v = v := by
  let e := tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ × V)) z
  let vModel : ℝ × V := e v
  have hrad : ContMDiff 𝓘(ℝ, ℝ × V) (𝓘(ℝ, ℝ × V).tangent) ∞
      (T% (constantModelVectorField (𝕜 := ℝ) ((1 : ℝ), (0 : V)))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hleib :=
    (leviCivitaConnectionOfMetric (I := 𝓘(ℝ, ℝ × V)) g).isCovariantDerivativeOnUniv.leibniz
      (x := z) (g := fun y : ℝ × V => y.1)
      (hrad.contMDiffAt.mdifferentiableAt (by simp))
      (differentiableAt_fst.mdifferentiableAt)
  have hradial : (leviCivitaConnectionOfMetric (I := 𝓘(ℝ, ℝ × V)) g
      (constantModelVectorField (1, 0)) z) v = e.symm (0, z.1⁻¹ • vModel.2) := by
    apply e.injective
    simpa only [vModel, e, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply] using
      leviCivita_radial_of_coneForm g hmetric hh hr vModel
  have hdf : mvfderiv (I := 𝓘(ℝ, ℝ × V)) (fun y : ℝ × V => y.1) z v = vModel.1 := by
    rw [mvfderiv_model_apply_eq_fderiv, (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fderiv]
    rfl
  have hEuler : coneEulerField (V := V) =
      (fun y : ℝ × V => y.1) • constantModelVectorField ((1 : ℝ), (0 : V)) := rfl
  rw [hEuler, hleib]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, hdf]
  rw [hradial]
  apply e.injective
  simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  change z.1 • (0, z.1⁻¹ • vModel.2) + vModel.1 • (1, (0 : V)) = vModel
  ext <;> simp [smul_smul, hr]

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ConeChart/Connection.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ConeChart/Curvature.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Multilinear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem metricRm04_coneEuler_eq_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ × V) (ℝ × V))
    {h : V → V →L[ℝ] V →L[ℝ] ℝ} {z : ℝ × V}
    (hmetric : (fun y => tangentBilinearFormToModel y (g.inner y)) =ᶠ[𝓝 z]
      coneForm h)
    (hh : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ h y.2) (hr : z.1 ≠ 0)
    (u v w : TangentSpace 𝓘(ℝ, ℝ × V) z) :
    metricRm04At g z (vec4 u v (coneEulerField z) w) = 0 := by
  let R : ContMDiffSection 𝓘(ℝ, ℝ × V) (ℝ × V) ∞
      (TangentSpace 𝓘(ℝ, ℝ × V) : (ℝ × V) → Type _) :=
    ⟨coneEulerField, coneEulerField_contMDiff⟩
  apply metricRm04_concurrent_eq_zero g R _ u v w
  have hrnear : ∀ᶠ y : ℝ × V in 𝓝 z, y.1 ≠ 0 :=
    continuous_fst.continuousAt.eventually_ne hr
  filter_upwards [eventually_eventually_nhds.mpr hmetric, hh, hrnear] with y hgy hhy hry
  intro a
  exact leviCivita_coneEuler_of_coneForm g hgy hhy hry a

theorem metricRm04_coneRadial_eq_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ × V) (ℝ × V))
    {h : V → V →L[ℝ] V →L[ℝ] ℝ} {z : ℝ × V}
    (hmetric : (fun y => tangentBilinearFormToModel y (g.inner y)) =ᶠ[𝓝 z]
      coneForm h)
    (hh : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ h y.2) (hr : z.1 ≠ 0)
    (u v w : TangentSpace 𝓘(ℝ, ℝ × V) z) :
    metricRm04At g z (vec4 u v (constantModelVectorField (1, 0) z) w) = 0 := by
  have hz := metricRm04_coneEuler_eq_zero g hmetric hh hr u v w
  have hmul : metricRm04At g z (vec4 u v (coneEulerField z) w) =
      z.1 * metricRm04At g z (vec4 u v (constantModelVectorField (1, 0) z) w) := by
    have hupdate (a : TangentSpace 𝓘(ℝ, ℝ × V) z) :
        Function.update (vec4 u v (constantModelVectorField (1, 0) z) w) (2 : Fin 4) a =
          vec4 u v a w := by
      funext i
      fin_cases i <;> rfl
    have h := (metricRm04At g z).map_update_smul
      (vec4 u v (constantModelVectorField (1, 0) z) w) (2 : Fin 4) z.1
        (constantModelVectorField (1, 0) z)
    rw [hupdate, hupdate] at h
    exact h
  rw [hmul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hr

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ConeChart/Curvature.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ConeChart/Coordinates.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.ConeChart

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle

section AuxiliaryCharts

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

def partialRadialChart (e : PartialDiffeomorph 𝓘(ℝ, V) J V N ∞) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × V) (𝓘(ℝ, ℝ).prod J) (ℝ × V) (ℝ × N) ∞ where
  toPartialEquiv := (PartialEquiv.refl ℝ).prod e.toPartialEquiv
  open_source := isOpen_univ.prod e.open_source
  open_target := isOpen_univ.prod e.open_target
  contMDiffOn_toFun := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (contMDiff_id : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ id).contMDiffOn.prodMap
      e.contMDiffOn
  contMDiffOn_invFun := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (contMDiff_id : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ id).contMDiffOn.prodMap
      e.symm.contMDiffOn

@[simp] theorem partialRadialChart_apply
    (e : PartialDiffeomorph 𝓘(ℝ, V) J V N ∞) (z : ℝ × V) :
    partialRadialChart e z = (z.1, e z.2) := rfl

theorem partialRadialChart_mfderiv
    (e : PartialDiffeomorph 𝓘(ℝ, V) J V N ∞) {z : ℝ × V}
    (hz : z ∈ (partialRadialChart e).source) (v : ℝ × V) :
    mfderiv 𝓘(ℝ, ℝ × V) (𝓘(ℝ, ℝ).prod J) (partialRadialChart e) z v =
      (v.1, mfderiv 𝓘(ℝ, V) J e z.2 v.2) := by
  have he := e.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0) hz.2
  change mfderiv 𝓘(ℝ, ℝ × V) (𝓘(ℝ, ℝ).prod J) (Prod.map id e) z v = _
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  rw [mfderiv_prodMap mdifferentiableAt_id he, mfderiv_id]
  rfl

variable {n : ℕ} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [IsManifold (𝓡 n) ∞ S]

def angularModelChart (s : S) :
    PartialDiffeomorph (𝓡 n) (𝓡 n) S (EuclideanSpace ℝ (Fin n)) ∞ where
  toPartialEquiv := (chartAt (EuclideanSpace ℝ (Fin n)) s).toPartialEquiv
  open_source := (chartAt (EuclideanSpace ℝ (Fin n)) s).open_source
  open_target := (chartAt (EuclideanSpace ℝ (Fin n)) s).open_target
  contMDiffOn_toFun := contMDiffOn_chart
  contMDiffOn_invFun := contMDiffOn_chart_symm

end AuxiliaryCharts

universe u uE uH v

variable {n : ℕ} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {U : Set M}

attribute [local instance] topology charted smooth t2 sigmaCompact

def coordinates (C : ConeChart.{u, uE, uH, v} n g U) (s : C.surface) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) I
      (ℝ × EuclideanSpace ℝ (Fin n)) M ∞ :=
  (partialRadialChart (angularModelChart s).symm).trans C.map

theorem coordinates_mem_source (C : ConeChart.{u, uE, uH, v} n g U)
    {z : ℝ × C.surface} (hz : z ∈ C.map.source) :
    (z.1, chartAt (EuclideanSpace ℝ (Fin n)) z.2 z.2) ∈
      (coordinates C z.2).source := by
  have hs := mem_chart_source (EuclideanSpace ℝ (Fin n)) z.2
  refine ⟨⟨Set.mem_univ _, (chartAt (EuclideanSpace ℝ (Fin n)) z.2).map_source hs⟩, ?_⟩
  change (z.1, (chartAt (EuclideanSpace ℝ (Fin n)) z.2).symm
    (chartAt (EuclideanSpace ℝ (Fin n)) z.2 z.2)) ∈ C.map.source
  rwa [(chartAt (EuclideanSpace ℝ (Fin n)) z.2).left_inv hs]

theorem coordinates_apply_center (C : ConeChart.{u, uE, uH, v} n g U) (z : ℝ × C.surface) :
    coordinates C z.2 (z.1, chartAt (EuclideanSpace ℝ (Fin n)) z.2 z.2) = C.map z := by
  change C.map (z.1, (chartAt (EuclideanSpace ℝ (Fin n)) z.2).symm
    (chartAt (EuclideanSpace ℝ (Fin n)) z.2 z.2)) = C.map z
  rw [(chartAt (EuclideanSpace ℝ (Fin n)) z.2).left_inv
    (mem_chart_source (EuclideanSpace ℝ (Fin n)) z.2)]

theorem coordinates_mfderiv_radial (C : ConeChart.{u, uE, uH, v} n g U) (s : C.surface)
    {y : ℝ × EuclideanSpace ℝ (Fin n)} (hy : y ∈ (coordinates C s).source) :
    mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) I (coordinates C s) y (1, 0) =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I C.map
        (y.1, (angularModelChart s).symm y.2) (1, 0) := by
  let e := partialRadialChart (angularModelChart (n := n) s).symm
  have he := e.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0) hy.1
  have hC : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 n)) I C.map (e y) :=
    C.map.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0) hy.2
  change mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) I (C.map ∘ e) y (1, 0) = _
  erw [mfderiv_comp y hC he, ContinuousLinearMap.comp_apply,
    partialRadialChart_mfderiv (angularModelChart s).symm hy.1]
  have hzero : mfderiv (𝓡 n) (𝓡 n) (angularModelChart s).symm y.2
      (0 : EuclideanSpace ℝ (Fin n)) = 0 := map_zero _
  erw [hzero]
  rfl

theorem coordinates_metric (C : ConeChart.{u, uE, uH, v} n g U) (s : C.surface)
    {y : ℝ × EuclideanSpace ℝ (Fin n)} (hy : y ∈ (coordinates C s).source)
    (v w : ℝ × EuclideanSpace ℝ (Fin n)) :
    g.inner (coordinates C s y)
      (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) I (coordinates C s) y v)
      (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) I (coordinates C s) y w) =
        v.1 * w.1 + y.1 ^ 2 *
          C.metric.inner ((angularModelChart s).symm y.2)
            (mfderiv (𝓡 n) (𝓡 n) (angularModelChart s).symm y.2 v.2)
            (mfderiv (𝓡 n) (𝓡 n) (angularModelChart s).symm y.2 w.2) := by
  let e := partialRadialChart (angularModelChart (n := n) s).symm
  have he := e.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0) hy.1
  have hC : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 n)) I C.map (e y) :=
    C.map.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0) hy.2
  have hd (a : ℝ × EuclideanSpace ℝ (Fin n)) :
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) I (coordinates C s) y a =
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I C.map (e y)
          (a.1, mfderiv (𝓡 n) (𝓡 n) (angularModelChart s).symm y.2 a.2) := by
    change mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) I (C.map ∘ e) y a = _
    erw [mfderiv_comp y hC he, ContinuousLinearMap.comp_apply,
      partialRadialChart_mfderiv (angularModelChart s).symm hy.1]
    rfl
  rw [hd, hd]
  exact C.radial_metric (e y) hy.2 _ _

variable [FiniteDimensional ℝ E] [T2Space M]

theorem radial_curvature_zero (C : ConeChart.{u, uE, uH, v} n g U)
    {z : ℝ × C.surface} (hz : z ∈ C.map.source)
    (u v w : TangentSpace I (C.map z)) :
    metricRm04StandardAt g (C.map z) u v
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I C.map z (1, 0)) w = 0 := by
  let A := EuclideanSpace ℝ (Fin n)
  let P := ℝ × A
  let y0 : P := (z.1, chartAt A z.2 z.2)
  let Φ := coordinates C z.2
  have hy0 : y0 ∈ Φ.source := coordinates_mem_source C hz
  have ha0 : y0.2 ∈ (angularModelChart z.2).symm.source := hy0.1.2
  obtain ⟨ga, Va, hva, _hva, hga⟩ := exists_model_metric_eq_pullback_on_nhds
    C.metric (angularModelChart z.2).symm ha0
  obtain ⟨gp, Vp, hvp, hVp, hgp⟩ := exists_model_metric_eq_pullback_on_nhds g Φ hy0
  let h : A → A →L[ℝ] A →L[ℝ] ℝ :=
    fun a => (show A →L[ℝ] A →L[ℝ] ℝ from by exact ga.inner a)
  have hnear : (fun y => tangentBilinearFormToModel y (gp.inner y)) =ᶠ[𝓝 y0]
      coneForm h := by
    filter_upwards [Vp.isOpen.mem_nhds hvp,
      continuous_snd.continuousAt.preimage_mem_nhds (Va.isOpen.mem_nhds hva)] with y hyp hya
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change gp.inner y a b = a.1 * b.1 + y.1 ^ 2 * ga.inner y.2 a.2 b.2
    rw [hgp y hyp a b, coordinates_metric C z.2 (hVp hyp), hga y.2 hya a.2 b.2]
  have hh : ∀ᶠ y : P in 𝓝 y0, DifferentiableAt ℝ h y.2 :=
    Filter.Eventually.of_forall fun _ => (contDiff_metric_inner ga).differentiable
      (by simp) _
  have hr : y0.1 ≠ 0 := ne_of_gt (C.positive_radius z hz)
  let eD := (Φ.isLocalDiffeomorphAt 𝓘(ℝ, P) I ∞ hy0).mfderivToContinuousLinearEquiv
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hd (a : TangentSpace I (C.map z)) :
      mfderiv 𝓘(ℝ, P) I Φ y0 (eD.symm a) = a := by
    rw [← (Φ.isLocalDiffeomorphAt 𝓘(ℝ, P) I ∞ hy0).mfderivToContinuousLinearEquiv_coe
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)]
    exact eD.apply_symm_apply a
  have hzero := metricRm04_coneRadial_eq_zero gp hnear hh hr
    (eD.symm u) (eD.symm v) (eD.symm w)
  have htrans := metricRm04StandardAt_eq_of_partialDiffeomorph_restriction Φ Vp hVp gp g
    (fun x v w => hgp x x.2 v w) ⟨y0, hvp⟩ (eD.symm u) (eD.symm v) (1, 0) (eD.symm w)
  have hzero' : metricRm04StandardAt gp y0 (eD.symm u) (eD.symm v) (1, 0) (eD.symm w) = 0 :=
    hzero
  rw [htrans] at hzero'
  rw [hd, hd, hd, coordinates_mfderiv_radial C z.2 hy0] at hzero'
  have hangular : (y0.1, (angularModelChart z.2).symm y0.2) = z := by
    change (z.1, (chartAt A z.2).symm (chartAt A z.2 z.2)) = z
    rw [(chartAt A z.2).left_inv (mem_chart_source A z.2)]
  change metricRm04StandardAt g (C.map (y0.1, (angularModelChart z.2).symm y0.2)) u v
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I C.map
      (y0.1, (angularModelChart z.2).symm y0.2) (1, 0)) w = 0 at hzero'
  rw [hangular] at hzero'
  exact hzero'

theorem exists_concurrent_field (C : ConeChart.{u, uE, uH, v} n g U) {p : M} (hp : p ∈ U) :
    ∃ W : Opens M, p ∈ W ∧ (W : Set M) ⊆ U ∧
      ∃ Z : ContMDiffSection I E ∞ (TangentSpace I : W → Type _),
        ∀ y : W, ∀ v : TangentSpace I y,
          metricCov (g.restrictOpen W) Z y v = v := by
  have ht : p ∈ C.map.target := C.target_eq.symm ▸ hp
  let z := C.map.symm p
  have hz : z ∈ C.map.source := C.map.map_target' ht
  have hzp : C.map z = p := C.map.right_inv' ht
  let A := EuclideanSpace ℝ (Fin n)
  let P := ℝ × A
  let y0 : P := (z.1, chartAt A z.2 z.2)
  let Φ := coordinates C z.2
  have hy0 : y0 ∈ Φ.source := coordinates_mem_source C hz
  obtain ⟨ga, Va, hva, _hVa, hga⟩ := exists_model_metric_eq_pullback_on_nhds
    C.metric (angularModelChart z.2).symm hy0.1.2
  obtain ⟨gp, Vp, hvp, hVp, hgp⟩ := exists_model_metric_eq_pullback_on_nhds g Φ hy0
  let h : A → A →L[ℝ] A →L[ℝ] ℝ :=
    fun a => (show A →L[ℝ] A →L[ℝ] ℝ from by exact ga.inner a)
  have hnear : (fun y => tangentBilinearFormToModel y (gp.inner y)) =ᶠ[𝓝 y0]
      coneForm h := by
    filter_upwards [Vp.isOpen.mem_nhds hvp,
      continuous_snd.continuousAt.preimage_mem_nhds (Va.isOpen.mem_nhds hva)] with y hyp hya
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change gp.inner y a b = a.1 * b.1 + y.1 ^ 2 * ga.inner y.2 a.2 b.2
    rw [hgp y hyp a b, coordinates_metric C z.2 (hVp hyp), hga y.2 hya a.2 b.2]
  let ZE : ContMDiffSection 𝓘(ℝ, P) P ∞ (TangentSpace 𝓘(ℝ, P) : P → Type _) :=
    ⟨coneEulerField, coneEulerField_contMDiff⟩
  have hr : y0.1 ≠ 0 := ne_of_gt (C.positive_radius z hz)
  have hrnear : ∀ᶠ y : P in 𝓝 y0, y.1 ≠ 0 :=
    continuous_fst.continuousAt.eventually_ne hr
  have hconcurrent : ∀ᶠ y in 𝓝 y0, ∀ v : P, metricCov gp ZE y v = v := by
    filter_upwards [eventually_eventually_nhds.mpr hnear, hrnear] with y hy hry
    intro v
    exact leviCivita_coneEuler_of_coneForm gp hy
      ((contDiff_metric_inner ga).differentiable (by simp) y.2) hry v
  obtain ⟨K, hKsub, hKopen, hy0K⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (Vp.isOpen.mem_nhds hvp) hconcurrent)
  let V : Opens P := ⟨K, hKopen⟩
  have hV : (V : Set P) ⊆ Φ.source := fun y hy => hVp (hKsub hy).1
  obtain ⟨W, hW, Z, hZ⟩ := exists_concurrent_field_of_partialDiffeomorph g Φ gp V hV
    (fun y hy => hgp y (hKsub hy).1) ZE (fun y hy => (hKsub hy).2)
  refine ⟨W, ?_, ?_, Z, hZ⟩
  · change p ∈ (W : Set M)
    rw [hW]
    exact ⟨y0, hy0K, (coordinates_apply_center C z).trans hzp⟩
  · intro y hy
    rw [hW] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    rw [← C.target_eq]
    exact C.map.map_source' (hV ha).2

end DifferentialGeometry.Geometry.Riemannian.ConeChart
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ConeChart/Coordinates.lean ======
