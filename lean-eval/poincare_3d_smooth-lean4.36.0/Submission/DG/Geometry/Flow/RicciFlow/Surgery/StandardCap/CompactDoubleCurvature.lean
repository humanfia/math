-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/DerivativeIsometry.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/CompactDoubleCurvature.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.LocalIsometry
import Submission.DG.Geometry.Metric.Tensor.IsometryNorm
import Submission.DG.Topology.Manifold.InverseFunction.ContDiffOn
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.CompactDouble
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.DerivativeBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/DerivativeIsometry.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Tensor DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian
variable {E H M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

theorem normSq_iterCov_metricRm04_of_pullback_on_opens
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : U ≃ₘ⟮I, I⟯ V)
    (hmetric : ∀ (y : U) (v w : TangentSpace I y),
      g.inner (y : M) v w = h.inner (Φ y : N)
        (mfderiv I I Φ y v) (mfderiv I I Φ y w)) (k : ℕ) (x : U) :
    normSq0S g (x : M) (4 + k) (iterCov g 4 (metricRm04 g) k (x : M)) =
      normSq0S h (Φ x : N) (4 + k) (iterCov h 4 (metricRm04 h) k (Φ x : N)) := by
  have hcurv (y : U) (v : Fin 4 → TangentSpace I y) :
      metricRm04 g (y : M) v = metricRm04 h (Φ y : N)
        (fun i => mfderiv I I Φ y (v i)) := by
    have hh := metricRm04StdAt_of_pullback_on_opens g h U V Φ hmetric y
      (v 0) (v 1) (v 2) (v 3)
    have hv : vec4 (I := I) (x := (y : M)) (v 0) (v 1) (v 2) (v 3) = v := by
      funext i
      fin_cases i <;> rfl
    have hdv : vec4 (I := I) (x := (Φ y : N))
        (mfderiv I I Φ y (v 0)) (mfderiv I I Φ y (v 1))
        (mfderiv I I Φ y (v 2)) (mfderiv I I Φ y (v 3)) =
        (fun i => mfderiv I I Φ y (v i)) := by
      funext i
      fin_cases i <;> rfl
    change metricRm04At g (y : M) (vec4 (v 0) (v 1) (v 2) (v 3)) =
      metricRm04At h (Φ y : N) (vec4 (mfderiv I I Φ y (v 0))
        (mfderiv I I Φ y (v 1)) (mfderiv I I Φ y (v 2)) (mfderiv I I Φ y (v 3))) at hh
    simpa only [metricRm04_apply, hv, hdv] using hh
  exact normSq0S_iterCov_of_metric_isometry_on_opens g h U V Φ hmetric
    (metricRm04 g) (metricRm04 h) hcurv k x

variable [I.Boundaryless]

theorem normSq_iterCov_metricRm04_of_metric_isometry_on_open
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (U : TopologicalSpace.Opens M) (f : M → N) (hf : ContMDiffOn I I ∞ f U)
    (hmetric : ∀ (y : M), y ∈ U → ∀ v w : TangentSpace I y,
      g.inner y v w = h.inner (f y) (mfderiv I I f y v) (mfderiv I I f y w))
    (k : ℕ) (x : U) :
    normSq0S g (x : M) (4 + k) (iterCov g 4 (metricRm04 g) k (x : M)) =
      normSq0S h (f x) (4 + k) (iterCov h 4 (metricRm04 h) k (f x)) := by
  have himm : Function.Injective (mfderiv I I f x.val) := by
    intro v w he
    by_contra hvw
    have hp := g.pos (x : M) (v - w) (sub_ne_zero.mpr hvw)
    have hz : mfderiv I I f x.val (v - w) = 0 := by rw [map_sub, he, sub_self]
    rw [hmetric x x.property, hz, map_zero] at hp
    exact (lt_irrefl 0) hp
  let L : E →L[ℝ] E := mfderiv I I f x.val
  let A : E ≃L[ℝ] E := (L.toLinearMap.linearEquivOfInjective himm rfl).toContinuousLinearEquiv
  have hloc := isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv f hf U.isOpen
    x.val x.property A ((hf.contMDiffAt (U.isOpen.mem_nhds x.property)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  obtain ⟨Φ, hxΦ, hΦ⟩ := hloc
  let W : TopologicalSpace.Opens M := ⟨U ∩ Φ.source, U.isOpen.inter Φ.open_source⟩
  have hW : (W : Set M) ⊆ Φ.source := fun _ hy => hy.2
  let V : TopologicalSpace.Opens N := ⟨Φ '' (W : Set M), image_opens_isOpen Φ hW⟩
  let D : W ≃ₘ⟮I, I⟯ V := Φ.toOpensDiffeo hW
  have hpoint (y : W) : (D y : N) = f y := (hΦ y.property.2).symm
  have hd (y : W) (v : TangentSpace I y) : mfderiv I I D y v = mfderiv I I f y.val v := by
    have he : (Φ : M → N) =ᶠ[𝓝 y.val] f :=
      Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds y.property.2) (fun z hz => (hΦ hz).symm)
    exact (PartialDiffeomorph.mfderiv_toOpensDiffeo Φ hW y v).trans
      (congrArg (fun B => B v) (he.mfderiv_eq (I := I) (I' := I)))
  have hmD (y : W) (v w : TangentSpace I y) :
      g.inner (y : M) v w = h.inner (D y : N) (mfderiv I I D y v) (mfderiv I I D y w) := by
    rw [hpoint, hd, hd]
    exact hmetric y y.property.1 v w
  have hh := normSq_iterCov_metricRm04_of_pullback_on_opens g h W V D hmD k
    ⟨x.val, x.property, hxΦ⟩
  erw [hpoint] at hh
  exact hh
end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DerivativeIsometry.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/CompactDoubleCurvature.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := Metric.sphere (0 : E4) 1
private local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

theorem normSq_iterCov_compactDoubleMetric_capMap (north : S3) (R : ℝ)
    (hR : max transitionEnd 2 + 2 ≤ R) (k : ℕ) (x : E3) (hx : x ∈ Metric.ball 0 (R + 1)) :
    normSq0S (compactDoubleMetric north R hR) (compactDoubleCapMap north R x) (4 + k)
      (iterCov (compactDoubleMetric north R hR) 4 (metricRm04 (compactDoubleMetric north R hR))
        k (compactDoubleCapMap north R x)) =
      normSq0S metric x (4 + k) (iterCov metric 4 (metricRm04 metric) k x) := by
  let U : TopologicalSpace.Opens E3 := ⟨Metric.ball 0 (R + 1), Metric.isOpen_ball⟩
  exact (normSq_iterCov_metricRm04_of_metric_isometry_on_open metric
    (compactDoubleMetric north R hR) U (compactDoubleCapMap north R)
    (contMDiff_compactDoubleCapMap north R).contMDiffOn
    (fun y hy v w => (compactDoubleMetric_cap_pullback north R hR y hy v w).symm) k ⟨x, hx⟩).symm

theorem normSq_iterCov_compactDoubleMetric_antipodal_capMap (north : S3) (R : ℝ)
    (hR : max transitionEnd 2 + 2 ≤ R) (k : ℕ) (x : E3) (hx : x ∈ Metric.ball 0 (R + 1)) :
    let p := sphereAntipodalDiffeomorph (n := 3) (compactDoubleCapMap north R x)
    normSq0S (compactDoubleMetric north R hR) p (4 + k)
      (iterCov (compactDoubleMetric north R hR) 4 (metricRm04 (compactDoubleMetric north R hR)) k p) =
      normSq0S metric x (4 + k) (iterCov metric 4 (metricRm04 metric) k x) := by
  let U : TopologicalSpace.Opens E3 := ⟨Metric.ball 0 (R + 1), Metric.isOpen_ball⟩
  let F := (sphereAntipodalDiffeomorph (n := 3) : S3 → S3) ∘ compactDoubleCapMap north R
  have hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F :=
    (sphereAntipodalDiffeomorph (n := 3)).contMDiff.comp (contMDiff_compactDoubleCapMap north R)
  exact (normSq_iterCov_metricRm04_of_metric_isometry_on_open metric
    (compactDoubleMetric north R hR) U F hF.contMDiffOn
    (fun y hy v w => (compactDoubleMetric_antipodal_cap_pullback north R hR y hy v w).symm)
    k ⟨x, hx⟩).symm

theorem exists_pos_bounds_iterCov_compactDoubleMetric :
    ∃ A : ℕ → ℝ, (∀ k, 0 < A k) ∧
      ∀ (north : S3) (R : ℝ) (hR : max transitionEnd 2 + 2 ≤ R) (k : ℕ) (p : S3),
        Real.sqrt (normSq0S (compactDoubleMetric north R hR) p (4 + k)
          (iterCov (compactDoubleMetric north R hR) 4
            (metricRm04 (compactDoubleMetric north R hR)) k p)) ≤ A k := by
  choose A hA hbound using exists_pos_bound_iterCov_metricRm04
  refine ⟨A, hA, ?_⟩
  intro north R hR k p
  obtain ⟨x, hx, he | he⟩ := compactDoubleCapMap_cover north R
    (by linarith [le_max_right transitionEnd 2]) p
  · have hh := congrArg Real.sqrt (normSq_iterCov_compactDoubleMetric_capMap north R hR k x hx)
    rw [he] at hh
    exact hh.le.trans (hbound k x)
  · have hh := congrArg Real.sqrt (normSq_iterCov_compactDoubleMetric_antipodal_capMap north R hR k x hx)
    rw [he] at hh
    exact hh.le.trans (hbound k x)
end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/CompactDoubleCurvature.lean ======
