-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Exponential/NormalBall/Identity.lean, DifferentialGeometry/Geometry/Exponential/NormalBall/MetricBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Exponential.NormalBall.Chart

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Exponential/NormalBall/Identity.lean ======
section


noncomputable section
open Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

def identity {r : ℝ} (hr : 0 < r) : NormalBallChart (I := 𝓘(ℝ, E)) (0 : E) where
  radius := r
  radius_pos := hr
  hom :=
    { toPartialEquiv := PartialEquiv.refl E
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := contMDiffOn_id
      contMDiffOn_invFun := contMDiffOn_id }
  ball_subset := subset_univ _
  map_zero := rfl
  smooth_to := contMDiffOn_id
  smooth_inv := contMDiffOn_id

@[simp] theorem identity_radius {r : ℝ} (hr : 0 < r) :
    (identity (E := E) hr).radius = r := rfl

@[simp] theorem identity_apply {r : ℝ} (hr : 0 < r) (z : E) :
    (identity (E := E) hr).hom z = z := rfl

@[simp] theorem identity_inv {r : ℝ} (hr : 0 < r) (z : E) :
    (identity (E := E) hr).inv z = z := rfl

@[simp] theorem metric_identity (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    {r : ℝ} (hr : 0 < r) :
    (identity (E := E) hr).metric g = fun z => g.inner z := by
  funext z
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [metric_apply]
  change g.inner z (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id z v)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id z w) = g.inner z v w
  rw [mfderiv_id]
  rfl


end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/NormalBall/Identity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/NormalBall/MetricBounds.lean ======
section


noncomputable section
open Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_metricBounds_of_metricEquivOn
    (g : SmoothRiemannianMetric I M) {p : M} (c : NormalBallChart (I := I) p)
    {r r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hr : r ≤ c.radius)
    (hell : c.MetricEquivOn g (Metric.ball (0 : E) r)) :
    ∃ b : c.MetricBounds g, b.radius = r₀ := by
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (c.metric g) (Metric.ball (0 : E) r) :=
    (c.metric_cont_diff_on g Metric.isOpen_ball c.smooth_to).mono
      (Metric.ball_subset_ball hr)
  have hderiv : ∀ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z ∈ Metric.closedBall (0 : E) r₀, ‖iteratedFDeriv ℝ q (c.metric g) z‖ ≤ C := by
    intro q
    have hcontOpen : ContinuousOn (iteratedFDeriv ℝ q (c.metric g)) (Metric.ball (0 : E) r) :=
      ContinuousOn.continuousOn_iteratedFDeriv hsmooth Metric.isOpen_ball (by exact_mod_cast le_top)
    have hcont : ContinuousOn (iteratedFDeriv ℝ q (c.metric g)) (Metric.closedBall (0 : E) r₀) :=
      hcontOpen.mono (Metric.closedBall_subset_ball hr₀r)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) r₀).exists_bound_of_continuousOn hcont
    exact ⟨max C 0, le_max_right _ _, fun z hz => (hC z hz).trans (le_max_left _ _)⟩
  choose C hC hderiv using hderiv
  let b : c.MetricBounds g :=
    { C := C
      C_nonneg := hC
      radius := r₀
      radius_pos := hr₀
      equiv := fun z hz => hell z (Metric.ball_subset_ball hr₀r.le hz)
      deriv := fun q z hz => hderiv q z (Metric.ball_subset_closedBall hz) }
  exact ⟨b, rfl⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

end

noncomputable section
open Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_metricBounds_identity_of_inner_bounds [FiniteDimensional ℝ E]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    {rChart r r₀ : ℝ} (hrChart : 0 < rChart) (hr₀ : 0 < r₀)
    (hr₀r : r₀ < r) (hr : r ≤ rChart)
    (hbound : ∀ z ∈ Metric.ball (0 : E) r, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g.inner z v v ∧ g.inner z v v ≤ 2 * ‖v‖ ^ 2) :
    ∃ b : (identity (E := E) hrChart).MetricBounds g, b.radius = r₀ := by
  apply exists_metricBounds_of_metricEquivOn g (identity hrChart) hr₀ hr₀r hr
  intro z hz v
  have hh := hbound z hz v
  rw [metric_identity]
  exact hh


end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/NormalBall/MetricBounds.lean ======
