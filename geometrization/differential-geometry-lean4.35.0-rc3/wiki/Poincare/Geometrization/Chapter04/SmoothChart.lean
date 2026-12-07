module

public import Poincare.Geometrization.Chapter04.ChartCovering

@[expose] public section

/-!
# GC blueprint, Chapter 4: the inherited smooth-chart adapter

Mathlib has smooth Riemannian bundles, but does not yet identify their
path-length distance with an ambient `MetricSpace`.  AC05 is therefore split
at exactly that source-qualified boundary.  `SmoothRiemannianLocalChartInput`
records the standard consequences of normalized coordinates and continuity of
the Riemannian metric: a controlled straight segment, the length lower bound
for curves remaining in the coordinate ball, and the cost of exiting it.

The theorem below proves the nontrivial metric adapter, including the exit-path
argument and passage from bounds for all curve lengths to ambient distance.
-/

open Set
open scoped ENNReal NNReal

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- Source-qualified local information supplied by normalized smooth
Riemannian coordinates.  The constants are the `a`, `4a`, `1/2`, and `2`
used in the written proof of AC05.

The coordinate function is total only to avoid partial-map bookkeeping.  All
its mathematical requirements are restricted to the displayed metric ball or
to the images of joining curves. -/
structure SmoothRiemannianLocalChartInput
    (X : Type*) [MetricSpace X] (n : ℕ) (q : X) where
  radius : ℝ
  radius_pos : 0 < radius
  scale : ℝ
  scale_pos : 0 < scale
  coord : X → EuclideanSpace ℝ (Fin n)
  coord_base : coord q = 0
  ball_to_inner : ∀ x ∈ Metric.ball q radius, ‖coord x‖ < scale
  straight_curve : ∀ u ∈ Metric.ball q radius,
    ∀ v ∈ Metric.ball q radius,
      ∃ γ : Curve 0 1 X,
        Continuous γ ∧ γ.Joins u v ∧
          curveLength γ ≤ ENNReal.ofReal (2 * dist (coord u) (coord v))
  inside_curve_lower : ∀ u ∈ Metric.ball q radius,
    ∀ v ∈ Metric.ball q radius,
    ∀ γ : Curve 0 1 X, Continuous γ → γ.Joins u v →
      (∀ t, ‖coord (γ t)‖ < 4 * scale) →
      ENNReal.ofReal (dist (coord u) (coord v) / 2) ≤ curveLength γ
  exit_curve_lower : ∀ u ∈ Metric.ball q radius,
    ∀ v ∈ Metric.ball q radius,
    ∀ γ : Curve 0 1 X, Continuous γ → γ.Joins u v →
      (∃ t, 4 * scale ≤ ‖coord (γ t)‖) →
      ENNReal.ofReal (3 * scale / 2) ≤ curveLength γ

/-- If every joining curve has length at least `A`, then the distance in a
length space is at least `A`.  This is the infimum step used in the lower
coordinate estimate of AC05. -/
theorem lower_le_dist_of_le_curveLength
    {X : Type*} [MetricSpace X] (hX : IsMetricLengthSpace X)
    {u v : X} {A : ℝ}
    (hcurve : ∀ γ : Curve 0 1 X,
      Continuous γ → γ.Joins u v → ENNReal.ofReal A ≤ curveLength γ) :
    A ≤ dist u v := by
  by_contra hnot
  have hdistA : dist u v < A := lt_of_not_ge hnot
  let ε : ℝ := (A - dist u v) / 2
  have hε : 0 < ε := by
    dsimp only [ε]
    linarith
  obtain ⟨γ, hγc, hγuv, hγlen⟩ := hX.exists_curve_length_lt u v hε
  have hstrict : ENNReal.ofReal A < ENNReal.ofReal (dist u v + ε) :=
    (hcurve γ hγc hγuv).trans_lt hγlen
  have hreal : A < dist u v + ε :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hstrict
  dsimp only [ε] at hreal
  linarith

/-- The three inherited curve estimates imply the upper coordinate-distance
bound on the small ambient ball.  Curves that stay in the `4a` coordinate
ball use the local tangent-norm estimate; curves that exit pay `3a/2`, which
dominates half the separation of two points in the inner `a`-ball. -/
theorem coord_dist_le_two_mul_ambient
    {X : Type*} [MetricSpace X] (hX : IsMetricLengthSpace X)
    {n : ℕ} {q : X} (H : SmoothRiemannianLocalChartInput X n q)
    {u v : X} (hu : u ∈ Metric.ball q H.radius)
    (hv : v ∈ Metric.ball q H.radius) :
    dist (H.coord u) (H.coord v) ≤ 2 * dist u v := by
  have huNorm : ‖H.coord u‖ < H.scale := H.ball_to_inner u hu
  have hvNorm : ‖H.coord v‖ < H.scale := H.ball_to_inner v hv
  have hcoord : dist (H.coord u) (H.coord v) < 2 * H.scale := by
    calc
      dist (H.coord u) (H.coord v) ≤ ‖H.coord u‖ + ‖H.coord v‖ :=
        dist_le_norm_add_norm _ _
      _ < H.scale + H.scale := add_lt_add huNorm hvNorm
      _ = 2 * H.scale := by ring
  have hall (γ : Curve 0 1 X) (hγc : Continuous γ) (hγuv : γ.Joins u v) :
      ENNReal.ofReal (dist (H.coord u) (H.coord v) / 2) ≤ curveLength γ := by
    by_cases hinside : ∀ t, ‖H.coord (γ t)‖ < 4 * H.scale
    · exact H.inside_curve_lower u hu v hv γ hγc hγuv hinside
    · push Not at hinside
      have hexit := H.exit_curve_lower u hu v hv γ hγc hγuv hinside
      apply (ENNReal.ofReal_le_ofReal ?_).trans hexit
      have hscale : 0 < H.scale := H.scale_pos
      linarith
  have hlower : dist (H.coord u) (H.coord v) / 2 ≤ dist u v :=
    lower_le_dist_of_le_curveLength hX hall
  linarith

/-- The inherited straight coordinate segment gives the complementary
ambient-distance estimate. -/
theorem ambient_dist_le_two_mul_coord
    {X : Type*} [MetricSpace X] (hX : IsMetricLengthSpace X)
    {n : ℕ} {q : X} (H : SmoothRiemannianLocalChartInput X n q)
    {u v : X} (hu : u ∈ Metric.ball q H.radius)
    (hv : v ∈ Metric.ball q H.radius) :
    dist u v ≤ 2 * dist (H.coord u) (H.coord v) := by
  obtain ⟨γ, hγc, hγuv, hγlen⟩ := H.straight_curve u hu v hv
  have hdistLen := hX.dist_le_curveLength hγc hγuv
  have hreal : dist u v ≤ 2 * dist (H.coord u) (H.coord v) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
    exact hdistLen.trans hγlen
  exact hreal

/-- **AC05, small smooth charts control ambient distance.**

Given the standard normalized-coordinate facts supplied by inherited smooth
Riemannian geometry, every point has a chart on an ambient metric ball with
the printed constant `L=2`.  Distances in the statement are the ambient
metric distances, not intrinsic distances of the chart domain. -/
structure AmbientBilipschitzChart
    (X : Type*) [MetricSpace X] (n : ℕ) (q : X) (L : ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  toFun : Metric.ball q radius → EuclideanSpace ℝ (Fin n)
  map_basepoint : toFun ⟨q, Metric.mem_ball_self radius_pos⟩ = 0
  lower : ∀ u v : Metric.ball q radius,
    L⁻¹ * dist (u : X) (v : X) ≤ dist (toFun u) (toFun v)
  upper : ∀ u v : Metric.ball q radius,
    dist (toFun u) (toFun v) ≤ L * dist (u : X) (v : X)

theorem exists_small_smooth_bilipschitz_chart
    {X : Type*} [MetricSpace X] (hX : IsMetricLengthSpace X)
    {n : ℕ} (_hn : 0 < n) (q : X)
    (H : SmoothRiemannianLocalChartInput X n q) :
    Nonempty (AmbientBilipschitzChart X n q 2) := by
  refine ⟨{
    radius := H.radius
    radius_pos := H.radius_pos
    toFun := fun x ↦ H.coord x
    map_basepoint := H.coord_base
    lower := ?_
    upper := ?_ }⟩
  · intro u v
    have hambient := ambient_dist_le_two_mul_coord hX H u.2 v.2
    norm_num at hambient ⊢
    linarith
  · intro u v
    exact coord_dist_le_two_mul_ambient hX H u.2 v.2

end

end Poincare.Geometrization.Chapter04
