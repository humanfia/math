module

public import Poincare.Geometrization.Chapter04.SmoothChart
public import Poincare.Geometrization.Chapter03.PointedPrecompactness

@[expose] public section

/-!
# GC blueprint, Chapter 4: eventual nets for smooth sources

This file formalizes AC06.  The inherited Riemannian comparison boundary is
packaged explicitly; the convergence quantifiers, uniform net bound, and the
application of metric pointed precompactness are proved here.
-/

open Filter Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- The inherited smooth and comparison data used in AC06 after sectional
curvature has been weakened from `-cᵢ` to `-1` on an `8R`-ball.  This is the
source-qualified boundary identified in the text; all uniformity and compactness
conclusions are downstream theorems, not fields of this structure. -/
structure SmoothAlexandrovSequenceInput
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)]
    (p : ∀ i, X i) (c r : ℕ → ℝ) (n : ℕ) where
  lengthSpace : ∀ i, IsMetricLengthSpace (X i)
  localCompact : ∀ i R, 0 < R → c i ≤ 1 → 8 * R < r i →
    LocallyCompactSpace (Metric.ball (p i) (8 * R))
  intrinsicMetric : ∀ i R, 0 < R → c i ≤ 1 → 8 * R < r i →
    MetricSpace (Metric.ball (p i) (8 * R))
  intrinsicAgreement : ∀ i R (hR : 0 < R) (hc : c i ≤ 1) (hr : 8 * R < r i),
    letI := intrinsicRegionMetricSpace (intrinsicMetric i R hR hc hr)
    IsIntrinsicMetricOn (Metric.ball (p i) (8 * R))
  localComparison : ∀ i R (hR : 0 < R) (hc : c i ≤ 1) (hr : 8 * R < r i),
    letI := intrinsicRegionMetricSpace (intrinsicMetric i R hR hc hr)
    LocalToponogovMinusOne
      (Z := IntrinsicRegion (Metric.ball (p i) (8 * R)))
  smoothChart : ∀ i, SmoothRiemannianLocalChartInput (X i) n (p i)

/-- The two scalar convergence assumptions in AC06 eventually provide both
numerical safeguards needed on every fixed radius. -/
theorem eventually_curvature_le_one_and_eight_mul_lt
    {c r : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hr : Tendsto r atTop atTop) {R : ℝ} :
    ∀ᶠ i in atTop, c i ≤ 1 ∧ 8 * R < r i := by
  have hcTail : ∀ᶠ i in atTop, c i < 1 :=
    (tendsto_order.1 hc).2 1 zero_lt_one
  have hrTailRaw : ∀ᶠ i in atTop, 8 * R + 1 ≤ r i :=
    tendsto_atTop.1 hr (8 * R + 1)
  filter_upwards [hcTail, hrTailRaw] with i hci hri
  exact ⟨hci.le, by linarith⟩

/-- **AC06, eventual nets for smooth sources.**

For each fixed positive radius and accuracy, the same printed cardinal bound
works for every sufficiently late source.  The local chart radius is allowed
to depend on the sequence index and is not part of the bound. -/
theorem smooth_eventual_uniform_local_witnessed_nets
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)] [∀ i, CompleteSpace (X i)]
    (p : ∀ i, X i) {n : ℕ} (hn : 1 ≤ n)
    (c r : ℕ → ℝ) (_hcNonneg : ∀ i, 0 ≤ c i)
    (hc : Tendsto c atTop (𝓝 0)) (hr : Tendsto r atTop atTop)
    (H : SmoothAlexandrovSequenceInput X p c r n) :
    HasEventuallyUniformLocalWitnessedNets X p := by
  intro R hR η hη
  have hηreal : 0 < (η : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hη)
  obtain ⟨I, hI⟩ := eventually_atTop.1
    (eventually_curvature_le_one_and_eight_mul_lt hc hr (R := R))
  refine ⟨chartCoveringBound n 2 R (η : ℝ), I, ?_⟩
  intro i hi
  obtain ⟨hci, hri⟩ := hI i hi
  letI : LocallyCompactSpace (Metric.ball (p i) (8 * R)) :=
    H.localCompact i R hR hci hri
  let dU : MetricSpace (Metric.ball (p i) (8 * R)) :=
    H.intrinsicMetric i R hR hci hri
  have hU : letI := intrinsicRegionMetricSpace dU;
      IsIntrinsicMetricOn (Metric.ball (p i) (8 * R)) :=
    H.intrinsicAgreement i R hR hci hri
  have hTop : letI := intrinsicRegionMetricSpace dU;
      LocalToponogovMinusOne
        (Z := IntrinsicRegion (Metric.ball (p i) (8 * R))) :=
    H.localComparison i R hR hci hri
  obtain ⟨C⟩ := exists_small_smooth_bilipschitz_chart
    (H.lengthSpace i) (by omega : 0 < n) (p i) (H.smoothChart i)
  have hbase : p i ∈ Metric.ball (p i) (R / 2) :=
    Metric.mem_ball_self (by positivity)
  exact exists_chartCovering_finiteNet
    (H.lengthSpace i) hR hbase dU hU hTop hn
    (L := (2 : ℝ)) (δ₀ := C.radius) (by norm_num) C.radius_pos
    C.toFun C.map_basepoint C.lower C.upper hηreal

/-- AC06's stated consequence: the eventual nets feed directly into MC13 and
produce one complete proper pointed limit along a subsequence. -/
theorem smooth_eventual_nets_and_pointed_limit
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)] [∀ i, CompleteSpace (X i)]
    (p : ∀ i, X i) {n : ℕ} (hn : 1 ≤ n)
    (c r : ℕ → ℝ) (hcNonneg : ∀ i, 0 ≤ c i)
    (hc : Tendsto c atTop (𝓝 0)) (hr : Tendsto r atTop atTop)
    (H : SmoothAlexandrovSequenceInput X p c r n) :
    ∃ hnets : HasEventuallyUniformLocalWitnessedNets X p,
      Nonempty (PointedPrecompactnessResult p hnets.toIndexed) := by
  let hnets := smooth_eventual_uniform_local_witnessed_nets
    X p hn c r hcNonneg hc hr H
  exact ⟨hnets, eventual_local_witnessed_nets_pointed_precompactness p hnets⟩

end

end Poincare.Geometrization.Chapter04
