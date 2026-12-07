module

public import Poincare.Geometrization.Chapter04.IntrinsicFiniteRankChart
public import Poincare.Geometrization.Chapter04.AmbientFiniteRankChart

@[expose] public section

/-!
# GC blueprint, Chapter 4: the nearby ambient chart

This file completes AC29.  AC13 supplies the intrinsic length space and
agreement with the ambient metric on a common interior neighborhood; AC28
constructs a finite-rank chart there; the transport theorem then shrinks its
domain to an actual ambient ball without changing its rank, coordinates, or
distortion constant.
-/

open Set Topology
open scoped ENNReal NNReal

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03 MeasureTheory

/-- **AC29, the nearby ambient chart part of AC07.**

The returned chart has center in `B(p,R/2)`, positive radius, rank between
`1` and `n`, domain contained in `B(p,R/2)`, anchors in `U`, the exact
centered ambient-distance coordinate formula, open image, and both
bilipschitz bounds with `finiteRankDistortion n`.  Its `homeomorph` field is
the actual homeomorphism onto that open image.

No local compactness, regular tangent, or angular obstruction is assumed.
The intrinsic-metric and local four-point interfaces make explicit the
source's conventions for the open ambient ball `U`.
-/
theorem exists_nearby_ambientFiniteRankChart
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nontrivial X]
    (hX : IsMetricLengthSpace X) {p : X} {R : ℝ} (hR : 0 < R)
    {U : Set X} (hU : U = Metric.ball p (8 * R))
    [MetricSpace (IntrinsicRegion U)] (H : IntrinsicLengthMetricInput U)
    (hcurv : HasLocalFourPointLowerComparisonAtMinusOne (IntrinsicRegion U))
    {n : ℕ} (hn : 1 ≤ n) (hdimAmbient : dimH U ≤ (n : ℝ≥0∞)) :
    Nonempty (AmbientFiniteRankChart X U U (Metric.ball p (R / 2)) n
      (finiteRankDistortion n)) := by
  obtain ⟨I⟩ := exists_intrinsicFiniteRankChart
    hX hR hU H hcurv hn hdimAmbient
  have hUopen : IsOpen U := by
    rw [hU]
    exact Metric.isOpen_ball
  have hregionTarget :
      (fun u : IntrinsicRegion U ↦ (u : X)) '' I.region ⊆
        Metric.ball p (R / 2) := by
    rintro _ ⟨u, hu, rfl⟩
    have huBall := I.region_subset_ball hu
    rw [Metric.mem_ball, ← I.basepoint_coe]
    exact (H.intrinsic.ambient_le u I.basepoint).trans_lt
      (Metric.mem_ball.mp huBall)
  have hregionU :
      (fun u : IntrinsicRegion U ↦ (u : X)) '' I.region ⊆ U := by
    rintro _ ⟨u, _hu, rfl⟩
    exact u.property
  obtain ⟨A, _hcenter, _hrank, _hradius⟩ :=
    ambientFiniteRankChart_in_ball_of_intrinsic
      H.intrinsic hUopen I.chart I.region_open (Subset.rfl)
      I.dist_eq_ambient hregionTarget hregionU
  exact ⟨A⟩

end

end Poincare.Geometrization.Chapter04
