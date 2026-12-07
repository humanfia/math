module

public import Poincare.Geometrization.Chapter03.LimitStructure

@[expose] public section

/-!
# GC blueprint, Chapter 3: convergence of closed balls

This file formalizes MC15.  Points whose approximate images lie just outside
the limiting closed ball are retracted along minimizing geodesics.  Actual
coverage witnesses are moved from a slightly smaller target ball, so their
source points lie in the required source ball without assuming that this ball
is itself a length space.
-/

open Filter Set
open scoped Topology

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- A point can be retracted to a nonnegative closed ball along a minimizing
geodesic, moving it by no more than its radial excess. -/
theorem exists_radialProjection
    {X : Type*} [MetricSpace X] (hX : IsMetricGeodesicSpace X)
    (p : X) {r : ℝ} (hr : 0 ≤ r) (y : X) :
    ∃ z : Metric.closedBall p r,
      dist y (z : X) ≤ max 0 (dist p y - r) := by
  by_cases hy : dist p y ≤ r
  · refine ⟨⟨y, Metric.mem_closedBall.mpr (by simpa only [dist_comm] using hy)⟩, ?_⟩
    simp
  · have hry : r < dist p y := lt_of_not_ge hy
    have hD : 0 < dist p y := lt_of_le_of_lt hr hry
    obtain ⟨γ, hγc, hγjoins, hγdist⟩ := hX p y
    let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    let t1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    let t : Set.Icc (0 : ℝ) 1 :=
      ⟨r / dist p y, div_nonneg hr hD.le, (div_le_one hD).2 hry.le⟩
    have hpt : dist p (γ t) = r := by
      have h := hγdist t0 t
      rw [show γ t0 = p by simpa [t0] using hγjoins.1] at h
      dsimp only [t0, t] at h
      rw [h, abs_of_nonpos (sub_nonpos.mpr (div_nonneg hr hD.le))]
      field_simp
      ring
    have hty : dist (γ t) y = dist p y - r := by
      have h := hγdist t t1
      rw [show γ t1 = y by simpa [t1] using hγjoins.2] at h
      dsimp only [t, t1] at h
      rw [h, abs_of_nonpos (by
        exact sub_nonpos.mpr ((div_le_one hD).2 hry.le))]
      field_simp
      ring
    let z : Metric.closedBall p r :=
      ⟨γ t, Metric.mem_closedBall.mpr (by rw [dist_comm, hpt])⟩
    refine ⟨z, ?_⟩
    rw [show dist y (z : X) = dist p y - r by
      dsimp only [z]
      rw [dist_comm, hty]]
    rw [max_eq_right]
    exact sub_nonneg.mpr hry.le

/-- A selected radial retraction into the closed `r`-ball. -/
def radialProjection
    {X : Type*} [MetricSpace X] (hX : IsMetricGeodesicSpace X)
    (p : X) (r : ℝ) (hr : 0 ≤ r) (y : X) : Metric.closedBall p r :=
  Classical.choose (exists_radialProjection hX p hr y)

theorem radialProjection_dist_le
    {X : Type*} [MetricSpace X] (hX : IsMetricGeodesicSpace X)
    (p : X) (r : ℝ) (hr : 0 ≤ r) (y : X) :
    dist y (radialProjection hX p r hr y : X) ≤ max 0 (dist p y - r) :=
  Classical.choose_spec (exists_radialProjection hX p hr y)

/-- Restrict a pointed approximation to the source `r`-ball and radially
retract its values into the target `r`-ball. -/
def adjustedClosedBallMap
    {Z X : Type*} [MetricSpace Z] [MetricSpace X]
    (hX : IsMetricGeodesicSpace X) (o : Z) (p : X)
    {r R ε : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (C : ClosedBallApproximation o p R ε) :
    Metric.closedBall o r → Metric.closedBall p r := fun x ↦
  radialProjection hX p r hr
    (C.map ⟨(x : Z), x.2.trans hrR⟩)

theorem adjustedClosedBallMap_close
    {Z X : Type*} [MetricSpace Z] [MetricSpace X]
    (hX : IsMetricGeodesicSpace X) (o : Z) (p : X)
    {r R ε : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (C : ClosedBallApproximation o p R ε) (x : Metric.closedBall o r) :
    dist (C.map ⟨(x : Z), x.2.trans hrR⟩)
      (adjustedClosedBallMap hX o p hr hrR C x : X) < ε := by
  let xR : Metric.closedBall o R := ⟨(x : Z), x.2.trans hrR⟩
  have hsource : dist o (x : Z) ≤ r := by
    simpa only [dist_comm] using Metric.mem_closedBall.mp x.2
  have hrad := C.basepoint_distortion xR
  rw [abs_lt] at hrad
  have hproj := radialProjection_dist_le hX p r hr (C.map xR)
  change dist (C.map xR)
      (radialProjection hX p r hr (C.map xR) : X) < ε
  apply hproj.trans_lt
  rw [max_lt_iff]
  exact ⟨C.error_pos, by
    change dist p (C.map xR) - r < ε
    dsimp only [xR] at hrad
    linarith⟩

/-- MC15's adjusted map is a global `5ε`-approximation between the two
closed `r`-balls.  Its actual distortion is strictly below `3ε`; the common
`5ε` parameter also accommodates the coverage estimate. -/
def closedBallGlobalApproximation
    {Z X : Type*} [MetricSpace Z] [MetricSpace X]
    (hX : IsMetricGeodesicSpace X) (o : Z) (p : X)
    {r R ε : ℝ} (hr : 0 ≤ r) (h4εr : 4 * ε < r)
    (hrR : r ≤ R) (hr1R : r + 1 ≤ R)
    (C : ClosedBallApproximation o p R ε) :
    GlobalApproximation (X := Metric.closedBall o r)
      (Y := Metric.closedBall p r) (5 * ε) where
  map := adjustedClosedBallMap hX o p hr hrR C
  distortion x x' := by
    let xR : Metric.closedBall o R :=
      ⟨(x : Z), x.2.trans hrR⟩
    let xR' : Metric.closedBall o R :=
      ⟨(x' : Z), x'.2.trans hrR⟩
    have hxclose := adjustedClosedBallMap_close hX o p hr
      hrR C x
    have hx'close := adjustedClosedBallMap_close hX o p hr
      hrR C x'
    have hC := C.distortion xR xR'
    have hrawCross := abs_dist_sub_dist_le_cross
      (C.map xR)
      (adjustedClosedBallMap hX o p hr hrR C x : X)
      (C.map xR')
      (adjustedClosedBallMap hX o p hr hrR C x' : X)
    have htriangle :
        |dist (x : Z) (x' : Z) -
          dist (adjustedClosedBallMap hX o p hr hrR C x : X)
            (adjustedClosedBallMap hX o p hr hrR C x' : X)| ≤
        |dist (x : Z) (x' : Z) - dist (C.map xR) (C.map xR')| +
        |dist (C.map xR) (C.map xR') -
          dist (adjustedClosedBallMap hX o p hr hrR C x : X)
            (adjustedClosedBallMap hX o p hr hrR C x' : X)| := by
      calc
        _ = |(dist (x : Z) (x' : Z) - dist (C.map xR) (C.map xR')) +
            (dist (C.map xR) (C.map xR') -
              dist (adjustedClosedBallMap hX o p hr hrR C x : X)
                (adjustedClosedBallMap hX o p hr hrR C x' : X))| := by
              rw [sub_add_sub_cancel]
        _ ≤ _ := abs_add_le _ _
    apply htriangle.trans
    have hfirst :
        |dist (x : Z) (x' : Z) - dist (C.map xR) (C.map xR')| < ε := by
      simpa only [abs_sub_comm, xR, xR'] using hC
    have hsecond :
        |dist (C.map xR) (C.map xR') -
          dist (adjustedClosedBallMap hX o p hr hrR C x : X)
            (adjustedClosedBallMap hX o p hr hrR C x' : X)| < 2 * ε := by
      apply hrawCross.trans_lt
      change dist (C.map xR)
          (adjustedClosedBallMap hX o p hr hrR C x : X) +
        dist (C.map xR')
          (adjustedClosedBallMap hX o p hr hrR C x' : X) < 2 * ε
      dsimp only [xR, xR']
      linarith
    linarith [C.error_pos]
  covers y := by
    have hinner : 0 ≤ r - 3 * ε := by
      linarith [C.error_pos]
    let y' := radialProjection hX p (r - 3 * ε) hinner (y : X)
    have hyclose := radialProjection_dist_le hX p (r - 3 * ε) hinner (y : X)
    have hyrad : dist p (y : X) ≤ r := by
      simpa only [dist_comm] using Metric.mem_closedBall.mp y.2
    have hyy' : dist (y : X) (y' : X) ≤ 3 * ε := by
      apply hyclose.trans
      rw [max_le_iff]
      constructor
      · exact mul_nonneg (by norm_num) C.error_pos.le
      · linarith
    have hy'R : (y' : X) ∈ Metric.closedBall p (R - ε) := by
      rw [Metric.mem_closedBall]
      have hy'rad : dist p (y' : X) ≤ r - 3 * ε := by
        simpa only [dist_comm] using Metric.mem_closedBall.mp y'.2
      rw [dist_comm]
      linarith [C.error_pos]
    obtain ⟨xR, hy'x⟩ := C.covers (y' : X) hy'R
    have hxrad := C.basepoint_distortion xR
    rw [abs_lt] at hxrad
    have hy'rad : dist p (y' : X) ≤ r - 3 * ε := by
      simpa only [dist_comm] using Metric.mem_closedBall.mp y'.2
    have hmaprad : dist p (C.map xR) ≤ dist p (y' : X) +
        dist (y' : X) (C.map xR) := dist_triangle _ _ _
    have hxsmall : (xR : Z) ∈ Metric.closedBall o r := by
      rw [Metric.mem_closedBall]
      rw [dist_comm]
      linarith
    let x : Metric.closedBall o r := ⟨(xR : Z), hxsmall⟩
    refine ⟨x, ?_⟩
    have hxadjust := adjustedClosedBallMap_close hX o p hr
      hrR C x
    change dist (y : X)
      (adjustedClosedBallMap hX o p hr hrR C x : X) ≤ 5 * ε
    have htri := dist_triangle4 (y : X) (y' : X) (C.map xR)
      (adjustedClosedBallMap hX o p hr hrR C x : X)
    dsimp only [x] at hxadjust
    linarith

/-- **MC15, closed balls in proper length limits.**

For every positive radius, the source closed balls with their restricted
ambient metrics converge in compact Gromov--Hausdorff distance to the
corresponding limit closed ball.  The source balls are not assumed to be
length spaces. -/
theorem closedBalls_compactGHConverge_of_pointed
    (Z : ℕ → Type*) [∀ n, MetricSpace (Z n)] [∀ n, ProperSpace (Z n)]
    (o : ∀ n, Z n)
    (X : Type*) [MetricSpace X] [ProperSpace X] (p : X)
    (hX : IsMetricLengthSpace X)
    (hconv : PointedGHConverges Z o X p)
    (r : ℝ) (hr : 0 < r) :
    letI : ∀ n, Nonempty (Metric.closedBall (o n) r) := fun n ↦
      ⟨⟨o n, Metric.mem_closedBall_self hr.le⟩⟩
    letI : Nonempty (Metric.closedBall p r) :=
      ⟨⟨p, Metric.mem_closedBall_self hr.le⟩⟩
    CompactGHConverges (fun n ↦ Metric.closedBall (o n) r)
      (Metric.closedBall p r) := by
  letI (n : ℕ) : Nonempty (Metric.closedBall (o n) r) :=
    ⟨⟨o n, Metric.mem_closedBall_self hr.le⟩⟩
  letI : Nonempty (Metric.closedBall p r) :=
    ⟨⟨p, Metric.mem_closedBall_self hr.le⟩⟩
  have hgeo : IsMetricGeodesicSpace X := proper_lengthSpace_geodesic hX
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [] with n
    apply ha.trans_le
    change 0 ≤ dist
      (GromovHausdorff.toGHSpace (Metric.closedBall (o n) r))
      (GromovHausdorff.toGHSpace (Metric.closedBall p r))
    exact dist_nonneg
  · intro b hb
    let ε : ℝ := min (r / 8) (b / 16)
    let R : ℝ := r + 2
    have hε : 0 < ε := by
      dsimp only [ε]
      exact lt_min (by positivity) (by positivity)
    have h4εr : 4 * ε < r := by
      have hle : ε ≤ r / 8 := min_le_left _ _
      linarith
    have hR : 0 < R := by
      dsimp only [R]
      linarith
    have hεR : ε < R := by
      have hle : ε ≤ r / 8 := min_le_left _ _
      dsimp only [R]
      linarith
    have hrR : r ≤ R := by
      dsimp only [R]
      linarith
    have hr1R : r + 1 ≤ R := by
      dsimp only [R]
      linarith
    filter_upwards [hconv R hR ε hε hεR] with n hn
    obtain ⟨C⟩ := hn
    let G := closedBallGlobalApproximation hgeo (o n) p hr.le h4εr
      hrR hr1R C
    have hGH := compactGHDist_le_three_halves_of_globalApproximation
      (show 0 ≤ 5 * ε by positivity) G
    apply hGH.trans_lt
    have hle : ε ≤ b / 16 := min_le_right _ _
    nlinarith

end


end Poincare.Geometrization.Chapter03
