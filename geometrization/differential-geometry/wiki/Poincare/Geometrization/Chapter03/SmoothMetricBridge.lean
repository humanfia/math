module

public import Poincare.Geometrization.Chapter03.PointedApproximation

@[expose] public section

/-!
# GC blueprint, Chapter 3: the smooth-to-metric bridge

This file formalizes MC17.  It isolates the exact ambient-distance and
coverage estimates that a smooth convergence argument must provide before it
can be consumed as pointed metric approximation data.
-/

open Set
open scoped Topology

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- MC17: an almost-isometric map on an ambient closed ball, together with
coverage of the smaller target ball, gives the printed closed-ball
approximation.  The assumptions `R > 0` and `a < 1` are retained from the
source statement, although the sharper assumptions `0 < ε < R` and
`2aR < ε` already contain everything this metric conclusion needs. -/
def closedBallApproximation_of_ambient_biLipschitz
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {p : X} {q : Y} {R ε a : ℝ}
    (_hR : 0 < R) (hε : 0 < ε) (hεR : ε < R)
    (ha0 : 0 ≤ a) (_ha1 : a < 1)
    (f : Metric.closedBall p R → Y)
    (hbase : f (closedBallCenter p R ε hε hεR) = q)
    (hlower : ∀ (x x' : Metric.closedBall p R),
      (1 - a) * dist (x : X) (x' : X) ≤ dist (f x) (f x'))
    (hupper : ∀ (x x' : Metric.closedBall p R),
      dist (f x) (f x') ≤ (1 + a) * dist (x : X) (x' : X))
    (hsmall : 2 * a * R < ε)
    (hcover : ∀ y ∈ Metric.closedBall q (R - ε),
      ∃ x : Metric.closedBall p R, dist y (f x) < ε) :
    ClosedBallApproximation p q R ε where
  error_pos := hε
  error_lt_radius := hεR
  map := f
  map_basepoint := hbase
  distortion x x' := by
    have hx : dist (x : X) p ≤ R := Metric.mem_closedBall.mp x.2
    have hx' : dist (x' : X) p ≤ R := Metric.mem_closedBall.mp x'.2
    have hxx' : dist (x : X) (x' : X) ≤ 2 * R := by
      calc
        dist (x : X) (x' : X) ≤ dist (x : X) p + dist p (x' : X) :=
          dist_triangle _ _ _
        _ = dist (x : X) p + dist (x' : X) p := by rw [dist_comm p]
        _ ≤ R + R := add_le_add hx hx'
        _ = 2 * R := by ring
    have hadist : a * dist (x : X) (x' : X) < ε := by
      apply lt_of_le_of_lt _ hsmall
      calc
        a * dist (x : X) (x' : X) ≤ a * (2 * R) :=
          mul_le_mul_of_nonneg_left hxx' ha0
        _ = 2 * a * R := by ring
    have hlower' :
        dist (x : X) (x' : X) - dist (f x) (f x') ≤
          a * dist (x : X) (x' : X) := by
      linarith [hlower x x']
    have hupper' :
        dist (f x) (f x') - dist (x : X) (x' : X) ≤
          a * dist (x : X) (x' : X) := by
      linarith [hupper x x']
    rw [abs_lt]
    constructor <;> linarith
  covers := hcover

end

end Poincare.Geometrization.Chapter03
