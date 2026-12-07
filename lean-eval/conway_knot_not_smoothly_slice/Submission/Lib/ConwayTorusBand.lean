-- Adapted from: here:o059
import Submission.Lib.KirbyBands

/-! Rational polygons for a band in a thick torus before and after an integral twist.
Adapted from o059/x0128, TorusBand.lean at a7683d6. -/
namespace Submission.Lib.ConwayTorusBand

open Submission.Lib.KirbyBands

/-- In the complement of two Hopf cores, `t` is the longitude along a Hopf fiber
and `u` the difference of the two angular coordinates. Both are measured in turns. -/
structure Vertex where
  t : ℚ
  u : ℚ
  r : ℚ
  deriving DecidableEq

def core : List Vertex :=
  [⟨0, 0, 1/25⟩, ⟨101/1000, 1/3, 2/5⟩, ⟨23/250, 5/4, 1/5⟩,
   ⟨-23/250, 127/50, 4/5⟩, ⟨-101/1000, 57/20, 2/5⟩, ⟨3/1000, 4, 24/25⟩]

def translate (e : ℚ) (v : Vertex) : Vertex := {v with t := v.t + e}

/-- Two sides of the band, joined at the ends by complementary arcs of fibers.
The second side is written in the next sheet of the angular cover. -/
def belt (p : List Vertex) (width : ℚ) : List Vertex :=
  p.map (translate width) ++ p.reverse.map (translate (1 - width))

private def knots (a b : ℚ) : List ℚ :=
  let lo : ℤ := ⌊min a b⌋
  let hi : ℤ := ⌈max a b⌉
  ((List.range (hi - lo + 1).toNat).map fun i =>
    ((lo + i : ℤ) - a) / (b - a)).filter fun v => decide (0 < v ∧ v < 1)

private def interpolate (a b : Point) (s : ℚ) : Point := a + s • (b - a)

private def diamond (k : ℤ) : ℚ × ℚ :=
  match (k % 4).toNat with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

/-- PL coordinates on the square annulus. Each quarter-annulus is divided
at its diagonal from `(angle,radius)=(0,0)` to `(1/4,1)`. -/
private def squareAnnulus (angle radius : ℚ) : ℚ × ℚ :=
  let k : ℤ := ⌊4 * angle⌋
  let x := 4 * angle - k
  let (a, b) := if radius ≤ x then (1 - x, x + radius)
                else (1 + radius - 2*x, 2*x)
  let e := diamond k
  let f := diamond (k+1)
  (a*e.1 + b*f.1, a*e.2 + b*f.2)

/-- Map a polygon one straight piece at a time, cutting at quarter-turns and
at the diagonals of the four affine charts. -/
private def refine (radius : Point → ℚ) (angle : Point → ℚ) (f : Point → Point)
    (edge : Edge) : Loop :=
  let a := edge.1
  let b := edge.2
  let x := 4 * angle a
  let y := 4 * angle b
  let ts := (knots x y ++ knots (x - radius a) (y - radius b)).mergeSort
  (0 :: ts.eraseDups).map fun s => f (interpolate a b s)

private def meridional (v : Point) : Point :=
  let (x,y) := squareAnnulus (v 1) (v 2)
  ![v 0, x, y]

private def radial (v : Point) : ℚ := (v 1 + 2) / 4
private def longitude (v : Point) : ℚ := v 0 + 133/1000

private def spatial (v : Point) : Point :=
  let (x,y) := squareAnnulus (longitude v) (radial v)
  ![x, y, -(3/10) * v 2]

/-- Use torus angles `(t+n*u, t+(n+1)*u)` after the integer twist.
Small linear changes with radius choose the positions of the chart seams. -/
private def angular (n : ℤ) (v : Vertex) : Point :=
  ![v.t + n*v.u + 37/1000*v.r, v.t + (n+1)*v.u + 237/1000 + 37/1000*v.r, v.r]

/-- A closed polygon specified by *lifted* torus vertices. All edge
interpolations precede reduction modulo one. -/
def realize (n : ℤ) (lift : List Vertex) : Loop :=
  let v := lift.map (angular n)
  let flat := (edges v).flatMap (refine (· 2) (· 1) meridional)
  (edges flat).flatMap (refine radial longitude spatial)

def knot (n : ℤ) : Loop := realize n (belt core (1/1000))

end Submission.Lib.ConwayTorusBand
