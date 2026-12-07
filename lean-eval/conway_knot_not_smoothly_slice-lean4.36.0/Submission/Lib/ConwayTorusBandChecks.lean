-- Adapted from: here:o059
import Submission.Lib.ConwayTorusBand
import Submission.Lib.KirbyEarChecks

namespace Submission.Lib.ConwayTorusBandChecks

open Submission.Lib.KirbyBands

open Submission.Lib.ConwayTorusBand (Vertex core belt)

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
private def refine (sort : List ℚ → List ℚ) (radius : Point → ℚ) (angle : Point → ℚ) (f : Point → Point)
    (edge : Edge) : Loop :=
  let a := edge.1
  let b := edge.2
  let x := 4 * angle a
  let y := 4 * angle b
  let ts := sort (knots x y ++ knots (x - radius a) (y - radius b))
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
private def realizeWith (sort : List ℚ → List ℚ) (n : ℤ) (lift : List Vertex) : Loop :=
  let v := lift.map (angular n)
  let flat := (edges v).flatMap (refine sort (· 2) (· 1) meridional)
  (edges flat).flatMap (refine sort radial longitude spatial)

def knot (n : ℤ) : Loop :=
  realizeWith (List.insertionSort (· ≤ ·)) n (belt core (1/1000))

/-- The library chart and the kernel-evaluable chart sort the same cuts. -/
theorem library_knot (n : ℤ) : Submission.Lib.ConwayTorusBand.knot n = knot n := by
  change realizeWith (fun xs => xs.mergeSort (fun a b => decide (a ≤ b))) n _ = _
  apply congrArg (fun sort => realizeWith sort n (belt core (1/1000)))
  funext xs
  exact List.mergeSort_eq_insertionSort (· ≤ ·) xs

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem untwisted_length : (knot 0).length = 122 := by decide +kernel
theorem twisted_length : (knot 1).length = 240 := by decide +kernel

theorem untwisted_simple : Simple (knot 0) :=
  Submission.Lib.KirbyEarChecks.SegmentCheck.simple_sound (by decide +kernel)

theorem twisted_simple : Simple (knot 1) :=
  Submission.Lib.KirbyEarChecks.SegmentCheck.simple_sound (by decide +kernel)

theorem library_untwisted_simple : Simple (Submission.Lib.ConwayTorusBand.knot 0) := by
  rw [library_knot]
  exact untwisted_simple

theorem library_twisted_simple : Simple (Submission.Lib.ConwayTorusBand.knot 1) := by
  rw [library_knot]
  exact twisted_simple

end Submission.Lib.ConwayTorusBandChecks
