-- Adapted from: here:o059
import Submission.Lib.KirbyBands

/-! The rational grid polygon for the positive shear. The marks are the grid
reported on o059 by x0256 at 10:56 UTC on 2026-11-30. -/
namespace Submission.Lib.ShearedBandGrid

open Submission.Lib.KirbyBands

/-- X marks in (column, row) coordinates, following each row to its O and
that column to its X. The first mark is in column zero. -/
def circuit : List (ℕ × ℕ) :=
  [(0,3), (13,9), (4,16), (16,7), (7,17), (10,6), (15,0), (1,12), (9,18),
   (3,10), (12,4), (18,15), (5,8), (14,2), (6,14), (17,5), (11,11), (2,1), (8,13)]

/-- Four vertices in the coordinate convention of RectangularDiagrams.Grid.corners.
The next block starts above the last vertex of this one. -/
def corners (a b : ℕ × ℕ) : Loop :=
  [![(a.2 : ℚ), 0, -(a.1 : ℚ)], ![(a.2 : ℚ), 0, -(b.1 : ℚ)],
   ![(a.2 : ℚ), -1, -(b.1 : ℚ)], ![(b.2 : ℚ), -1, -(b.1 : ℚ)]]

/-- The 76-vertex polygon, including the return along the last row and column. -/
def polygon : Loop := (circuit.zip (circuit.rotate 1)).flatMap (fun e => corners e.1 e.2)

end Submission.Lib.ShearedBandGrid
