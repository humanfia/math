-- Adapted from o134, session x0290, e963bbf, Opening.lean.
import Submission.Lib.ShearedBandGrid
import Submission.Lib.KirbyEarChecks
import Submission.Lib.IntegralPolygonMoves
import Submission.Obl.Piccirillo__shearedGridToBraidClosure.LinearMovie

namespace Submission.Obl.Piccirillo__shearedGridToBraidClosure.Opening

open Submission.Lib KirbyEarChecks KirbyBands KirbyMovieChecks

/-- Open each backwards row into the return rectangle in its own constant-row plane. -/
private def insertions : List (ℕ × IntegralPolygonMoves.Vertex) :=
  [(73, ⟨13,100,-19⟩),
   (73, ⟨13,0,-19⟩),
   (75, ⟨13,100,1⟩),
   (76, ⟨13,0,1⟩),
   (65, ⟨11,100,-19⟩),
   (65, ⟨11,0,-19⟩),
   (67, ⟨11,100,1⟩),
   (68, ⟨11,0,1⟩),
   (61, ⟨5,100,-19⟩),
   (61, ⟨5,0,-19⟩),
   (63, ⟨5,100,1⟩),
   (64, ⟨5,0,1⟩),
   (53, ⟨2,100,-19⟩),
   (53, ⟨2,0,-19⟩),
   (55, ⟨2,100,1⟩),
   (56, ⟨2,0,1⟩),
   (45, ⟨15,100,-19⟩),
   (45, ⟨15,0,-19⟩),
   (47, ⟨15,100,1⟩),
   (48, ⟨15,0,1⟩),
   (33, ⟨18,100,-19⟩),
   (33, ⟨18,0,-19⟩),
   (35, ⟨18,100,1⟩),
   (36, ⟨18,0,1⟩),
   (25, ⟨0,100,-19⟩),
   (25, ⟨0,0,-19⟩),
   (27, ⟨0,100,1⟩),
   (28, ⟨0,0,1⟩),
   (13, ⟨7,100,-19⟩),
   (13, ⟨7,0,-19⟩),
   (15, ⟨7,100,1⟩),
   (16, ⟨7,0,1⟩),
   (5, ⟨9,100,-19⟩),
   (5, ⟨9,0,-19⟩),
   (7, ⟨9,100,1⟩),
   (8, ⟨9,0,1⟩)]

def edits : List ArcEdit :=
  insertions.map fun (i, v) => .insert i v.vector

def opened := endpoint ShearedBandGrid.polygon edits

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private def latticeGrid : IntegralPolygonMoves.Polygon :=
  ShearedBandGrid.polygon.map fun p => ⟨(p 0).num, (p 1).num, (p 2).num⟩

/-- For an interior insertion, turn the preceding edge to the front, grow
the triangle, and turn back to the original starting point. -/
private def latticeEdits (n : ℕ) : List (ℕ × IntegralPolygonMoves.Vertex) →
    List IntegralPolygonMoves.Edit
  | [] => []
  | (i, v) :: rest =>
    let k := i - 1
    .turn k :: .grow v :: .turn (n + 1 - k) :: latticeEdits (n + 1) rest

private def movieEdits := latticeEdits latticeGrid.length insertions

private theorem initial_eq : IntegralPolygonMoves.realize 1 latticeGrid = ShearedBandGrid.polygon := by
  decide +kernel

private theorem final_eq :
    IntegralPolygonMoves.realize 1 (IntegralPolygonMoves.endpoint latticeGrid movieEdits) = opened := by
  decide +kernel

theorem opened_movie : Steps ShearedBandGrid.polygon opened := by
  have hp : Simple (IntegralPolygonMoves.realize 1 latticeGrid) := by
    rw [initial_eq]
    exact SegmentCheck.simple_sound (by decide +kernel)
  simpa only [initial_eq,final_eq] using
    (IntegralPolygonMoves.valid (es := movieEdits) zero_lt_one hp (by decide +kernel))

end Submission.Obl.Piccirillo__shearedGridToBraidClosure.Opening
