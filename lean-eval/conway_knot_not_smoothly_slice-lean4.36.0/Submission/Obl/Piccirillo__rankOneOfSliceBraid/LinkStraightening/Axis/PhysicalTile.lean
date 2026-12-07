-- Adapted from this LOT tree, o154 at 3c63de7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PhysicalTile.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TileBodies
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TriangleTile

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts

open Set Geometry LeanEval.KnotTheory TileExchange
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

/-- An actual polygon of a coarse triangle, in its original ambient affine plane. -/
noncomputable def physicalTile (t : D.Tile) : TileExchange.Tile :=
  (faceChart t.1).jordanTile t.2.val ((D.disks t.1).jordan _ t.2.property)

theorem physicalTile_rim (t : D.Tile) : (D.physicalTile t).rim = D.tileRim t := rfl
theorem physicalTile_body (t : D.Tile) : (D.physicalTile t).body = D.tileBody t := rfl

/-- The two tile sides incident to a glued seam use its actual closed and open
subintervals. Thus a setwise tile-intersection computation suffices for assembly. -/
theorem physicalTile_seam_side (e : CoarseEdge K) (j : D.EdgeGap e) (u : e.Page) :
    (D.physicalTile (D.seamTile e j u)).HasSide (D.closedSeam e j) (D.seam e j) :=
  (faceChart u.val).jordanTile_side _ _ e.line_injective ((D.edgeOrder e).increasing j)
    (D.closedSeam_on_tile e j u)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts
