-- Adapted from LOT o059/x0206, dc5b34e, Submission/Obl/Piccirillo__conwayCompanionPictures/GridSubdivision.lean.
import Submission.Obl.Piccirillo__shearedBandToGrid.MeshKnots

namespace Submission.Obl.Piccirillo__shearedBandToGrid.MeshKnots

open Submission.Lib.KirbyBands Subdivisions
open scoped Subdivisions

set_option maxHeartbeats 30000000
set_option maxRecDepth 65536

theorem grid_subdivision (hp : Simple (PickupEndpoints.gridLoop.map ScreenMotion.gridMatrix.mulVec)) :
    locus (PickupEndpoints.gridLoop.map ScreenMotion.gridMatrix.mulVec) = locus grid ∧ Simple grid := by
  apply same_polygon_rows (part := gridParts) (row := gridRows)
    (cs := gridCuts) hp
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Submission.Obl.Piccirillo__shearedBandToGrid.MeshKnots
