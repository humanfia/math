-- Adapted from LOT o059/x0206, dc5b34e, Submission/Obl/Piccirillo__conwayCompanionPictures/TorusSubdivision.lean.
import Submission.Obl.Piccirillo__shearedBandToGrid.MeshKnots

namespace Submission.Obl.Piccirillo__shearedBandToGrid.MeshKnots

open Submission.Lib.KirbyBands Subdivisions
open scoped Subdivisions

set_option maxHeartbeats 30000000
set_option maxRecDepth 65536

theorem torus_subdivision (hp : Simple (PickupEndpoints.torusLoop.map ScreenMotion.torusMatrix.mulVec)) :
    locus (PickupEndpoints.torusLoop.map ScreenMotion.torusMatrix.mulVec) = locus torus ∧ Simple torus := by
  apply same_polygon_rows (part := torusParts) (row := torusRows)
    (cs := torusCuts) hp
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Submission.Obl.Piccirillo__shearedBandToGrid.MeshKnots
