-- Adapted from LOT o059/x0206, 1098471, Submission/Obl/Piccirillo__conwayCompanionPictures/PickupPaths.lean.
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes.GridPath
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes.TorusPath
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupEndpoints
import Submission.Obl.Piccirillo__shearedBandToGrid.CoordinateChecks
import Submission.Lib.ShearedBandGrid
import Submission.Lib.ConwayTorusBandChecks

namespace Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes

open Submission.Lib Submission.Lib.KirbyBands

set_option maxHeartbeats 25000000
set_option maxRecDepth 65536

theorem torus_origin : ConwayTorusBand.knot 1 = Torus.diagram Torus.frame0 := by
  rw [ConwayTorusBandChecks.library_knot]
  exact CoordinateChecks.rational_lattice _ Torus.denominator (Torus.frame0.map Torus.vertex)
    (by decide +kernel)

theorem grid_origin : ShearedBandGrid.polygon = Grid.diagram Grid.frame0 :=
  CoordinateChecks.rational_lattice _ Grid.denominator (Grid.frame0.map Grid.vertex)
    (by decide +kernel)

theorem torus_finish : Torus.diagram Torus.frame40 = PickupEndpoints.torusLoop :=
  CoordinateChecks.lattice_lattice Torus.denominator PickupEndpoints.torusDenominator
    (Torus.frame40.map Torus.vertex) PickupEndpoints.torusVertices (by decide +kernel)

theorem grid_finish : Grid.diagram Grid.frame61 = PickupEndpoints.gridLoop :=
  CoordinateChecks.lattice_lattice Grid.denominator PickupEndpoints.gridDenominator
    (Grid.frame61.map Grid.vertex) PickupEndpoints.gridVertices (by decide +kernel)

theorem grid_simple : Simple ShearedBandGrid.polygon :=
  KirbyEarChecks.SegmentCheck.simple_sound (by decide +kernel)

/-- The sheared torus polygon reaches the 53-vertex rational drawing. -/
theorem torus_path : IntegralPolygonMoves.Path (ConwayTorusBand.knot 1) PickupEndpoints.torusLoop := by
  rw [torus_origin, ← torus_finish]
  exact Torus.all_moves (torus_origin ▸ ConwayTorusBandChecks.library_twisted_simple)

theorem grid_endpoint_simple : Simple PickupEndpoints.gridLoop := by
  rw [←grid_finish]
  have hp := grid_origin ▸ grid_simple
  exact simple_at_end hp (Grid.all_moves hp)

/-- The 103-vertex rational drawing reaches the prescribed 19-mark grid. -/
theorem grid_path : IntegralPolygonMoves.Path PickupEndpoints.gridLoop ShearedBandGrid.polygon := by
  rw [grid_origin, ← grid_finish]
  have hp := grid_origin ▸ grid_simple
  exact reverse_path hp (Grid.all_moves hp)

end Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes
