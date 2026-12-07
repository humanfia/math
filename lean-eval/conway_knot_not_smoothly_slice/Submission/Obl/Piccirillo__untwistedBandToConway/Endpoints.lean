import Submission.Lib.ConwayTorusBand
import Submission.Lib.KirbyRealization
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.UntwistedBand

namespace Submission.Obl.Piccirillo__untwistedBandToConway

open Submission.Lib.KirbyBands Submission.Lib.KirbyRealization
open Submission.Obl.Piccirillo__spliceFramesOfTorusBand (Vertex)

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def point4 (x y z : ℤ) (den : ℕ) : Vertex := ⟨⟨x, y, z⟩, den - 1⟩

/-- Samples in the traversal order of the four braid passes. -/
def braidCoordinates : List Vertex := [
    point4 1 0 0 1,
    point4 2 0 (-1) 1,
    point4 8 4 (-5) 4,
    point4 4 4 (-7) 4,
    point4 1 0 (-2) 1,
    point4 1 0 (-3) 1,
    point4 2 0 (-4) 1,
    point4 8 4 (-17) 4,
    point4 12 4 (-19) 4,
    point4 3 0 (-5) 1,
    point4 3 0 (-6) 1,
    point4 12 4 (-25) 4,
    point4 16 4 (-27) 4,
    point4 4 0 (-7) 1,
    point4 4 0 (-8) 1,
    point4 4 0 (-9) 1,
    point4 3 0 (-10) 1,
    point4 12 4 (-41) 4,
    point4 16 4 (-43) 4,
    point4 4 0 (-11) 1,
    point4 4 100 (-11) 1,
    point4 4 100 0 1,
    point4 4 0 0 1,
    point4 4 0 (-1) 1,
    point4 4 0 (-2) 1,
    point4 4 0 (-3) 1,
    point4 4 0 (-4) 1,
    point4 4 0 (-5) 1,
    point4 4 0 (-6) 1,
    point4 3 0 (-7) 1,
    point4 12 4 (-29) 4,
    point4 8 4 (-31) 4,
    point4 2 0 (-8) 1,
    point4 3 0 (-9) 1,
    point4 12 4 (-37) 4,
    point4 16 4 (-39) 4,
    point4 4 0 (-10) 1,
    point4 3 0 (-11) 1,
    point4 3 100 (-11) 1,
    point4 3 100 0 1,
    point4 3 0 0 1,
    point4 3 0 (-1) 1,
    point4 3 0 (-2) 1,
    point4 2 0 (-3) 1,
    point4 8 4 (-13) 4,
    point4 4 4 (-15) 4,
    point4 1 0 (-4) 1,
    point4 1 0 (-5) 1,
    point4 2 0 (-6) 1,
    point4 2 0 (-7) 1,
    point4 3 0 (-8) 1,
    point4 12 4 (-33) 4,
    point4 8 4 (-35) 4,
    point4 2 0 (-9) 1,
    point4 2 0 (-10) 1,
    point4 2 0 (-11) 1,
    point4 2 100 (-11) 1,
    point4 2 100 0 1,
    point4 2 0 0 1,
    point4 8 4 (-1) 4,
    point4 4 4 (-3) 4,
    point4 1 0 (-1) 1,
    point4 2 0 (-2) 1,
    point4 8 4 (-9) 4,
    point4 12 4 (-11) 4,
    point4 3 0 (-3) 1,
    point4 3 0 (-4) 1,
    point4 2 0 (-5) 1,
    point4 8 4 (-21) 4,
    point4 4 4 (-23) 4,
    point4 1 0 (-6) 1,
    point4 1 0 (-7) 1,
    point4 1 0 (-8) 1,
    point4 1 0 (-9) 1,
    point4 1 0 (-10) 1,
    point4 1 0 (-11) 1,
    point4 1 100 (-11) 1,
    point4 1 100 0 1]

def braidVertices : Loop := braidCoordinates.map Vertex.point

theorem braid_eq : conwayLoop = braidVertices := by decide +kernel

end Submission.Obl.Piccirillo__untwistedBandToConway
