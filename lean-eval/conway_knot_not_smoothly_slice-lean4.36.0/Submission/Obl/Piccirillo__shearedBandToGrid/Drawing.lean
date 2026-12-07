-- Adapted from LOT o059/x0206, 1098471, Submission/Obl/Piccirillo__conwayCompanionPictures/MeshKnots.lean.
import Submission.Lib.KirbyBands
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupMesh

namespace Submission.Obl.Piccirillo__shearedBandToGrid.MeshKnots

open Submission.Lib.KirbyBands

abbrev VertexRow := ℤ × ℤ × ℕ
abbrev Visit := (ℕ × ℕ × ℕ) × ((ℤ × ℕ) × (ℤ × ℕ))

def planar (s : VertexRow) : Plane := ((s.1 : ℚ)/s.2.2, (s.2.1 : ℚ)/s.2.2)
def entries : List Visit := PickupMesh.traversal.zip PickupMesh.heights

def visitHeight (useGrid : Bool) (e : Visit) : ℚ :=
  let z := if useGrid then e.2.2 else e.2.1
  (z.1 : ℚ) / z.2

def placed (p : ℕ → Plane) (i : ℕ) (z : ℚ) : Point :=
  ![(p i).1, (p i).2, z]

def lift (coords : ℕ → VertexRow) (useGrid : Bool) : Loop :=
  entries.map fun e => placed (fun i => planar (coords i)) e.1.1 (visitHeight useGrid e)

def torus := lift PickupMesh.source false
def transported := lift PickupMesh.target false
def grid := lift PickupMesh.target true

end Submission.Obl.Piccirillo__shearedBandToGrid.MeshKnots
