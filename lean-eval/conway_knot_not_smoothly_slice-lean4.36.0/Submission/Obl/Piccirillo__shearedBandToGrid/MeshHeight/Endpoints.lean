import Submission.Obl.Piccirillo__shearedBandToGrid.CoordinateChecks
import Submission.Obl.Piccirillo__shearedBandToGrid.MeshHeight.Data
import Submission.Obl.Piccirillo__shearedBandToGrid.Drawing

namespace Submission.Obl.Piccirillo__shearedBandToGrid.MeshHeight

open MeshKnots

private def rowCoords (r : HeightChecks.Row) (b : Bool) : CoordinateChecks.Fractions :=
  ![(r.x, r.den), (r.y, r.den), ((if b then r.z₁ else r.z₀), r.den)]

private def visitCoords (e : Visit) (b : Bool) : CoordinateChecks.Fractions :=
  let s := PickupMesh.target e.1.1
  ![(s.1, s.2.2), (s.2.1, s.2.2), (if b then e.2.2 else e.2.1)]

private theorem rowCoords_point (r : HeightChecks.Row) (b : Bool) :
    CoordinateChecks.point (rowCoords r b) = r.point b := by
  funext i
  fin_cases i <;> rfl

private theorem visitCoords_point (e : Visit) (b : Bool) :
    CoordinateChecks.point (visitCoords e b) =
      placed (fun i => planar (PickupMesh.target i)) e.1.1 (visitHeight b e) := by
  cases b <;> funext i <;> fin_cases i <;> rfl

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- Identify the common-denominator height table with the two lists of mesh
visits by comparing integer cross-products at each vertex. -/
theorem endpoint_identification (b : Bool) :
    (List.ofFn fun i => (vertex i).point b) = lift PickupMesh.target b := by
  have rows : (List.ofFn fun i => rowCoords (vertex i) b).isEqv
      (entries.map fun e => visitCoords e b) CoordinateChecks.same = true := by
    cases b <;> decide +kernel
  simpa only [List.map_ofFn, List.map_map, Function.comp_def, rowCoords_point,
    visitCoords_point, lift] using CoordinateChecks.mapped rows

end Submission.Obl.Piccirillo__shearedBandToGrid.MeshHeight
