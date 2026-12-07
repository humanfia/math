-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at b424ae5,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedSurvivorProjectionNormalization/Heights.lean (mesh motion from o148/x0353 at 5a09484).
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.MeshMotion
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.CheckedMesh.Verified

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorProjectionNormalization

open Submission.Lib.KirbyBands Submission.Lib.KirbyPictures
open CheckedMesh MeshCertificate MeshMotion

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def marks : List Mark := circuit.zipWith (fun c e => ⟨c.1,e.1,e.2⟩) (lifted.zip flat)

/-- The horizontal projection is constant throughout the motion. Distinct
half-open mesh edges can meet only at a common starting vertex. At each
double point its two heights keep their strict order. -/
theorem heightFacts :
    Motion (fun _ : Fin 1 => lifted.map Vertex.point) (fun _ => flat.map Vertex.point) ∧
      Simple (lifted.map Vertex.point) ∧ Simple (flat.map Vertex.point) := by
  have sites : marks.map Mark.site = circuit.map Prod.fst := by decide +kernel
  have lo : marks.map Mark.first = lifted := by decide +kernel
  have hi : marks.map Mark.last = flat := by decide +kernel
  have corners : squareCorners SurvivorLayout.points 418 419 420 421 := by
    unfold squareCorners
    decide +kernel
  have h := height_motion whole.boundary (fun f hf => (whole.areas hf).1)
    (square_bound corners) marks (by decide +kernel) (by decide +kernel)
    (faces_of_sites sites (edgeTests_sound edge_witnesses)) (by decide +kernel)
    (different_edges (by decide +kernel)) (ordered_heights (by decide +kernel))
  rw [← lo,← hi]
  simpa only [List.map_map,Function.comp_def] using h

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorProjectionNormalization
