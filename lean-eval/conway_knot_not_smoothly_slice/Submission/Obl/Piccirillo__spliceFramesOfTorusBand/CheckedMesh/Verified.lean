-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at b424ae5,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/CheckedMesh/Verified.lean (mesh motion from o148/x0353 at 5a09484).
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.CheckedMesh.Mesh

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.CheckedMesh

open MeshCertificate Submission.Lib.KirbyBands

set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem edge_witnesses : edgeTests whole.faces (circuit.zip (circuit.rotate 1)) witnesses = true := by
  decide +kernel

/-- The common knot follows mesh edges. Both realizations use the same height
at each encounter in the cyclic traversal. -/
theorem between_layouts (h : Simple (circuit.map (lifted SurvivorLayout.points)))
    (k : Simple (circuit.map (lifted BandLayout.points))) :
    Relation.ReflTransGen (fun p q => IsotopyStep p q ∅ ∧ Simple q)
      (circuit.map (lifted SurvivorLayout.points)) (circuit.map (lifted BandLayout.points)) := by
  apply path whole (a := 418) (b := 419) (c := 420) (d := 421) rfl
    (by unfold squareCorners; decide +kernel) (by unfold squareCorners; decide +kernel)
    circuit witnesses edge_witnesses h k

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.CheckedMesh
