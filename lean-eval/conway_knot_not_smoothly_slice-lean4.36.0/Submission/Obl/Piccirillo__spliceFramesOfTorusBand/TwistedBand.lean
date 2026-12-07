-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedBand.lean.
-- Adapted from o132/x0289, commit 27a098a, TwistedBand.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerGeometry
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBand.Vertices
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandCoordinates

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBand

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem readout : Submission.Lib.ConwayTorusBand.knot 1 = vertices.map Vertex.point := by
  apply BandCoordinates.knot_eq_of_agreement
  unfold BandCoordinates.coordinateAgreement
  decide +kernel

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBand
