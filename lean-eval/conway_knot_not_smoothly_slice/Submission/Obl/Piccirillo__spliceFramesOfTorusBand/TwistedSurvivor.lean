-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedSurvivor.lean.
-- Adapted from o132/x0289, commit 27a098a, TwistedSurvivor.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerGeometry
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivor.Vertices
import Submission.Lib.AnnularClaspData.Disks

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivor

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem readout : Submission.Lib.AnnularClaspData.Hopf.onTwistedSide.survivor 9 = vertices.map Vertex.point := by
  decide +kernel

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivor
