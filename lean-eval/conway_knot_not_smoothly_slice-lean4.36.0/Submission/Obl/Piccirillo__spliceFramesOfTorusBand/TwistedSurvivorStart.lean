-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedSurvivorStart.lean.
-- Adapted from o132/x0289, commit 27a098a, TwistedSurvivorStart.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.FastPickup.Movie
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Stage1
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Stage2
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart.Stage3

import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivor

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem piece0 : Section (state0.map Vertex.point) (state1.map Vertex.point) :=
  FastPickup.section_of_checked certificate0

theorem piece1 : Section (state1.map Vertex.point) (state2.map Vertex.point) :=
  FastPickup.section_of_checked certificate1

theorem piece2 : Section (state2.map Vertex.point) (state3.map Vertex.point) :=
  FastPickup.section_of_checked certificate2

theorem shortening : Section (Submission.Lib.AnnularClaspData.Hopf.onTwistedSide.survivor 9) (shortened.map Vertex.point) := by
  rw [TwistedSurvivor.readout]
  exact piece0 |>.comp piece1 |>.comp piece2

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart
