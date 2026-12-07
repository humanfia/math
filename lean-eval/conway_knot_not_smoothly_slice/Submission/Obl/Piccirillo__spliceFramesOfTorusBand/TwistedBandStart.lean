-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedBandStart.lean.
-- Adapted from o132/x0289, commit 27a098a, TwistedBandStart.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.FastPickup.Movie
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Stage1
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Stage2
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Stage3
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Stage4
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Stage5

import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBand

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem piece0 : Section (state0.map Vertex.point) (state1.map Vertex.point) :=
  FastPickup.section_of_checked certificate0

theorem piece1 : Section (state1.map Vertex.point) (state2.map Vertex.point) :=
  FastPickup.section_of_checked certificate1

theorem piece2 : Section (state2.map Vertex.point) (state3.map Vertex.point) :=
  FastPickup.section_of_checked certificate2

theorem piece3 : Section (state3.map Vertex.point) (state4.map Vertex.point) :=
  FastPickup.section_of_checked certificate3

theorem piece4 : Section (state4.map Vertex.point) (state5.map Vertex.point) :=
  FastPickup.section_of_checked certificate4

theorem shortening : Section (Submission.Lib.ConwayTorusBand.knot 1) (shortened.map Vertex.point) := by
  rw [TwistedBand.readout]
  exact piece0 |>.comp piece1 |>.comp piece2 |>.comp piece3 |>.comp piece4

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart
