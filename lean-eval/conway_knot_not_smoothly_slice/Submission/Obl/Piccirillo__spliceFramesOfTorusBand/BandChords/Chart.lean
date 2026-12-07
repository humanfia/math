-- Adapted from LOT tree conway_knot_not_smoothly_slice, o147/x0352-grouped at a5023b4,
-- Submission/Obl/Piccirillo__conwayClaspSurvivorToUntwistedBand/BandChords/Chart.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords.OrderX
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords.OrderY
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords.OrderZ
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerCertificates

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def chart : RankedMovie.Chart
  | 0 => axisX
  | 1 => axisY
  | 2 => axisZ

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords
