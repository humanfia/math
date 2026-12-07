-- Adapted from LOT tree conway_knot_not_smoothly_slice, o147/x0352-grouped at a5023b4,
-- Submission/Obl/Piccirillo__conwayClaspSurvivorToUntwistedBand/SurvivorChords/Marks4.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.SurvivorChords.Chart

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.SurvivorChords

set_option maxRecDepth 131072
set_option maxHeartbeats 0

open scoped RankedMovie

def r360 : RankedMovie.Mark chart := ⟨⟨v360,163,6,11⟩, by decide +kernel⟩

def r361 : RankedMovie.Mark chart := ⟨⟨v361,163,6,60⟩, by decide +kernel⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.SurvivorChords
