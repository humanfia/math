-- Adapted from LOT tree conway_knot_not_smoothly_slice, o147/x0352-grouped at a5023b4,
-- Submission/Obl/Piccirillo__conwayClaspSurvivorToUntwistedBand/BandChords.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.RankedMovie
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords.Camera
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords.Stages1To6
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords.Stages7To11

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords

set_option maxRecDepth 131072
set_option maxHeartbeats 0

/-- Lower the arcs of a cut spanning tree in crossing order, route the
complementary arcs overhead, and straighten each page to its boundary chord. -/
theorem movie : Section (UntwistedBandProjection.drawing.map Vertex.point) (chords.map Vertex.point) :=
  changeCamera
    |>.comp (RankedMovie.section_of_certificate piece1)
    |>.comp (RankedMovie.section_of_certificate piece2)
    |>.comp (RankedMovie.section_of_certificate piece3)
    |>.comp (RankedMovie.section_of_certificate piece4)
    |>.comp (RankedMovie.section_of_certificate piece5)
    |>.comp (RankedMovie.section_of_certificate piece6)
    |>.comp (RankedMovie.section_of_certificate piece7)
    |>.comp (RankedMovie.section_of_certificate piece8)
    |>.comp (RankedMovie.section_of_certificate piece9)
    |>.comp (RankedMovie.section_of_certificate piece10)
    |>.comp (RankedMovie.section_of_certificate piece11)

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords
