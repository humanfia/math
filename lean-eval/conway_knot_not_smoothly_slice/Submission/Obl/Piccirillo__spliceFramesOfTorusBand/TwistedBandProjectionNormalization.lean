-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at f58a1ba,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedBandProjectionNormalization.lean.
-- Normalization data from o132/x0289 at d469aa0.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjectionNormalization.Subdivision
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerAlignment
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.MotionSections
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjectionNormalization.Heights

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjectionNormalization

open Submission.Lib.KirbyBands (Simple)

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def coordinateRows : List AffineKnotMovie.Row := [
  ⟨0,2,1187,-727,0⟩,
  ⟨1,2,1187,-1004,0⟩,
  ⟨1,2,1,1,0⟩,
  ⟨2,1,1,-1,0⟩,
  ⟨1,2,1,1,0⟩,
  ⟨1,2,1,1,0⟩,
  ⟨2,1,1,-1,0⟩,
  ⟨1,2,1,1,0⟩,
  ⟨0,2,(7001000000000000/23813628990253042643),0,(7824071497253042643/47627257980506085286)⟩,
  ⟨1,2,(1000000000000/3412684446265437),0,(17271943623199/325017566310994)⟩]

private def camera : Fin 3 → IntegerAlignment.IntegerForm := ![
  ⟨⟨16620374000000000000, 0, -10179454000000000000⟩, 7824071497253042643, 47627257980506085285⟩,
  ⟨⟨0, -2374000000000000, 2008000000000000⟩, 362710816087179, 6825368892530873⟩,
  ⟨⟨0, 0, -1⟩, 0, 0⟩]

theorem aligned : AffineKnotMovie.run (enriched.map Vertex.point) coordinateRows =
    (lifted.map Vertex.point).reverse := by
  rw [← List.map_reverse]
  exact IntegerAlignment.run_eq coordinateRows camera (by decide +kernel) (by decide +kernel)

theorem normalization (h : Simple (TwistedBandProjection.drawing.map Vertex.point)) :
    Section (TwistedBandProjection.drawing.map Vertex.point) (flat.map Vertex.point) := by
  have first := prepare_motion (r := lifted.map Vertex.point) subdivision h coordinateRows
    (by decide +kernel) true aligned heightFacts.2.1
  exact first |>.comp (section_of_ordinary heightFacts.2.1 (LinearMotion.steps_of_motion heightFacts.2.1 heightFacts.2.2 heightFacts.1))

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjectionNormalization
