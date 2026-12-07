-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedBandProjection.lean.
-- Adapted from o132/x0289, commit 27a098a, TwistedBandProjection.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.FastPickup.Movie
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjection.Stage1
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjection.Stage6
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjection.Stage11
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjection.Stage16
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjection.Stage21

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjection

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

theorem piece5 : Section (state5.map Vertex.point) (state6.map Vertex.point) :=
  FastPickup.section_of_checked certificate5

theorem piece6 : Section (state6.map Vertex.point) (state7.map Vertex.point) :=
  FastPickup.section_of_checked certificate6

theorem piece7 : Section (state7.map Vertex.point) (state8.map Vertex.point) :=
  FastPickup.section_of_checked certificate7

theorem piece8 : Section (state8.map Vertex.point) (state9.map Vertex.point) :=
  FastPickup.section_of_checked certificate8

theorem piece9 : Section (state9.map Vertex.point) (state10.map Vertex.point) :=
  FastPickup.section_of_checked certificate9

theorem piece10 : Section (state10.map Vertex.point) (state11.map Vertex.point) :=
  FastPickup.section_of_checked certificate10

theorem piece11 : Section (state11.map Vertex.point) (state12.map Vertex.point) :=
  FastPickup.section_of_checked certificate11

theorem piece12 : Section (state12.map Vertex.point) (state13.map Vertex.point) :=
  FastPickup.section_of_checked certificate12

theorem piece13 : Section (state13.map Vertex.point) (state14.map Vertex.point) :=
  FastPickup.section_of_checked certificate13

theorem piece14 : Section (state14.map Vertex.point) (state15.map Vertex.point) :=
  FastPickup.section_of_checked certificate14

theorem piece15 : Section (state15.map Vertex.point) (state16.map Vertex.point) :=
  FastPickup.section_of_checked certificate15

theorem piece16 : Section (state16.map Vertex.point) (state17.map Vertex.point) :=
  FastPickup.section_of_checked certificate16

theorem piece17 : Section (state17.map Vertex.point) (state18.map Vertex.point) :=
  FastPickup.section_of_checked certificate17

theorem piece18 : Section (state18.map Vertex.point) (state19.map Vertex.point) :=
  FastPickup.section_of_checked certificate18

theorem piece19 : Section (state19.map Vertex.point) (state20.map Vertex.point) :=
  FastPickup.section_of_checked certificate19

theorem piece20 : Section (state20.map Vertex.point) (state21.map Vertex.point) :=
  FastPickup.section_of_checked certificate20

theorem piece21 : Section (state21.map Vertex.point) (state22.map Vertex.point) :=
  FastPickup.section_of_checked certificate21

theorem movie : Section (TwistedBandStart.shortened.map Vertex.point) (drawing.map Vertex.point) := by
  exact piece0 |>.comp piece1 |>.comp piece2 |>.comp piece3 |>.comp piece4 |>.comp piece5 |>.comp piece6 |>.comp piece7 |>.comp piece8 |>.comp piece9 |>.comp piece10 |>.comp piece11 |>.comp piece12 |>.comp piece13 |>.comp piece14 |>.comp piece15 |>.comp piece16 |>.comp piece17 |>.comp piece18 |>.comp piece19 |>.comp piece20 |>.comp piece21

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjection
