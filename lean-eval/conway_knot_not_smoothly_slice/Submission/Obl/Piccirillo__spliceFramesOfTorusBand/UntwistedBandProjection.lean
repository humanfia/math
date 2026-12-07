import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.UntwistedBandProjection.Drawing
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.UntwistedBandProjection.Stage6

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.UntwistedBandProjection

set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- The checked spatial moves leading to the common signed diagram. -/
theorem movie : Section (UntwistedBand.shortened.map Vertex.point) (drawing.map Vertex.point) := by
  rw [← show frame28 = drawing from by decide +kernel]
  exact piece1 |>.comp piece2 |>.comp piece3 |>.comp piece4 |>.comp piece5 |>.comp piece6 |>.comp piece7 |>.comp piece8 |>.comp piece9 |>.comp piece10 |>.comp piece11 |>.comp piece12 |>.comp piece13 |>.comp piece14 |>.comp piece15 |>.comp piece16 |>.comp piece17 |>.comp piece18 |>.comp piece19 |>.comp piece20 |>.comp piece21 |>.comp piece22 |>.comp piece23 |>.comp piece24 |>.comp piece25 |>.comp piece26 |>.comp piece27 |>.comp piece28

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.UntwistedBandProjection
