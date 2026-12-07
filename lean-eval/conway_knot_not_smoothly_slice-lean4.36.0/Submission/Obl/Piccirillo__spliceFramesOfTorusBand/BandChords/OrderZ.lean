-- Adapted from LOT tree conway_knot_not_smoothly_slice, o147/x0352-grouped at a5023b4,
-- Submission/Obl/Piccirillo__conwayClaspSurvivorToUntwistedBand/BandChords/OrderZ.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords.Vertices
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerCertificates

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords

set_option maxRecDepth 131072
set_option maxHeartbeats 0

private def nodeZ_0_26 : RankedMovie.Lookup := (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf v284) (.branch 2 (.leaf v436) (.leaf v438))) (.branch 4 (.leaf v330) (.branch 5 (.leaf v278) (.leaf v348)))) (.branch 9 (.branch 7 (.leaf v354) (.branch 8 (.leaf v398) (.leaf v204))) (.branch 11 (.branch 10 (.leaf v430) (.leaf v402)) (.branch 12 (.leaf v262) (.leaf v52))))) (.branch 19 (.branch 16 (.branch 14 (.leaf v72) (.branch 15 (.leaf v44) (.leaf v6))) (.branch 17 (.leaf v28) (.branch 18 (.leaf v40) (.leaf v59)))) (.branch 22 (.branch 20 (.leaf v42) (.branch 21 (.leaf v60) (.leaf v41))) (.branch 24 (.branch 23 (.leaf v27) (.leaf v61)) (.branch 25 (.leaf v62) (.leaf v70))))))

private def nodeZ_26_52 : RankedMovie.Lookup := (.branch 39 (.branch 32 (.branch 29 (.branch 27 (.leaf v69) (.branch 28 (.leaf v63) (.leaf v64))) (.branch 30 (.leaf v68) (.branch 31 (.leaf v58) (.leaf v5)))) (.branch 35 (.branch 33 (.leaf v23) (.branch 34 (.leaf v15) (.leaf v56))) (.branch 37 (.branch 36 (.leaf v50) (.leaf v341)) (.branch 38 (.leaf v132) (.leaf v383))))) (.branch 45 (.branch 42 (.branch 40 (.leaf v138) (.branch 41 (.leaf v399) (.leaf v143))) (.branch 43 (.leaf v285) (.branch 44 (.leaf v437) (.leaf v156)))) (.branch 48 (.branch 46 (.leaf v377) (.branch 47 (.leaf v439) (.leaf v417))) (.branch 50 (.branch 49 (.leaf v403) (.leaf v361)) (.branch 51 (.leaf v259) (.leaf v349))))))

private def nodeZ_0_52 : RankedMovie.Lookup := (.branch 26 nodeZ_0_26 nodeZ_26_52)

def axisZ : RankedMovie.Axis 2 :=
  ⟨52, nodeZ_0_52, by decide +kernel⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords
