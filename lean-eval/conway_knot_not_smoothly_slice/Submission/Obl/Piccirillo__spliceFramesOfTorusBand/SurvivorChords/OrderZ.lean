-- Adapted from LOT tree conway_knot_not_smoothly_slice, o147/x0352-grouped at a5023b4,
-- Submission/Obl/Piccirillo__conwayClaspSurvivorToUntwistedBand/SurvivorChords/OrderZ.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.SurvivorChords.Vertices
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerCertificates

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.SurvivorChords

set_option maxRecDepth 131072
set_option maxHeartbeats 0

private def nodeZ_0_30 : RankedMovie.Lookup := (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf v320) (.branch 2 (.leaf v284) (.leaf v340))) (.branch 5 (.branch 4 (.leaf v350) (.leaf v352)) (.branch 6 (.leaf v330) (.leaf v346)))) (.branch 11 (.branch 9 (.branch 8 (.leaf v222) (.leaf v358)) (.branch 10 (.leaf v310) (.leaf v336))) (.branch 13 (.branch 12 (.leaf v360) (.leaf v95)) (.branch 14 (.leaf v43) (.leaf v47))))) (.branch 22 (.branch 18 (.branch 16 (.leaf v57) (.branch 17 (.leaf v63) (.leaf v91))) (.branch 20 (.branch 19 (.leaf v90) (.leaf v33)) (.branch 21 (.leaf v31) (.leaf v21)))) (.branch 26 (.branch 24 (.branch 23 (.leaf v20) (.leaf v82)) (.branch 25 (.leaf v79) (.leaf v80))) (.branch 28 (.branch 27 (.leaf v45) (.leaf v44)) (.branch 29 (.leaf v83) (.leaf v97))))))

private def nodeZ_30_61 : RankedMovie.Lookup := (.branch 45 (.branch 37 (.branch 33 (.branch 31 (.leaf v78) (.branch 32 (.leaf v81) (.leaf v96))) (.branch 35 (.branch 34 (.leaf v76) (.leaf v98)) (.branch 36 (.leaf v88) (.leaf v99)))) (.branch 41 (.branch 39 (.branch 38 (.leaf v89) (.leaf v75)) (.branch 40 (.leaf v60) (.leaf v39))) (.branch 43 (.branch 42 (.leaf v77) (.leaf v53)) (.branch 44 (.leaf v87) (.leaf v101))))) (.branch 53 (.branch 49 (.branch 47 (.branch 46 (.leaf v347) (.leaf v169)) (.branch 48 (.leaf v223) (.leaf v175))) (.branch 51 (.branch 50 (.leaf v321) (.leaf v181)) (.branch 52 (.leaf v297) (.leaf v359)))) (.branch 57 (.branch 55 (.branch 54 (.leaf v190) (.leaf v311)) (.branch 56 (.leaf v217) (.leaf v343))) (.branch 59 (.branch 58 (.leaf v351) (.leaf v353)) (.branch 60 (.leaf v255) (.leaf v361))))))

def axisZ : RankedMovie.Axis 2 :=
  ⟨61, (.branch 30 nodeZ_0_30 nodeZ_30_61), by decide +kernel⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.SurvivorChords
