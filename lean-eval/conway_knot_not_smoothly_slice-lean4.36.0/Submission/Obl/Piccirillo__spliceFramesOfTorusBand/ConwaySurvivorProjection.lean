-- Adapted from LOT tree conway_knot_not_smoothly_slice, o147/x0352-grouped at a5023b4,
-- Submission/Obl/Piccirillo__conwayClaspSurvivorToUntwistedBand/ConwaySurvivorProjection.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.RankedMovie
-- Adapted from the o132/x0289 pickup certificate at 878a6ad.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.ConwaySurvivor
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.ConwaySurvivorProjection.Stages1To14
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.ConwaySurvivorProjection.Stages15To28
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.ConwaySurvivorProjection.Stages29To42
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.ConwaySurvivorProjection.Stages43To56
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.ConwaySurvivorProjection.Stages57To70
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.ConwaySurvivorProjection.Stages71To83

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.ConwaySurvivorProjection

set_option maxRecDepth 131072
set_option maxHeartbeats 0

/-- The Conway-side pickup sequence ends at the specified projection drawing. -/
theorem movie : Section (ConwaySurvivor.shortened.map Vertex.point) (drawing.map Vertex.point) := by
  have initial : frame0.map RankedMovie.Mark.vertex = ConwaySurvivor.shortened := by decide +kernel
  rw [← initial]
  exact (RankedMovie.section_of_certificate piece1)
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
    |>.comp (RankedMovie.section_of_certificate piece12)
    |>.comp (RankedMovie.section_of_certificate piece13)
    |>.comp (RankedMovie.section_of_certificate piece14)
    |>.comp (RankedMovie.section_of_certificate piece15)
    |>.comp (RankedMovie.section_of_certificate piece16)
    |>.comp (RankedMovie.section_of_certificate piece17)
    |>.comp (RankedMovie.section_of_certificate piece18)
    |>.comp (RankedMovie.section_of_certificate piece19)
    |>.comp (RankedMovie.section_of_certificate piece20)
    |>.comp (RankedMovie.section_of_certificate piece21)
    |>.comp (RankedMovie.section_of_certificate piece22)
    |>.comp (RankedMovie.section_of_certificate piece23)
    |>.comp (RankedMovie.section_of_certificate piece24)
    |>.comp (RankedMovie.section_of_certificate piece25)
    |>.comp (RankedMovie.section_of_certificate piece26)
    |>.comp (RankedMovie.section_of_certificate piece27)
    |>.comp (RankedMovie.section_of_certificate piece28)
    |>.comp (RankedMovie.section_of_certificate piece29)
    |>.comp (RankedMovie.section_of_certificate piece30)
    |>.comp (RankedMovie.section_of_certificate piece31)
    |>.comp (RankedMovie.section_of_certificate piece32)
    |>.comp (RankedMovie.section_of_certificate piece33)
    |>.comp (RankedMovie.section_of_certificate piece34)
    |>.comp (RankedMovie.section_of_certificate piece35)
    |>.comp (RankedMovie.section_of_certificate piece36)
    |>.comp (RankedMovie.section_of_certificate piece37)
    |>.comp (RankedMovie.section_of_certificate piece38)
    |>.comp (RankedMovie.section_of_certificate piece39)
    |>.comp (RankedMovie.section_of_certificate piece40)
    |>.comp (RankedMovie.section_of_certificate piece41)
    |>.comp (RankedMovie.section_of_certificate piece42)
    |>.comp (RankedMovie.section_of_certificate piece43)
    |>.comp (RankedMovie.section_of_certificate piece44)
    |>.comp (RankedMovie.section_of_certificate piece45)
    |>.comp (RankedMovie.section_of_certificate piece46)
    |>.comp (RankedMovie.section_of_certificate piece47)
    |>.comp (RankedMovie.section_of_certificate piece48)
    |>.comp (RankedMovie.section_of_certificate piece49)
    |>.comp (RankedMovie.section_of_certificate piece50)
    |>.comp (RankedMovie.section_of_certificate piece51)
    |>.comp (RankedMovie.section_of_certificate piece52)
    |>.comp (RankedMovie.section_of_certificate piece53)
    |>.comp (RankedMovie.section_of_certificate piece54)
    |>.comp (RankedMovie.section_of_certificate piece55)
    |>.comp (RankedMovie.section_of_certificate piece56)
    |>.comp (RankedMovie.section_of_certificate piece57)
    |>.comp (RankedMovie.section_of_certificate piece58)
    |>.comp (RankedMovie.section_of_certificate piece59)
    |>.comp (RankedMovie.section_of_certificate piece60)
    |>.comp (RankedMovie.section_of_certificate piece61)
    |>.comp (RankedMovie.section_of_certificate piece62)
    |>.comp (RankedMovie.section_of_certificate piece63)
    |>.comp (RankedMovie.section_of_certificate piece64)
    |>.comp (RankedMovie.section_of_certificate piece65)
    |>.comp (RankedMovie.section_of_certificate piece66)
    |>.comp (RankedMovie.section_of_certificate piece67)
    |>.comp (RankedMovie.section_of_certificate piece68)
    |>.comp (RankedMovie.section_of_certificate piece69)
    |>.comp (RankedMovie.section_of_certificate piece70)
    |>.comp (RankedMovie.section_of_certificate piece71)
    |>.comp (RankedMovie.section_of_certificate piece72)
    |>.comp (RankedMovie.section_of_certificate piece73)
    |>.comp (RankedMovie.section_of_certificate piece74)
    |>.comp (RankedMovie.section_of_certificate piece75)
    |>.comp (RankedMovie.section_of_certificate piece76)
    |>.comp (RankedMovie.section_of_certificate piece77)
    |>.comp (RankedMovie.section_of_certificate piece78)
    |>.comp (RankedMovie.section_of_certificate piece79)
    |>.comp (RankedMovie.section_of_certificate piece80)
    |>.comp (RankedMovie.section_of_certificate piece81)
    |>.comp (RankedMovie.section_of_certificate piece82)
    |>.comp (RankedMovie.section_of_certificate piece83)

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.ConwaySurvivorProjection
