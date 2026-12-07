-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCovered/Left14To16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left16

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left14.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left14Covered : Coverage.Covered left14Cache.liftBook left14Crossing left13Reduced left14Expanded left14Chart :=
  ⟨left14CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left15.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left15Covered : Coverage.Covered left15Cache.liftBook left15Crossing left14Reduced left15Expanded left15Chart :=
  ⟨left15CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left16.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left16Covered : Coverage.Covered left16Cache.liftBook left16Crossing left15Reduced left16Expanded left16Chart :=
  ⟨left16CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
