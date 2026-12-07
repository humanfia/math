-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCovered/Left01To04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left04

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left01.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left01Covered : Coverage.Covered left01Cache.liftBook left01Crossing emptyDisk left01Expanded left01Chart :=
  ⟨left01CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left02.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left02Covered : Coverage.Covered left02Cache.liftBook left02Crossing left01Reduced left02Expanded left02Chart :=
  ⟨left02CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left03.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left03Covered : Coverage.Covered left03Cache.liftBook left03Crossing left02Reduced left03Expanded left03Chart :=
  ⟨left03CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left04.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left04Covered : Coverage.Covered left04Cache.liftBook left04Crossing left03Reduced left04Expanded left04Chart :=
  ⟨left04CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
