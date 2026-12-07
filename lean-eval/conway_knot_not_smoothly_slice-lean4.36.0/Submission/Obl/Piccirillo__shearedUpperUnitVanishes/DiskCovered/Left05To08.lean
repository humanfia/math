-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCovered/Left05To08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left08

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left05.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left05Covered : Coverage.Covered left05Cache.liftBook left05Crossing left04Reduced left05Expanded left05Chart :=
  ⟨left05CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left06.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left06Covered : Coverage.Covered left06Cache.liftBook left06Crossing left05Reduced left06Expanded left06Chart :=
  ⟨left06CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left07.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left07Covered : Coverage.Covered left07Cache.liftBook left07Crossing left06Reduced left07Expanded left07Chart :=
  ⟨left07CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left08.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left08Covered : Coverage.Covered left08Cache.liftBook left08Crossing left07Reduced left08Expanded left08Chart :=
  ⟨left08CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
