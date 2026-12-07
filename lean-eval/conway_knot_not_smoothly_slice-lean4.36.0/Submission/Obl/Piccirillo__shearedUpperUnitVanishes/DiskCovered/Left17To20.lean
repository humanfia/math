-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCovered/Left17To20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left20

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left17.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left17Covered : Coverage.Covered left17Cache.liftBook left17Crossing left16Reduced left17Expanded left17Chart :=
  ⟨left17CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left18.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left18Covered : Coverage.Covered left18Cache.liftBook left18Crossing left17Reduced left18Expanded left18Chart :=
  ⟨left18CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left19.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left19Covered : Coverage.Covered left19Cache.liftBook left19Crossing left18Reduced left19Expanded left19Chart :=
  ⟨left19CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left20.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left20Covered : Coverage.Covered left20Cache.liftBook left20Crossing left19Reduced left20Expanded left20Chart :=
  ⟨left20CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
