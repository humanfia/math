-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCovered/Left29To31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left31

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left29.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left29Covered : Coverage.Covered left29Cache.liftBook left29Crossing left28Reduced left29Expanded left29Chart :=
  ⟨left29CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left30.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left30Covered : Coverage.Covered left30Cache.liftBook left30Crossing left29Reduced left30Expanded left30Chart :=
  ⟨left30CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left31.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left31Covered : Coverage.Covered left31Cache.liftBook left31Crossing left30Reduced left31Expanded left31Chart :=
  ⟨left31CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
