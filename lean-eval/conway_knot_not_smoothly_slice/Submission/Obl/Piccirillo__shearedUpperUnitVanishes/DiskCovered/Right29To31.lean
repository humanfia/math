-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCovered/Right29To31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right31

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right29.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right29Covered : Coverage.Covered right29Cache.liftBook right29Crossing right28Reduced right29Expanded right29Chart :=
  ⟨right29CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right30.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right30Covered : Coverage.Covered right30Cache.liftBook right30Crossing right29Reduced right30Expanded right30Chart :=
  ⟨right30CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right31.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right31Covered : Coverage.Covered right31Cache.liftBook right31Crossing right30Reduced right31Expanded right31Chart :=
  ⟨right31CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
