-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCovered/Right13To16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right16

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right13.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right13Covered : Coverage.Covered right13Cache.liftBook right13Crossing right12Reduced right13Expanded right13Chart :=
  ⟨right13CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right14.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right14Covered : Coverage.Covered right14Cache.liftBook right14Crossing right13Reduced right14Expanded right14Chart :=
  ⟨right14CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right15.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right15Covered : Coverage.Covered right15Cache.liftBook right15Crossing right14Reduced right15Expanded right15Chart :=
  ⟨right15CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right16.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right16Covered : Coverage.Covered right16Cache.liftBook right16Crossing right15Reduced right16Expanded right16Chart :=
  ⟨right16CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
