-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCovered/Left09To12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left12

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left09.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left09Covered : Coverage.Covered left09Cache.liftBook left09Crossing left08Reduced left09Expanded left09Chart :=
  ⟨left09CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left10.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left10Covered : Coverage.Covered left10Cache.liftBook left10Crossing left09Reduced left10Expanded left10Chart :=
  ⟨left10CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left11.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left11Covered : Coverage.Covered left11Cache.liftBook left11Crossing left10Reduced left11Expanded left11Chart :=
  ⟨left11CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left12.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left12Covered : Coverage.Covered left12Cache.liftBook left12Crossing left11Reduced left12Expanded left12Chart :=
  ⟨left12CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
