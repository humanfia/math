-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCovered/Left21To24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Left24

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left21.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left21Covered : Coverage.Covered left21Cache.liftBook left21Crossing left20Reduced left21Expanded left21Chart :=
  ⟨left21CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left22.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left22Covered : Coverage.Covered left22Cache.liftBook left22Crossing left21Reduced left22Expanded left22Chart :=
  ⟨left22CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left23.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left23Covered : Coverage.Covered left23Cache.liftBook left23Crossing left22Reduced left23Expanded left23Chart :=
  ⟨left23CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Left24.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem left24Covered : Coverage.Covered left24Cache.liftBook left24Crossing left23Reduced left24Expanded left24Chart :=
  ⟨left24CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
