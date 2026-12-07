-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCovered/Right21To24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right24

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right21.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right21Covered : Coverage.Covered right21Cache.liftBook right21Crossing right20Reduced right21Expanded right21Chart :=
  ⟨right21CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right22.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right22Covered : Coverage.Covered right22Cache.liftBook right22Crossing right21Reduced right22Expanded right22Chart :=
  ⟨right22CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right23.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right23Covered : Coverage.Covered right23Cache.liftBook right23Crossing right22Reduced right23Expanded right23Chart :=
  ⟨right23CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right24.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right24Covered : Coverage.Covered right24Cache.liftBook right24Crossing right23Reduced right24Expanded right24Chart :=
  ⟨right24CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
