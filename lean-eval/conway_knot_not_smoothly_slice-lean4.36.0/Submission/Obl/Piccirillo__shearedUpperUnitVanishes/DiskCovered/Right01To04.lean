-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCovered/Right01To04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right04

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right01.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right01Covered : Coverage.Covered right01Cache.liftBook right01Crossing emptyDisk right01Expanded right01Chart :=
  ⟨right01CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right02.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right02Covered : Coverage.Covered right02Cache.liftBook right02Crossing right01Reduced right02Expanded right02Chart :=
  ⟨right02CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right03.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right03Covered : Coverage.Covered right03Cache.liftBook right03Crossing right02Reduced right03Expanded right03Chart :=
  ⟨right03CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right04.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right04Covered : Coverage.Covered right04Cache.liftBook right04Crossing right03Reduced right04Expanded right04Chart :=
  ⟨right04CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
