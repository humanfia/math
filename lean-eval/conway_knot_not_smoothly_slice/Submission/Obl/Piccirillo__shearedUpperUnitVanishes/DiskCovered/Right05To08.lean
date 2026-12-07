-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCovered/Right05To08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right08

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right05.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right05Covered : Coverage.Covered right05Cache.liftBook right05Crossing right04Reduced right05Expanded right05Chart :=
  ⟨right05CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right06.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right06Covered : Coverage.Covered right06Cache.liftBook right06Crossing right05Reduced right06Expanded right06Chart :=
  ⟨right06CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right07.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right07Covered : Coverage.Covered right07Cache.liftBook right07Crossing right06Reduced right07Expanded right07Chart :=
  ⟨right07CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right08.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right08Covered : Coverage.Covered right08Cache.liftBook right08Crossing right07Reduced right08Expanded right08Chart :=
  ⟨right08CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
