-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCovered/Right25To28.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right28

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right25.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right25Covered : Coverage.Covered right25Cache.liftBook right25Crossing right24Reduced right25Expanded right25Chart :=
  ⟨right25CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right26.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right26Covered : Coverage.Covered right26Cache.liftBook right26Crossing right25Reduced right26Expanded right26Chart :=
  ⟨right26CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right27.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right27Covered : Coverage.Covered right27Cache.liftBook right27Crossing right26Reduced right27Expanded right27Chart :=
  ⟨right27CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right28.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right28Covered : Coverage.Covered right28Cache.liftBook right28Crossing right27Reduced right28Expanded right28Chart :=
  ⟨right28CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
