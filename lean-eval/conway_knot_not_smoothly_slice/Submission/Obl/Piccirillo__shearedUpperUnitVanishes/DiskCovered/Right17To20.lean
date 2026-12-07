-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCovered/Right17To20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right20

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right17.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right17Covered : Coverage.Covered right17Cache.liftBook right17Crossing right16Reduced right17Expanded right17Chart :=
  ⟨right17CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right18.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right18Covered : Coverage.Covered right18Cache.liftBook right18Crossing right17Reduced right18Expanded right18Chart :=
  ⟨right18CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right19.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right19Covered : Coverage.Covered right19Cache.liftBook right19Crossing right18Reduced right19Expanded right19Chart :=
  ⟨right19CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right20.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right20Covered : Coverage.Covered right20Cache.liftBook right20Crossing right19Reduced right20Expanded right20Chart :=
  ⟨right20CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
