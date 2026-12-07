-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCovered/Right09To12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRowChecks.Right12

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right09.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right09Covered : Coverage.Covered right09Cache.liftBook right09Crossing right08Reduced right09Expanded right09Chart :=
  ⟨right09CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right10.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right10Covered : Coverage.Covered right10Cache.liftBook right10Crossing right09Reduced right10Expanded right10Chart :=
  ⟨right10CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right11.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right11Covered : Coverage.Covered right11Cache.liftBook right11Crossing right10Reduced right11Expanded right11Chart :=
  ⟨right11CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskCovered/Right12.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem right12Covered : Coverage.Covered right12Cache.liftBook right12Crossing right11Reduced right12Expanded right12Chart :=
  ⟨right12CoveredRows, by decide +kernel⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
