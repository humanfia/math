-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/PairGroup04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TerminalCodes

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem codeGroup04_ok : codeGroup04.all codeCheck = true := by
  have h0 : codeCheck 0x208915634b7a = true := by decide +kernel
  have h1 : codeCheck 0x208945671b3a = true := by decide +kernel
  have h2 : codeCheck 0x208967134b5a = true := by decide +kernel
  have h3 : codeCheck 0x208967451b3a = true := by decide +kernel
  have h4 : codeCheck 0x23478569ab01 = true := by decide +kernel
  have h5 : codeCheck 0x23654987ab01 = true := by decide +kernel
  simp only [codeGroup04, List.all_cons, List.all_nil, h0, h1, h2, h3, h4, h5, Bool.and_self]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
