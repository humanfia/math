-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/PairGroup05.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TerminalCodes

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem codeGroup05_ok : codeGroup05.all codeCheck = true := by
  have h0 : codeCheck 0x23678945ab01 = true := by decide +kernel
  have h1 : codeCheck 0x23894567ab01 = true := by decide +kernel
  have h2 : codeCheck 0x23896745ab01 = true := by decide +kernel
  have h3 : codeCheck 0x256789a01b34 = true := by decide +kernel
  have h4 : codeCheck 0x256789a34b01 = true := by decide +kernel
  have h5 : codeCheck 0x258967a01b34 = true := by decide +kernel
  simp only [codeGroup05, List.all_cons, List.all_nil, h0, h1, h2, h3, h4, h5, Bool.and_self]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
