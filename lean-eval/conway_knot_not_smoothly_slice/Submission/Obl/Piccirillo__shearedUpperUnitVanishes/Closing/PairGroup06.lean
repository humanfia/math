-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/PairGroup06.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TerminalCodes

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem codeGroup06_ok : codeGroup06.all codeCheck = true := by
  have h0 : codeCheck 0x258967a34b01 = true := by decide +kernel
  have h1 : codeCheck 0x2710a3456b98 = true := by decide +kernel
  have h2 : codeCheck 0x2710a5634b98 = true := by decide +kernel
  have h3 : codeCheck 0x2740a5691b38 = true := by decide +kernel
  have h4 : codeCheck 0x2743a5698b01 = true := by decide +kernel
  have h5 : codeCheck 0x2760a9134b58 = true := by decide +kernel
  simp only [codeGroup06, List.all_cons, List.all_nil, h0, h1, h2, h3, h4, h5, Bool.and_self]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
