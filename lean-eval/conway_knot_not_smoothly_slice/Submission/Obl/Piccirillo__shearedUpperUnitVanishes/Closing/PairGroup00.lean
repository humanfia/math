-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/PairGroup00.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TerminalCodes

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem codeGroup00_ok : codeGroup00.all codeCheck = true := by
  have h0 : codeCheck 0x13478569a0b2 = true := by decide +kernel
  have h1 : codeCheck 0x13654987a0b2 = true := by decide +kernel
  have h2 : codeCheck 0x13678945a0b2 = true := by decide +kernel
  have h3 : codeCheck 0x13894567a0b2 = true := by decide +kernel
  have h4 : codeCheck 0x13896745a0b2 = true := by decide +kernel
  have h5 : codeCheck 0x156789a340b2 = true := by decide +kernel
  simp only [codeGroup00, List.all_cons, List.all_nil, h0, h1, h2, h3, h4, h5, Bool.and_self]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
