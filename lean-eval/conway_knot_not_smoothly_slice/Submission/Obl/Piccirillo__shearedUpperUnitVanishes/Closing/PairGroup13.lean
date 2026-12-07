-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/PairGroup13.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TerminalCodes

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem codeGroup13_ok : codeGroup13.all codeCheck = true := by
  have h0 : codeCheck 0x872ba0134956 = true := by decide +kernel
  have h1 : codeCheck 0x872ba0451936 = true := by decide +kernel
  have h2 : codeCheck 0x872ba3456901 = true := by decide +kernel
  have h3 : codeCheck 0x872ba5601934 = true := by decide +kernel
  have h4 : codeCheck 0x872ba5634901 = true := by decide +kernel
  have h5 : codeCheck 0x874ba5691032 = true := by decide +kernel
  simp only [codeGroup13, List.all_cons, List.all_nil, h0, h1, h2, h3, h4, h5, Bool.and_self]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
