-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/PairGroup10.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TerminalCodes

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem codeGroup10_ok : codeGroup10.all codeCheck = true := by
  have h0 : codeCheck 0x4765a98b1032 = true := by decide +kernel
  have h1 : codeCheck 0x4765a98b2301 = true := by decide +kernel
  have h2 : codeCheck 0x4789a56b1032 = true := by decide +kernel
  have h3 : codeCheck 0x4789a56b2301 = true := by decide +kernel
  have h4 : codeCheck 0x49a7856b1032 = true := by decide +kernel
  have h5 : codeCheck 0x49a7856b2301 = true := by decide +kernel
  simp only [codeGroup10, List.all_cons, List.all_nil, h0, h1, h2, h3, h4, h5, Bool.and_self]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
