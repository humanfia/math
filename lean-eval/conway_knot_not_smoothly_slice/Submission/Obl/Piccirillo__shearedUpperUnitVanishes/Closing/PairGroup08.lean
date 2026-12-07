-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/PairGroup08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TerminalCodes

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem codeGroup08_ok : codeGroup08.all codeCheck = true := by
  have h0 : codeCheck 0x2789a3456b01 = true := by decide +kernel
  have h1 : codeCheck 0x2789a5601b34 = true := by decide +kernel
  have h2 : codeCheck 0x2789a5634b01 = true := by decide +kernel
  have h3 : codeCheck 0x29a780134b56 = true := by decide +kernel
  have h4 : codeCheck 0x29a780451b36 = true := by decide +kernel
  have h5 : codeCheck 0x29a783456b01 = true := by decide +kernel
  simp only [codeGroup08, List.all_cons, List.all_nil, h0, h1, h2, h3, h4, h5, Bool.and_self]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
