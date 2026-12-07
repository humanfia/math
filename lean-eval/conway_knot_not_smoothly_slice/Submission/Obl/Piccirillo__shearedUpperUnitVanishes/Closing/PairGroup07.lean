-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/PairGroup07.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TerminalCodes

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem codeGroup07_ok : codeGroup07.all codeCheck = true := by
  have h0 : codeCheck 0x2760a9451b38 = true := by decide +kernel
  have h1 : codeCheck 0x2763a9458b01 = true := by decide +kernel
  have h2 : codeCheck 0x2765a9801b34 = true := by decide +kernel
  have h3 : codeCheck 0x2765a9834b01 = true := by decide +kernel
  have h4 : codeCheck 0x2789a0134b56 = true := by decide +kernel
  have h5 : codeCheck 0x2789a0451b36 = true := by decide +kernel
  simp only [codeGroup07, List.all_cons, List.all_nil, h0, h1, h2, h3, h4, h5, Bool.and_self]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
