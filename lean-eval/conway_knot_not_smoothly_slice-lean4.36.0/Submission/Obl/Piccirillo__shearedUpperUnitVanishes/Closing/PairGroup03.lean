-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/PairGroup03.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TerminalCodes

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem codeGroup03_ok : codeGroup03.all codeCheck = true := by
  have h0 : codeCheck 0x206319458b7a = true := by decide +kernel
  have h1 : codeCheck 0x206519834b7a = true := by decide +kernel
  have h2 : codeCheck 0x206549871b3a = true := by decide +kernel
  have h3 : codeCheck 0x206789134b5a = true := by decide +kernel
  have h4 : codeCheck 0x206789451b3a = true := by decide +kernel
  have h5 : codeCheck 0x208913456b7a = true := by decide +kernel
  simp only [codeGroup03, List.all_cons, List.all_nil, h0, h1, h2, h3, h4, h5, Bool.and_self]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
