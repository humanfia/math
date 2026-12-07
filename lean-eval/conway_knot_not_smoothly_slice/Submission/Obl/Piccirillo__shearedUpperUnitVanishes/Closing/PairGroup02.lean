-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/PairGroup02.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TerminalCodes

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem codeGroup02_ok : codeGroup02.all codeCheck = true := by
  have h0 : codeCheck 0x19a7834560b2 = true := by decide +kernel
  have h1 : codeCheck 0x19a7856340b2 = true := by decide +kernel
  have h2 : codeCheck 0x201783456b9a = true := by decide +kernel
  have h3 : codeCheck 0x201785634b9a = true := by decide +kernel
  have h4 : codeCheck 0x204315698b7a = true := by decide +kernel
  have h5 : codeCheck 0x204785691b3a = true := by decide +kernel
  simp only [codeGroup02, List.all_cons, List.all_nil, h0, h1, h2, h3, h4, h5, Bool.and_self]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
