-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurAudit/Pointers/S04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.PackedComparisonData

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit.Pointers.S04

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def expandedOut : Bank :=
  (.block 17 0x3000100404000000000001800080404000000004000600010000)

private def reducedOut : Bank :=
  (.block 25 0x40400000000000000000000000000004040000000000004000400000000010000)

private def expandedBalance : Bank :=
  (.block 4 0x144547678798630)

private def reducedBalance : Bank :=
  (.block 3 0x4a8dbbf6cd8)

def expanded : Counted.Balance := ⟨expandedOut,expandedBalance⟩

def reduced : Counted.Balance := ⟨reducedOut,reducedBalance⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit.Pointers.S04
