-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/RightDisk.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Packed
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right31

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

/-- The terminal right disk, in the original generator IDs of the crossing replay. -/
def rightTable : DiskTable := DiskTable.fromReplay DiskReplay.right31Reduced

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
