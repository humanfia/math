-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/LeftDisk.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Packed
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left31

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

/-- The terminal left disk, in the original generator IDs of the crossing replay. -/
def leftTable : DiskTable := DiskTable.fromReplay DiskReplay.left31Reduced

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
