import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointData

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Joint

/- From LOT o134/x0351, 5eaba27, DiskLocalEntry.lean. The placement below
the matrix lemmas follows o145/x0319, 1d05c9e7, DiskJointData.lean. -/
def fromKey (c : Crossing) (l : Layout) (b : Lookups) (k : PortKey) : Side :=
  side l k.src (c.resolve k.bit) (b.portBook.read portCodec (c.matchPorts l) k)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Joint
