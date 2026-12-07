-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskData/Left01.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanCrossings

/- Disk table from this LOT tree, o134/x0351, 54fca99, DiskData/Left01.lean.
The integer entries are from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def left01ExpandedVertices : Pages :=
  (.block 30 0x40c900fe3013f3e)

private def left01ExpandedRows : Pages :=
  (.block 24 0x880000000000)

def left01Expanded : Table := ⟨2, left01ExpandedVertices, left01ExpandedRows, 4146,[⟨1,0,1⟩],[120,121,122,123]⟩

private def left01ReducedVertices : Pages :=
  (.block 30 0x40c900fe3013f3e)

private def left01ReducedRows : Pages :=
  (.block 24 0x880000000000)

def left01Reduced : Table := ⟨2, left01ReducedVertices, left01ReducedRows, 4146,[⟨1,0,1⟩],[120,121,122,123]⟩


end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
