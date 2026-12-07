-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskData/Left02.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanCrossings

/- Disk table from this LOT tree, o134/x0351, 54fca99, DiskData/Left02.lean.
The integer entries are from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def left02ExpandedVertices : Pages :=
  (.block 30 0x123403e8c04fcf63013f3d8c04f8ee3013e3d)

private def left02ExpandedRows : Pages :=
  (.block 48 0x880003880002884001880000782001780000000000000000000000000000)

def left02Expanded : Table := ⟨5, left02ExpandedVertices, left02ExpandedRows, 291,[⟨4,0,1⟩],[0,6,120,121]⟩

private def left02ReducedVertices : Pages :=
  (.block 30 0x123403e8c04fcf400000008c04f8ec0000000)

private def left02ReducedRows : Pages :=
  (.block 48 0x880003884001782001000000000000000000000000000000000000)

def left02Reduced : Table := ⟨5, left02ReducedVertices, left02ReducedRows, 291,[⟨4,0,1⟩],[0,6,120,121]⟩


end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
