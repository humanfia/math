-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskData/Left03.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanCrossings

/- Disk table from this LOT tree, o134/x0351, 54fca99, DiskData/Left03.lean.
The integer entries are from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def left03ExpandedVertices : Pages :=
  (.block 39 0x192a00a01e8214353f3c8a46027e791440c8f8ee291809f1d4510323d39)

private def left03ExpandedRows : Pages :=
  (.block 71 0x440002440001800000000000880002f00005110002f08002000002220001e0800000000000000440000000000000000000000)

def left03Expanded : Table := ⟨6, left03ExpandedVertices, left03ExpandedRows, 3298305,[⟨5,0,1⟩],[1,2,6,7,120,121]⟩

private def left03ReducedVertices : Pages :=
  (.block 39 0x192a00a01e8214353f3c8a46027e791440c8f8ee291809f1d4510323d39)

private def left03ReducedRows : Pages :=
  (.block 71 0x440002440001800000000000880002f00005110002f08002000002220001e0800000000000000440000000000000000000000)

def left03Reduced : Table := ⟨6, left03ReducedVertices, left03ReducedRows, 3298305,[⟨5,0,1⟩],[1,2,6,7,120,121]⟩


end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
