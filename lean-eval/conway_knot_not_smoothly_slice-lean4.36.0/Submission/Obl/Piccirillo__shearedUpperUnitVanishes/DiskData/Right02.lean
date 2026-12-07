-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskData/Right02.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanCrossings

/- Disk table from this LOT tree, o134/x0351, 54fca99, DiskData/Right02.lean.
The integer entries are from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def right02ExpandedVertices : Pages :=
  (.block 39 0x8a46028488c95005050e2881920a1b150424042)

private def right02ExpandedRows : Pages :=
  (.block 47 0xf0000510000200000220000000000440000000000000000)

def right02Expanded : Table := ⟨4, right02ExpandedVertices, right02ExpandedRows, 3231810,[⟨0,0,1⟩],[28,29,31,32,50,68]⟩

private def right02ReducedVertices : Pages :=
  (.block 39 0x8a46028488c95005050e2881920a1b150424042)

private def right02ReducedRows : Pages :=
  (.block 47 0xf0000510000200000220000000000440000000000000000)

def right02Reduced : Table := ⟨4, right02ReducedVertices, right02ReducedRows, 3231810,[⟨0,0,1⟩],[28,29,31,32,50,68]⟩


end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
