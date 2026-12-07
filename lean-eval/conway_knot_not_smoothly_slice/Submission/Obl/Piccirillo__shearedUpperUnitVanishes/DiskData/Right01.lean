-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskData/Right01.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanCrossings

/- Disk table from this LOT tree, o134/x0351, 54fca99, DiskData/Right01.lean.
The integer entries are from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def right01ExpandedVertices : Pages :=
  (.block 30 0x8c0505090324041)

private def right01ExpandedRows : Pages :=
  (.block 24 0x880000000000)

def right01Expanded : Table := ⟨2, right01ExpandedVertices, right01ExpandedRows, 4146,[⟨0,0,1⟩],[28,29,31,33]⟩

private def right01ReducedVertices : Pages :=
  (.block 30 0x8c0505090324041)

private def right01ReducedRows : Pages :=
  (.block 24 0x880000000000)

def right01Reduced : Table := ⟨2, right01ReducedVertices, right01ReducedRows, 4146,[⟨0,0,1⟩],[28,29,31,33]⟩


end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
