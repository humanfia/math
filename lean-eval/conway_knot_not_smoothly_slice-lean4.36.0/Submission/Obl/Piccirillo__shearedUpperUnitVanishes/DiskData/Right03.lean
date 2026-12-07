-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskData/Right03.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanCrossings

/- Disk table from this LOT tree, o134/x0351, 54fca99, DiskData/Right03.lean.
The integer entries are from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def right03ExpandedVertices : Pages :=
  (.block 39 0x2345014346468a0284888d1405091a29180a122a3450141442680a4848a8d140505122881920a22015344043)

private def right03ExpandedRows : Pages :=
  (.fields 9 0x2c9046aa98ee5f180600000 0x884007880006780005880003f00009100005e2001220800bc0002440000c40000780002880001880000880000)

def right03Expanded : Table := ⟨9, right03ExpandedVertices, right03ExpandedRows, 2102580,[⟨0,0,1⟩],[28,29,30,50,68,82]⟩

private def right03ReducedVertices : Pages :=
  (.block 39 0x229180a122a3450141442680a4848a00000000022881920a22015344043)

private def right03ReducedRows : Pages :=
  (.block 47 0x3c0002440000800000880000f0000910000200000000000000000440000000000000000)

def right03Reduced : Table := ⟨9, right03ReducedVertices, right03ReducedRows, 2102580,[⟨0,0,1⟩],[28,29,30,50,68,82]⟩


end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
