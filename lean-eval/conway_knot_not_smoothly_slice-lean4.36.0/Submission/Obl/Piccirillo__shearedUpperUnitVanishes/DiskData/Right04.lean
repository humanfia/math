-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskData/Right04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanCrossings

/- Disk table from this LOT tree, o134/x0351, 54fca99, DiskData/Right04.lean.
The integer entries are from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def right04ExpandedVertices : Pages :=
  (.block 47 0x33a29180a122547623014143648aec02828749cd180501098a2b8312122517340624143ce8a2064828751d840c901081228b1ba021527016343f41)

private def right04ExpandedRows : Pages :=
  (.dictionary 3 0x33a63448 (.fields 9 0x9a3b17a76238600000 0x880008780007880003f0000d100003e0001e20001220000fc0003440001780002880001880000))

def right04Expanded : Table := ⟨10, right04ExpandedVertices, right04ExpandedRows, 38082103,[⟨1,0,1⟩],[28,29,30,50,69,70,82,83]⟩

private def right04ReducedVertices : Pages :=
  (.block 47 0x33a29180a122547623014143648aec02828749cd180501098a2b8312122517340624143ce8a2064828751d840c901081228b1ba021527016343f41)

private def right04ReducedRows : Pages :=
  (.dictionary 3 0x33a63448 (.fields 9 0x9a3b17a76238600000 0x880008780007880003f0000d100003e0001e20001220000fc0003440001780002880001880000))

def right04Reduced : Table := ⟨10, right04ReducedVertices, right04ReducedRows, 38082103,[⟨1,0,1⟩],[28,29,30,50,69,70,82,83]⟩


end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
