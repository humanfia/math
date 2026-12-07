-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskData/Left05.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanCrossings

/- Disk table from this LOT tree, o134/x0351, 54fca99, DiskData/Left05.lean.
The integer entries are from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def left05ExpandedVertices : Pages :=
  (.block 38 0x408d5100f5340523f3c0d049500f4341253f3b0d0494fcf5340523f3c4d0148f8e9340523e3cc14490fcf0341253e3bc14490fcf0341253e3bc54108f8ed340523d3ac14490f8e8341253d39c54108f4e5340523c38)

private def left05ExpandedRows : Pages :=
  (.fields 10 0x389d06f9a666a8edf4771c45951e2fca717c5f0bc1700000 0x110002110001910001310401710001510001111001d10001af0001910000fe0002e20001bc000544100378800b78000a880005880004884004f00010f0000b110006f08007e00011e1000a20800bc0003440002bc4001c41001c40002440002444000bc2000c40001440000c40000780000)

def left05Expanded : Table := ⟨18, left05ExpandedVertices, left05ExpandedRows, 1057620,[⟨17,0,1⟩],[2,9,36,114,115,120]⟩

private def left05ReducedVertices : Pages :=
  (.dictionary 4 0x980000006760504321 (.block 38 0x408d5100f5340523f3c0d0494f8ef051243f3cc54108f8ef051243e3a0d0494f4e7150423d394d0148f0e0000000000))

private def left05ReducedRows : Pages :=
  (.fields 9 0x7172b65b2d96cb65b2d960cd747a3cbe5f1785c0000 0x110002110001310001110000be00021e0001622000de1000fc2001441001440002bc4001c41001c44000bc2000c40001440000c40000780000)

def left05Reduced : Table := ⟨18, left05ReducedVertices, left05ReducedRows, 1057620,[⟨17,0,1⟩],[2,9,36,114,115,120]⟩


end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
