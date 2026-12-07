-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskData/Left04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskScanCrossings

/- Disk table from this LOT tree, o134/x0351, 54fca99, DiskData/Left04.lean.
The integer entries are from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def left04ExpandedVertices : Pages :=
  (.block 39 0x229180a09fb25401403e02468a807c0850d4fcf629180a01ec52301403f8a46027e7b148c04fcf6288191f1e4523013f3b8a46027e7b148c04f8ee291809f1dc510323d3a)

private def left04ExpandedRows : Pages :=
  (.fields 10 0x2e3a0e538920c6b54e41cbf23c5f0bc1700000 0x440006440005c44004c40004440005440003f8000a880006880005f0000ef0000d110008f00007e1001de08019e0001222000fc0002c440013c2001440002c44000bc1000c440003c1000440001440000c42001441000c40000780000)

def left04Expanded : Table := ⟨14, left04ExpandedVertices, left04ExpandedRows, 3298305,[⟨12,0,1⟩],[1,2,9,36,120,121]⟩

private def left04ReducedVertices : Pages :=
  (.block 39 0x325401403e02468a807c0850d4fcf400000000000000000008a46027e7b148c04fcf6288191f1e00000000000000000001148c04f8ec0000000004510323d3a)

private def left04ReducedRows : Pages :=
  (.fields 9 0x29d1e77b5daed74812030180c0000000 0x220002a20001fc0005440003440002f80005888002784002880005788002882002888000782000880000)

def left04Reduced : Table := ⟨14, left04ReducedVertices, left04ReducedRows, 3298305,[⟨12,0,1⟩],[1,2,9,36,120,121]⟩


end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
