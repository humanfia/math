-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Stages/S04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.PackedData

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Stages/S04.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S04

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- Original pre-cancellation generator IDs. The last destination is the marked row.

private def vertices : Bank :=
  (.block 354 0x2000004413f02403e00403e013f3d04403d04403f043f3d043f3d033e3c043f3b043f3d043e3b043e3b033d3a)

private def roles : Bank :=
  (.block 209 0x10000000000000005000200000000000000030006000000040000)

private def heads : Bank :=
  (.block 87 0x4009000c00200020034008)

private def tails : Bank :=
  (.block 51 0x20800301020030000000000000)

private def input : Bank :=
  (.fields 10 0x93219809cf73db86155240d033b49e13c00 0x80001c080001b000036000060100005c0000d800018040001300002c0800026000050100003820000340001304001c082001c1000012080030102003020000241000502040050400002)

private def output : Bank :=
  (.fields 9 0x3036ab54de6f379042574ba5d13c9e00 0x100003a000060100005c0000c800017000028080001c100001a0800381040038108003020200341000502040050400002)

def stage : Stage := ⟨14, 3, DiskReplay.left04Products.width, DiskReplay.left04Products.patterns,
  vertices, roles, heads, tails, input, output,
  ⟨DiskReplay.left04Products.bits, 1, DiskReplay.left04Products.slots⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S04
