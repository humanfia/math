-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Stages/S05.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.PackedData

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Stages/S05.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S05

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- Original pre-cancellation generator IDs. The last destination is the marked row.

private def vertices : Bank :=
  (.block 449 0x1000001403d023f3c00403d003f3b003f3d023f3c023e3a023e3c033f3c003e3b033f3c003e3b043e3b023d3a033e3a003d39043d39023c38)

private def roles : Bank :=
  (.block 241 0x1000500020007000300080000000000000006000000040000000000000000)

private def heads : Bank :=
  (.block 116 0x8018005000e00180058008003c00d)

private def tails : Bank :=
  (.block 50 0x10000400000002000078000201000014000000000000)

private def input : Bank :=
  (.fields 10 0x2e5b3ab7adeb7a82a0a826d95a23831d96293b340820cc00 0x100004a00008c0000f8000200400019000046000080100004c0000f80001c040000f0000300800024100001e0000581000040200002c100090208009021000704040078200201010020100000e0800281040028200001c000020200001)

private def output : Bank :=
  (.fields 10 0x2027add4751d4751d4751d46f58a6298a4ed3b340820cc00 0x20000940001180002300004008000260000801000048200003c100090208009021000704040078200201010020100000e0800281040028200001c000020200001)

def stage : Stage := ⟨18, 4, DiskReplay.left05Products.width, DiskReplay.left05Products.patterns,
  vertices, roles, heads, tails, input, output,
  ⟨DiskReplay.left05Products.bits, 1, DiskReplay.left05Products.slots⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S05
