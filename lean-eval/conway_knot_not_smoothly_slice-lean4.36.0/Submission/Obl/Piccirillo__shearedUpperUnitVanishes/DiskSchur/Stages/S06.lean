-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Stages/S06.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.PackedData

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Stages/S06.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S06

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- Original pre-cancellation generator IDs. The last destination is the marked row.

private def vertices : Bank :=
  (.block 498 0x2000002403c013f3b043f3b033e3a093f3b063e3a053e3a003d39093f3b063e3a083e3a073d39093e39063d38053d38003c37083d38073c37043c37033b36)

private def roles : Bank :=
  (.block 0 0)

private def heads : Bank :=
  (.block 0 0)

private def tails : Bank :=
  (.block 0 0)

private def input : Bank :=
  (.fields 11 0x4fb9c93365b4838d90e6033b776ee85a92e74f87d4d313c1da20827800 0x40001480002700004e000090100008c00013800024040001f000044080003e0000801000070200006c00017000044080003c100002e00008010000702000050200004c2000f020800f022000b041000b84001c042001c04400140808014080000f0400340820034100001e1000c040400c040000602000058400120410012080000f08002008400201000018080000e000028100001c0000402000020400001)

private def output : Bank :=
  (.fields 11 0x4fb9c93365b4838d90e6033b776ee85a92e74f87d4d313c1da20827800 0x40001480002700004e000090100008c00013800024040001f000044080003e0000801000070200006c00017000044080003c100002e00008010000702000050200004c2000f020800f022000b041000b84001c042001c04400140808014080000f0400340820034100001e1000c040400c040000602000058400120410012080000f08002008400201000018080000e000028100001c0000402000020400001)

def stage : Stage := ⟨20, 0, DiskReplay.left06Products.width, DiskReplay.left06Products.patterns,
  vertices, roles, heads, tails, input, output,
  ⟨DiskReplay.left06Products.bits, 1, DiskReplay.left06Products.slots⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S06
