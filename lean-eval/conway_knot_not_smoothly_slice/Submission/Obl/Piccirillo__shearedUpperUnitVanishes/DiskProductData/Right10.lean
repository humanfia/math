-- Adapted from LOT o145, 59fe0038 at 59fe003816c6, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskProductData/Right10.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductStage

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskProductData/Right10.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- The matching bank and physical slots are those of o059/x0206,
-- DiskSchur/Stages/S41.lean (ef66185).

private def right10patterns : Pages :=
  (.block 31 0x33a29180e7451032ce468a039c8054d3389a029456723018ace2064958d1c052b00b9a23456701408a2e6c804d1d58ab1a03913456072)

private def right10slots : Pages :=
  (.fields 11 0x549a314628c4e79cf2da5b4b696d2da5b4858a91522a45484708df93c1720e41afb2e65ccb9972fd57aa312da5b4b696d2da5b4b696d2da5b4b696d2da5b4547e4e41c8390720c415724c3d47a8f51ea3d4620930c418818800 0x108018181800980000080c000c00080804000600068583000300034101800180010101a000c000a0b060006000303008003000343418001800181a16000c08080808000e000606820003080208040684000300020201c0018200c0c0c002c0004060600060403030300070003420200018401020182c180018000c0c0a000c0001060600060004068580030002c2c18001800101a08000c000c0d08000600038404000300020202c001)

def right10Products : Products.Stage := ⟨8,right10patterns,6,right10slots⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
