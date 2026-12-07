-- Adapted from LOT o145, 59fe0038 at 59fe003816c6, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskProductData/Left07.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductStage

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskProductData/Left07.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- The matching bank and physical slots are those of o059/x0206,
-- DiskSchur/Stages/S07.lean (ef66185).

private def left07patterns : Pages :=
  (.block 31 0x67452301ce8a20659cc5410b3810a1ae7012345a8ec206490185cd50228b9b14365072280c46ea4d1581c8981323a90452376)

private def left07slots : Pages :=
  (.block 64 0x10002c2c1c0010001000282c3000100010001c2c2c001000000000000000000000000000000000001000282c1400100010001c2c300010000000000000000000000000000000000010001c2c140010000000000000000000000000000000000000000000000000001000282c1c00100010002c2c280010000000000000000000000000000000084010401c2c1c00100010002c2c2c00100000000000000000000000000000000000000000000000000010002c2c300010000000000000000000000000000000000010002c2c140018201020282c28001000000000000000000010001008080010001000282c2c00100010001c2c280010000000000000000)

def left07Products : Products.Stage := ⟨8,left07patterns,5,left07slots⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
