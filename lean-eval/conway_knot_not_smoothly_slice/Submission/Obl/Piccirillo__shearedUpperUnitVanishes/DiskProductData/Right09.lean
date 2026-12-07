-- Adapted from LOT o145, 59fe0038 at 59fe003816c6, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskProductData/Right09.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductStage

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskProductData/Right09.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- The matching bank and physical slots are those of o059/x0206,
-- DiskSchur/Stages/S40.lean (ef66185).

private def right09patterns : Pages :=
  (.block 31 0x33a29180e7450123ce468a039c0d049738091a2c56723018ace0246958d1c051a2b380856341270ac2468e0d15849c0a291b381234567)

private def right09slots : Pages :=
  (.fields 10 0x29b9aa6a8e5f96e5b96e58855d574992649926498f5310c424c621883100000000000000000000 0x400080605000608040404000b0402040286828003080208028302800300034341800180010100c000c08050505000e0006068280030001018140018000e101a000c0005050d000608068686800b000141418001)

def right09Products : Products.Stage := ⟨8,right09patterns,5,right09slots⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
