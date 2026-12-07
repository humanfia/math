-- Adapted from LOT o145, 59fe0038 at 59fe003816c6, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskProductData/Right06.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductStage

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskProductData/Right06.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- The matching bank and physical slots are those of o059/x0206,
-- DiskSchur/Stages/S37.lean (ef66185).

private def right06patterns : Pages :=
  (.block 31 0x33a29180e7450123ce468a039c0d049738091a2c56723018ace0246958d1c051a2b380856341270ac2468e0d15849c0a291b381234567)

private def right06slots : Pages :=
  (.block 49 0x4000d0d0500060004030300030001434340010000000000000000000000002000283030002000000000000000000000000000000000000000000000000100020201c0010000000000000000000000002000686840003000303434001000000000000400060604000600020303000200000000000000000000000000000000000000000000000000000000000000000000000004000b0b060004000000000000000000000000)

def right06Products : Products.Stage := ⟨8,right06patterns,5,right06slots⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
