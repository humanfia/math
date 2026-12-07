-- Adapted from LOT o145, 59fe0038 at 59fe003816c6, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskProductData/Right08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductStage

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskProductData/Right08.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- The matching bank and physical slots are those of o059/x0206,
-- DiskSchur/Stages/S39.lean (ef66185).

private def right08patterns : Pages :=
  (.block 31 0x33a29180e7450123ce468a039c0d049738091a2c56723018ace0246958d1c051a2b380856341270ac2468e0d15849c0a291b381234567)

private def right08slots : Pages :=
  (.block 64 0x10003034240010000000000000000000100024240c00100000000000000008101010243424001000000000000000000000000000000000001080343434009000000000000000000000000000000000001000100c240010000000000000000000100024243400100000000000000008401010240c2400100000000000000000000000000000000000000000000000000010001c203400100000000000000000001020242424003000000000000000000000000000000000000000000000000000000000000000000000000000000000001000200c24001000100034340c001000100020200c0010000000000000000)

def right08Products : Products.Stage := ⟨8,right08patterns,5,right08slots⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
