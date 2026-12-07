-- Adapted from LOT o145, 59fe0038 at 59fe003816c6, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskProductData/Right05.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductStage

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskProductData/Right05.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- The matching bank and physical slots are those of o059/x0206,
-- DiskSchur/Stages/S36.lean (ef66185).

private def right05patterns : Pages :=
  (.block 31 0x67451032ce8a02479c48114f381a092e70214358ace2065159c048cab10239856341270ac4286e0d15849c189322b82451637)

private def right05slots : Pages :=
  (.block 49 0x800100606000c0003030400060002818180030000c0c14001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000101024001)

def right05Products : Products.Stage := ⟨8,right05patterns,4,right05slots⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
