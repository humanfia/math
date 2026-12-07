-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskProductData/Right11.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductStage

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskProductData/Right11.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- The matching bank and physical slots are those of o059/x0206,
-- DiskSchur/Stages/S42.lean (ef66185).

private def right11patterns : Pages :=
  (.block 40 0x8967451032896745012389671204538967034125896702143589456710328945670123891562047389124506738905634127890562143789034561278903126457890245163707856341290785621439078345612907831264590782451639056783412905678214390367458129036712845903456781290315628479031245867902674518390245671839)

private def right11slots : Pages :=
  (.block 0 0)

def right11Products : Products.Stage := ⟨10,right11patterns,0,right11slots⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
