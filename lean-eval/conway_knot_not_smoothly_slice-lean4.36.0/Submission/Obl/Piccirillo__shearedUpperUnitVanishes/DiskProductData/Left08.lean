-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskProductData/Left08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductStage

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskProductData/Left08.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- The matching bank and physical slots are those of o059/x0206,
-- DiskSchur/Stages/S08.lean (ef66185).

private def left08patterns : Pages :=
  (.block 40 0x89674523018967451032896732540189673150428941375062893145706289024516378902315647890145236789013254677698451032769831504226084519372608315947206745193820673159481648375092163845709216084523971608325497146738509214023856971367458092130245869710674523981067325498)

private def left08slots : Pages :=
  (.block 0 0)

def left08Products : Products.Stage := ⟨10,left08patterns,0,left08slots⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
