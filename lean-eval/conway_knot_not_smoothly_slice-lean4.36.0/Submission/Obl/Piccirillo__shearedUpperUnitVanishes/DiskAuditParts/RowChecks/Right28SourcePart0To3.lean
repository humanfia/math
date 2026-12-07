-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right28SourcePart0To3.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right27

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right28SourcePart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right28SourcePart0At0 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 0 256 = true := by decide +kernel

private theorem right28SourcePart0At256 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 256 256 = true := by decide +kernel

theorem right28SourcePart0 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 0 512 = true :=
  @audit_join _ 0 256 256 right28SourcePart0At0 right28SourcePart0At256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right28SourcePart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right28SourcePart1At512 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 512 256 = true := by decide +kernel

private theorem right28SourcePart1At768 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 768 256 = true := by decide +kernel

theorem right28SourcePart1 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 512 512 = true :=
  @audit_join _ 512 256 256 right28SourcePart1At512 right28SourcePart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right28SourcePart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right28SourcePart2At1024 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 1024 256 = true := by decide +kernel

private theorem right28SourcePart2At1280 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 1280 256 = true := by decide +kernel

theorem right28SourcePart2 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 1024 512 = true :=
  @audit_join _ 1024 256 256 right28SourcePart2At1024 right28SourcePart2At1280

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right28SourcePart3.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right28SourcePart3At1536 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 1536 256 = true := by decide +kernel

private theorem right28SourcePart3At1792 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 1792 256 = true := by decide +kernel

theorem right28SourcePart3 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 1536 512 = true :=
  @audit_join _ 1536 256 256 right28SourcePart3At1536 right28SourcePart3At1792

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
