-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right30SourcePart0To3.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right29

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right30SourcePart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right30SourcePart0At0 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 0 256 = true := by decide +kernel

private theorem right30SourcePart0At256 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 256 256 = true := by decide +kernel

theorem right30SourcePart0 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 0 512 = true :=
  @audit_join _ 0 256 256 right30SourcePart0At0 right30SourcePart0At256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right30SourcePart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right30SourcePart1At512 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 512 256 = true := by decide +kernel

private theorem right30SourcePart1At768 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 768 256 = true := by decide +kernel

theorem right30SourcePart1 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 512 512 = true :=
  @audit_join _ 512 256 256 right30SourcePart1At512 right30SourcePart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right30SourcePart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right30SourcePart2At1024 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 1024 256 = true := by decide +kernel

private theorem right30SourcePart2At1280 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 1280 256 = true := by decide +kernel

theorem right30SourcePart2 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 1024 512 = true :=
  @audit_join _ 1024 256 256 right30SourcePart2At1024 right30SourcePart2At1280

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right30SourcePart3.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right30SourcePart3At1536 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 1536 256 = true := by decide +kernel

private theorem right30SourcePart3At1792 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 1792 256 = true := by decide +kernel

theorem right30SourcePart3 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 1536 512 = true :=
  @audit_join _ 1536 256 256 right30SourcePart3At1536 right30SourcePart3At1792

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
