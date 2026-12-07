-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right29SourcePart0To3.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right28

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right29SourcePart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right29SourcePart0At0 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 0 256 = true := by decide +kernel

private theorem right29SourcePart0At256 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 256 256 = true := by decide +kernel

theorem right29SourcePart0 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 0 512 = true :=
  @audit_join _ 0 256 256 right29SourcePart0At0 right29SourcePart0At256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right29SourcePart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right29SourcePart1At512 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 512 256 = true := by decide +kernel

private theorem right29SourcePart1At768 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 768 256 = true := by decide +kernel

theorem right29SourcePart1 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 512 512 = true :=
  @audit_join _ 512 256 256 right29SourcePart1At512 right29SourcePart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right29SourcePart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right29SourcePart2At1024 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 1024 256 = true := by decide +kernel

private theorem right29SourcePart2At1280 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 1280 256 = true := by decide +kernel

theorem right29SourcePart2 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 1024 512 = true :=
  @audit_join _ 1024 256 256 right29SourcePart2At1024 right29SourcePart2At1280

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right29SourcePart3.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right29SourcePart3At1536 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 1536 256 = true := by decide +kernel

private theorem right29SourcePart3At1792 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 1792 256 = true := by decide +kernel

theorem right29SourcePart3 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 1536 512 = true :=
  @audit_join _ 1536 256 256 right29SourcePart3At1536 right29SourcePart3At1792

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
