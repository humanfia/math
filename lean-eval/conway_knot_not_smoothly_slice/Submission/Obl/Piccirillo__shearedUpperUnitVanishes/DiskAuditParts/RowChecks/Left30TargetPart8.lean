-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left30TargetPart8.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left29

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left30TargetPart8.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left30TargetPart8At4096 : audit (CheckedRows.check left30Cache (left30Cache.ops left30Crossing left30Layout) left30Crossing left29Reduced left30Expanded left30Chart) 4096 64 = true := by decide +kernel

private theorem left30TargetPart8At4160 : audit (CheckedRows.check left30Cache (left30Cache.ops left30Crossing left30Layout) left30Crossing left29Reduced left30Expanded left30Chart) 4160 64 = true := by decide +kernel

private theorem left30TargetPart8At4224 : audit (CheckedRows.check left30Cache (left30Cache.ops left30Crossing left30Layout) left30Crossing left29Reduced left30Expanded left30Chart) 4224 64 = true := by decide +kernel

private theorem left30TargetPart8At4288 : audit (CheckedRows.check left30Cache (left30Cache.ops left30Crossing left30Layout) left30Crossing left29Reduced left30Expanded left30Chart) 4288 64 = true := by decide +kernel

private theorem left30TargetPart8At4352 : audit (CheckedRows.check left30Cache (left30Cache.ops left30Crossing left30Layout) left30Crossing left29Reduced left30Expanded left30Chart) 4352 44 = true := by decide +kernel

private theorem left30TargetPart8At4096Count128 : audit (CheckedRows.check left30Cache (left30Cache.ops left30Crossing left30Layout) left30Crossing left29Reduced left30Expanded left30Chart) 4096 128 = true :=
  @audit_join _ 4096 64 64 left30TargetPart8At4096 left30TargetPart8At4160

private theorem left30TargetPart8At4224Count128 : audit (CheckedRows.check left30Cache (left30Cache.ops left30Crossing left30Layout) left30Crossing left29Reduced left30Expanded left30Chart) 4224 128 = true :=
  @audit_join _ 4224 64 64 left30TargetPart8At4224 left30TargetPart8At4288

private theorem left30TargetPart8At4096Count256 : audit (CheckedRows.check left30Cache (left30Cache.ops left30Crossing left30Layout) left30Crossing left29Reduced left30Expanded left30Chart) 4096 256 = true :=
  @audit_join _ 4096 128 128 left30TargetPart8At4096Count128 left30TargetPart8At4224Count128

theorem left30TargetPart8 : audit (CheckedRows.check left30Cache (left30Cache.ops left30Crossing left30Layout) left30Crossing left29Reduced left30Expanded left30Chart) 4096 300 = true :=
  @audit_join _ 4096 256 44 left30TargetPart8At4096Count256 left30TargetPart8At4352

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
