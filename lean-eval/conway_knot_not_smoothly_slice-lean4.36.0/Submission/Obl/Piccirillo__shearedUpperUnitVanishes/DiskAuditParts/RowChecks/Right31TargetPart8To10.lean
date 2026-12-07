-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right31TargetPart8To10.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right30

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Right31TargetPart8.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right31TargetPart8At4096 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4096 64 = true := by decide +kernel

private theorem right31TargetPart8At4160 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4160 64 = true := by decide +kernel

private theorem right31TargetPart8At4224 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4224 64 = true := by decide +kernel

private theorem right31TargetPart8At4288 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4288 64 = true := by decide +kernel

private theorem right31TargetPart8At4352 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4352 64 = true := by decide +kernel

private theorem right31TargetPart8At4416 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4416 64 = true := by decide +kernel

private theorem right31TargetPart8At4480 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4480 64 = true := by decide +kernel

private theorem right31TargetPart8At4544 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4544 64 = true := by decide +kernel

private theorem right31TargetPart8At4096Count128 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4096 128 = true :=
  @audit_join _ 4096 64 64 right31TargetPart8At4096 right31TargetPart8At4160

private theorem right31TargetPart8At4224Count128 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4224 128 = true :=
  @audit_join _ 4224 64 64 right31TargetPart8At4224 right31TargetPart8At4288

private theorem right31TargetPart8At4352Count128 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4352 128 = true :=
  @audit_join _ 4352 64 64 right31TargetPart8At4352 right31TargetPart8At4416

private theorem right31TargetPart8At4480Count128 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4480 128 = true :=
  @audit_join _ 4480 64 64 right31TargetPart8At4480 right31TargetPart8At4544

private theorem right31TargetPart8At4096Count256 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4096 256 = true :=
  @audit_join _ 4096 128 128 right31TargetPart8At4096Count128 right31TargetPart8At4224Count128

private theorem right31TargetPart8At4352Count256 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4352 256 = true :=
  @audit_join _ 4352 128 128 right31TargetPart8At4352Count128 right31TargetPart8At4480Count128

theorem right31TargetPart8 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4096 512 = true :=
  @audit_join _ 4096 256 256 right31TargetPart8At4096Count256 right31TargetPart8At4352Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Right31TargetPart9.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right31TargetPart9At4608 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4608 64 = true := by decide +kernel

private theorem right31TargetPart9At4672 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4672 64 = true := by decide +kernel

private theorem right31TargetPart9At4736 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4736 64 = true := by decide +kernel

private theorem right31TargetPart9At4800 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4800 64 = true := by decide +kernel

private theorem right31TargetPart9At4864 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4864 64 = true := by decide +kernel

private theorem right31TargetPart9At4928 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4928 64 = true := by decide +kernel

private theorem right31TargetPart9At4992 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4992 64 = true := by decide +kernel

private theorem right31TargetPart9At5056 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 5056 64 = true := by decide +kernel

private theorem right31TargetPart9At4608Count128 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4608 128 = true :=
  @audit_join _ 4608 64 64 right31TargetPart9At4608 right31TargetPart9At4672

private theorem right31TargetPart9At4736Count128 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4736 128 = true :=
  @audit_join _ 4736 64 64 right31TargetPart9At4736 right31TargetPart9At4800

private theorem right31TargetPart9At4864Count128 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4864 128 = true :=
  @audit_join _ 4864 64 64 right31TargetPart9At4864 right31TargetPart9At4928

private theorem right31TargetPart9At4992Count128 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4992 128 = true :=
  @audit_join _ 4992 64 64 right31TargetPart9At4992 right31TargetPart9At5056

private theorem right31TargetPart9At4608Count256 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4608 256 = true :=
  @audit_join _ 4608 128 128 right31TargetPart9At4608Count128 right31TargetPart9At4736Count128

private theorem right31TargetPart9At4864Count256 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4864 256 = true :=
  @audit_join _ 4864 128 128 right31TargetPart9At4864Count128 right31TargetPart9At4992Count128

theorem right31TargetPart9 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 4608 512 = true :=
  @audit_join _ 4608 256 256 right31TargetPart9At4608Count256 right31TargetPart9At4864Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Right31TargetPart10.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right31TargetPart10At5120 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 5120 64 = true := by decide +kernel

private theorem right31TargetPart10At5184 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 5184 64 = true := by decide +kernel

private theorem right31TargetPart10At5248 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 5248 64 = true := by decide +kernel

private theorem right31TargetPart10At5312 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 5312 64 = true := by decide +kernel

private theorem right31TargetPart10At5376 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 5376 64 = true := by decide +kernel

private theorem right31TargetPart10At5440 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 5440 64 = true := by decide +kernel

private theorem right31TargetPart10At5504 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 5504 64 = true := by decide +kernel

private theorem right31TargetPart10At5568 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 5568 10 = true := by decide +kernel

private theorem right31TargetPart10At5120Count128 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 5120 128 = true :=
  @audit_join _ 5120 64 64 right31TargetPart10At5120 right31TargetPart10At5184

private theorem right31TargetPart10At5248Count128 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 5248 128 = true :=
  @audit_join _ 5248 64 64 right31TargetPart10At5248 right31TargetPart10At5312

private theorem right31TargetPart10At5376Count128 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 5376 128 = true :=
  @audit_join _ 5376 64 64 right31TargetPart10At5376 right31TargetPart10At5440

private theorem right31TargetPart10At5504Count74 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 5504 74 = true :=
  @audit_join _ 5504 64 10 right31TargetPart10At5504 right31TargetPart10At5568

private theorem right31TargetPart10At5120Count256 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 5120 256 = true :=
  @audit_join _ 5120 128 128 right31TargetPart10At5120Count128 right31TargetPart10At5248Count128

private theorem right31TargetPart10At5376Count202 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 5376 202 = true :=
  @audit_join _ 5376 128 74 right31TargetPart10At5376Count128 right31TargetPart10At5504Count74

theorem right31TargetPart10 : audit (CheckedRows.check right31Cache (right31Cache.ops right31Crossing right31Layout) right31Crossing right30Reduced right31Expanded right31Chart) 5120 458 = true :=
  @audit_join _ 5120 256 202 right31TargetPart10At5120Count256 right31TargetPart10At5376Count202

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
