-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left31TargetPart8To11.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left30

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left31TargetPart8.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31TargetPart8At4096 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4096 64 = true := by decide +kernel

private theorem left31TargetPart8At4160 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4160 64 = true := by decide +kernel

private theorem left31TargetPart8At4224 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4224 64 = true := by decide +kernel

private theorem left31TargetPart8At4288 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4288 64 = true := by decide +kernel

private theorem left31TargetPart8At4352 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4352 64 = true := by decide +kernel

private theorem left31TargetPart8At4416 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4416 64 = true := by decide +kernel

private theorem left31TargetPart8At4480 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4480 64 = true := by decide +kernel

private theorem left31TargetPart8At4544 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4544 64 = true := by decide +kernel

private theorem left31TargetPart8At4096Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4096 128 = true :=
  @audit_join _ 4096 64 64 left31TargetPart8At4096 left31TargetPart8At4160

private theorem left31TargetPart8At4224Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4224 128 = true :=
  @audit_join _ 4224 64 64 left31TargetPart8At4224 left31TargetPart8At4288

private theorem left31TargetPart8At4352Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4352 128 = true :=
  @audit_join _ 4352 64 64 left31TargetPart8At4352 left31TargetPart8At4416

private theorem left31TargetPart8At4480Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4480 128 = true :=
  @audit_join _ 4480 64 64 left31TargetPart8At4480 left31TargetPart8At4544

private theorem left31TargetPart8At4096Count256 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4096 256 = true :=
  @audit_join _ 4096 128 128 left31TargetPart8At4096Count128 left31TargetPart8At4224Count128

private theorem left31TargetPart8At4352Count256 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4352 256 = true :=
  @audit_join _ 4352 128 128 left31TargetPart8At4352Count128 left31TargetPart8At4480Count128

theorem left31TargetPart8 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4096 512 = true :=
  @audit_join _ 4096 256 256 left31TargetPart8At4096Count256 left31TargetPart8At4352Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left31TargetPart9.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31TargetPart9At4608 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4608 64 = true := by decide +kernel

private theorem left31TargetPart9At4672 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4672 64 = true := by decide +kernel

private theorem left31TargetPart9At4736 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4736 64 = true := by decide +kernel

private theorem left31TargetPart9At4800 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4800 64 = true := by decide +kernel

private theorem left31TargetPart9At4864 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4864 64 = true := by decide +kernel

private theorem left31TargetPart9At4928 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4928 64 = true := by decide +kernel

private theorem left31TargetPart9At4992 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4992 64 = true := by decide +kernel

private theorem left31TargetPart9At5056 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5056 64 = true := by decide +kernel

private theorem left31TargetPart9At4608Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4608 128 = true :=
  @audit_join _ 4608 64 64 left31TargetPart9At4608 left31TargetPart9At4672

private theorem left31TargetPart9At4736Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4736 128 = true :=
  @audit_join _ 4736 64 64 left31TargetPart9At4736 left31TargetPart9At4800

private theorem left31TargetPart9At4864Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4864 128 = true :=
  @audit_join _ 4864 64 64 left31TargetPart9At4864 left31TargetPart9At4928

private theorem left31TargetPart9At4992Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4992 128 = true :=
  @audit_join _ 4992 64 64 left31TargetPart9At4992 left31TargetPart9At5056

private theorem left31TargetPart9At4608Count256 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4608 256 = true :=
  @audit_join _ 4608 128 128 left31TargetPart9At4608Count128 left31TargetPart9At4736Count128

private theorem left31TargetPart9At4864Count256 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4864 256 = true :=
  @audit_join _ 4864 128 128 left31TargetPart9At4864Count128 left31TargetPart9At4992Count128

theorem left31TargetPart9 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4608 512 = true :=
  @audit_join _ 4608 256 256 left31TargetPart9At4608Count256 left31TargetPart9At4864Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left31TargetPart10.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31TargetPart10At5120 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5120 64 = true := by decide +kernel

private theorem left31TargetPart10At5184 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5184 64 = true := by decide +kernel

private theorem left31TargetPart10At5248 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5248 64 = true := by decide +kernel

private theorem left31TargetPart10At5312 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5312 64 = true := by decide +kernel

private theorem left31TargetPart10At5376 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5376 64 = true := by decide +kernel

private theorem left31TargetPart10At5440 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5440 64 = true := by decide +kernel

private theorem left31TargetPart10At5504 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5504 64 = true := by decide +kernel

private theorem left31TargetPart10At5568 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5568 64 = true := by decide +kernel

private theorem left31TargetPart10At5120Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5120 128 = true :=
  @audit_join _ 5120 64 64 left31TargetPart10At5120 left31TargetPart10At5184

private theorem left31TargetPart10At5248Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5248 128 = true :=
  @audit_join _ 5248 64 64 left31TargetPart10At5248 left31TargetPart10At5312

private theorem left31TargetPart10At5376Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5376 128 = true :=
  @audit_join _ 5376 64 64 left31TargetPart10At5376 left31TargetPart10At5440

private theorem left31TargetPart10At5504Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5504 128 = true :=
  @audit_join _ 5504 64 64 left31TargetPart10At5504 left31TargetPart10At5568

private theorem left31TargetPart10At5120Count256 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5120 256 = true :=
  @audit_join _ 5120 128 128 left31TargetPart10At5120Count128 left31TargetPart10At5248Count128

private theorem left31TargetPart10At5376Count256 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5376 256 = true :=
  @audit_join _ 5376 128 128 left31TargetPart10At5376Count128 left31TargetPart10At5504Count128

theorem left31TargetPart10 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5120 512 = true :=
  @audit_join _ 5120 256 256 left31TargetPart10At5120Count256 left31TargetPart10At5376Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left31TargetPart11.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31TargetPart11At5632 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5632 64 = true := by decide +kernel

private theorem left31TargetPart11At5696 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5696 64 = true := by decide +kernel

private theorem left31TargetPart11At5760 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5760 64 = true := by decide +kernel

private theorem left31TargetPart11At5824 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5824 46 = true := by decide +kernel

private theorem left31TargetPart11At5632Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5632 128 = true :=
  @audit_join _ 5632 64 64 left31TargetPart11At5632 left31TargetPart11At5696

private theorem left31TargetPart11At5760Count110 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5760 110 = true :=
  @audit_join _ 5760 64 46 left31TargetPart11At5760 left31TargetPart11At5824

theorem left31TargetPart11 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 5632 238 = true :=
  @audit_join _ 5632 128 110 left31TargetPart11At5632Count128 left31TargetPart11At5760Count110

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
