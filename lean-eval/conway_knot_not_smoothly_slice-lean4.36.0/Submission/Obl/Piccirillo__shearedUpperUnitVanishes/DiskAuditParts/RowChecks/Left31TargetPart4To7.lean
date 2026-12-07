-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left31TargetPart4To7.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left30

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left31TargetPart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31TargetPart4At2048 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2048 64 = true := by decide +kernel

private theorem left31TargetPart4At2112 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2112 64 = true := by decide +kernel

private theorem left31TargetPart4At2176 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2176 64 = true := by decide +kernel

private theorem left31TargetPart4At2240 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2240 64 = true := by decide +kernel

private theorem left31TargetPart4At2304 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2304 64 = true := by decide +kernel

private theorem left31TargetPart4At2368 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2368 64 = true := by decide +kernel

private theorem left31TargetPart4At2432 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2432 64 = true := by decide +kernel

private theorem left31TargetPart4At2496 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2496 64 = true := by decide +kernel

private theorem left31TargetPart4At2048Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2048 128 = true :=
  @audit_join _ 2048 64 64 left31TargetPart4At2048 left31TargetPart4At2112

private theorem left31TargetPart4At2176Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2176 128 = true :=
  @audit_join _ 2176 64 64 left31TargetPart4At2176 left31TargetPart4At2240

private theorem left31TargetPart4At2304Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2304 128 = true :=
  @audit_join _ 2304 64 64 left31TargetPart4At2304 left31TargetPart4At2368

private theorem left31TargetPart4At2432Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2432 128 = true :=
  @audit_join _ 2432 64 64 left31TargetPart4At2432 left31TargetPart4At2496

private theorem left31TargetPart4At2048Count256 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2048 256 = true :=
  @audit_join _ 2048 128 128 left31TargetPart4At2048Count128 left31TargetPart4At2176Count128

private theorem left31TargetPart4At2304Count256 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2304 256 = true :=
  @audit_join _ 2304 128 128 left31TargetPart4At2304Count128 left31TargetPart4At2432Count128

theorem left31TargetPart4 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2048 512 = true :=
  @audit_join _ 2048 256 256 left31TargetPart4At2048Count256 left31TargetPart4At2304Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left31TargetPart5.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31TargetPart5At2560 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2560 64 = true := by decide +kernel

private theorem left31TargetPart5At2624 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2624 64 = true := by decide +kernel

private theorem left31TargetPart5At2688 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2688 64 = true := by decide +kernel

private theorem left31TargetPart5At2752 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2752 64 = true := by decide +kernel

private theorem left31TargetPart5At2816 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2816 64 = true := by decide +kernel

private theorem left31TargetPart5At2880 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2880 64 = true := by decide +kernel

private theorem left31TargetPart5At2944 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2944 64 = true := by decide +kernel

private theorem left31TargetPart5At3008 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3008 64 = true := by decide +kernel

private theorem left31TargetPart5At2560Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2560 128 = true :=
  @audit_join _ 2560 64 64 left31TargetPart5At2560 left31TargetPart5At2624

private theorem left31TargetPart5At2688Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2688 128 = true :=
  @audit_join _ 2688 64 64 left31TargetPart5At2688 left31TargetPart5At2752

private theorem left31TargetPart5At2816Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2816 128 = true :=
  @audit_join _ 2816 64 64 left31TargetPart5At2816 left31TargetPart5At2880

private theorem left31TargetPart5At2944Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2944 128 = true :=
  @audit_join _ 2944 64 64 left31TargetPart5At2944 left31TargetPart5At3008

private theorem left31TargetPart5At2560Count256 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2560 256 = true :=
  @audit_join _ 2560 128 128 left31TargetPart5At2560Count128 left31TargetPart5At2688Count128

private theorem left31TargetPart5At2816Count256 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2816 256 = true :=
  @audit_join _ 2816 128 128 left31TargetPart5At2816Count128 left31TargetPart5At2944Count128

theorem left31TargetPart5 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 2560 512 = true :=
  @audit_join _ 2560 256 256 left31TargetPart5At2560Count256 left31TargetPart5At2816Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left31TargetPart6.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31TargetPart6At3072 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3072 64 = true := by decide +kernel

private theorem left31TargetPart6At3136 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3136 64 = true := by decide +kernel

private theorem left31TargetPart6At3200 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3200 64 = true := by decide +kernel

private theorem left31TargetPart6At3264 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3264 64 = true := by decide +kernel

private theorem left31TargetPart6At3328 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3328 64 = true := by decide +kernel

private theorem left31TargetPart6At3392 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3392 64 = true := by decide +kernel

private theorem left31TargetPart6At3456 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3456 64 = true := by decide +kernel

private theorem left31TargetPart6At3520 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3520 64 = true := by decide +kernel

private theorem left31TargetPart6At3072Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3072 128 = true :=
  @audit_join _ 3072 64 64 left31TargetPart6At3072 left31TargetPart6At3136

private theorem left31TargetPart6At3200Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3200 128 = true :=
  @audit_join _ 3200 64 64 left31TargetPart6At3200 left31TargetPart6At3264

private theorem left31TargetPart6At3328Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3328 128 = true :=
  @audit_join _ 3328 64 64 left31TargetPart6At3328 left31TargetPart6At3392

private theorem left31TargetPart6At3456Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3456 128 = true :=
  @audit_join _ 3456 64 64 left31TargetPart6At3456 left31TargetPart6At3520

private theorem left31TargetPart6At3072Count256 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3072 256 = true :=
  @audit_join _ 3072 128 128 left31TargetPart6At3072Count128 left31TargetPart6At3200Count128

private theorem left31TargetPart6At3328Count256 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3328 256 = true :=
  @audit_join _ 3328 128 128 left31TargetPart6At3328Count128 left31TargetPart6At3456Count128

theorem left31TargetPart6 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3072 512 = true :=
  @audit_join _ 3072 256 256 left31TargetPart6At3072Count256 left31TargetPart6At3328Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left31TargetPart7.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31TargetPart7At3584 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3584 64 = true := by decide +kernel

private theorem left31TargetPart7At3648 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3648 64 = true := by decide +kernel

private theorem left31TargetPart7At3712 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3712 64 = true := by decide +kernel

private theorem left31TargetPart7At3776 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3776 64 = true := by decide +kernel

private theorem left31TargetPart7At3840 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3840 64 = true := by decide +kernel

private theorem left31TargetPart7At3904 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3904 64 = true := by decide +kernel

private theorem left31TargetPart7At3968 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3968 64 = true := by decide +kernel

private theorem left31TargetPart7At4032 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 4032 64 = true := by decide +kernel

private theorem left31TargetPart7At3584Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3584 128 = true :=
  @audit_join _ 3584 64 64 left31TargetPart7At3584 left31TargetPart7At3648

private theorem left31TargetPart7At3712Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3712 128 = true :=
  @audit_join _ 3712 64 64 left31TargetPart7At3712 left31TargetPart7At3776

private theorem left31TargetPart7At3840Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3840 128 = true :=
  @audit_join _ 3840 64 64 left31TargetPart7At3840 left31TargetPart7At3904

private theorem left31TargetPart7At3968Count128 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3968 128 = true :=
  @audit_join _ 3968 64 64 left31TargetPart7At3968 left31TargetPart7At4032

private theorem left31TargetPart7At3584Count256 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3584 256 = true :=
  @audit_join _ 3584 128 128 left31TargetPart7At3584Count128 left31TargetPart7At3712Count128

private theorem left31TargetPart7At3840Count256 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3840 256 = true :=
  @audit_join _ 3840 128 128 left31TargetPart7At3840Count128 left31TargetPart7At3968Count128

theorem left31TargetPart7 : audit (CheckedRows.check left31Cache (left31Cache.ops left31Crossing left31Layout) left31Crossing left30Reduced left31Expanded left31Chart) 3584 512 = true :=
  @audit_join _ 3584 256 256 left31TargetPart7At3584Count256 left31TargetPart7At3840Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
